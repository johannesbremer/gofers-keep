// Copyright 2026 The gofers-keep authors.
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//go:build linux && arm64

// Binary kernel is the kernel of a container of the gofers-keep nucleus:
// gVisor's kernel on the platform for the nucleus, with what it takes to
// start one container from an image.
//
// It runs inside a sandbox of the nucleus, and the container's processes
// run in further sandboxes. All it has of the host is the container's
// image, as the file /image that it can read. The image is a Docker image
// as `docker save` writes it. Its file system is unpacked into memory, and
// the container's first process is the command the image names, or the
// command given here:
//
//	kernel [OPTION]... [--] [COMMAND [ARGUMENT]...]
//
// The options say what the container is to be beyond its image:
//
//	--env NAME=VALUE     a variable of the environment, over the image's
//	--workdir DIRECTORY  where the command starts, in place of the image's
//	--user USER[:GROUP]  who the command runs as: names of the image's
//	                     /etc/passwd and /etc/group, or numbers
//	--hostname NAME      the container's name for itself
//	--entrypoint PROGRAM the program that gets COMMAND as its arguments, in
//	                     place of the image's; none if PROGRAM is empty
//	--network            the container has a network: what leaves through
//	                     its interface becomes connections of the host,
//	                     made with the nucleus's call for sockets
//	--publish PORT       connections that come in on a port of the host
//	                     which was opened for the container go to its port
//	                     PORT; the first --publish is for the first such
//	                     port of the host, and so on
//	--dns ADDRESS        a server that the container asks for names
//	--control HANDLE     the socket of the host on which commands for the
//	                     running container come in (`keep exec`)
//	--memory BYTES       how much of the host's memory the container may
//	                     have, this program included. The host sees to
//	                     that; here the container's processes are told
//	                     what is left for them, and get no more
//	--volume PLACE       a directory of the host that the nucleus lets
//	                     this program reach is at PLACE, as a file system
//	                     that reads and writes the host's files: the
//	                     first one that is named has the handle 0, the
//	                     next one 1, and so on
//	--volume-ro PLACE    the same, for a directory that is only read
//	--tmpfs PLACE        files in memory are at PLACE
//	--read-only          the container's own files are not written
//
// The container's standard input, output and error are this program's own,
// and this program leaves with the exit status of the container's first
// process. If this program's standard streams are a terminal, the container
// has a terminal of its own, a pseudo-terminal of its kernel, and this
// program carries the bytes between the two. A signal for this program is
// passed on to the container's first process.
//
// This is not gVisor's own way to start a container (runsc), which starts
// several processes of the host and passes them descriptors. There is no
// host to do that here.
package main

import (
	"cmp"
	"fmt"
	"io"
	"os"
	"path"
	"runtime/debug"
	gotime "time"

	"gvisor.dev/gvisor/pkg/abi/linux"
	"gvisor.dev/gvisor/pkg/cpuid"
	"gvisor.dev/gvisor/pkg/log"
	"gvisor.dev/gvisor/pkg/memutil"
	"gvisor.dev/gvisor/pkg/rand"
	"gvisor.dev/gvisor/pkg/sentry/devices/memdev"
	"gvisor.dev/gvisor/pkg/sentry/devices/ttydev"
	"gvisor.dev/gvisor/pkg/sentry/fsimpl/cgroup2fs"
	"gvisor.dev/gvisor/pkg/sentry/fsimpl/dev"
	"gvisor.dev/gvisor/pkg/sentry/fsimpl/devpts"
	"gvisor.dev/gvisor/pkg/sentry/fsimpl/devtmpfs"
	"gvisor.dev/gvisor/pkg/sentry/fsimpl/imagefs"
	"gvisor.dev/gvisor/pkg/sentry/fsimpl/overlay"
	"gvisor.dev/gvisor/pkg/sentry/fsimpl/proc"
	"gvisor.dev/gvisor/pkg/sentry/fsimpl/sys"
	"gvisor.dev/gvisor/pkg/sentry/fsimpl/tmpfs"
	fsuser "gvisor.dev/gvisor/pkg/sentry/fsimpl/user"
	"gvisor.dev/gvisor/pkg/sentry/inet"
	"gvisor.dev/gvisor/pkg/sentry/kernel"
	"gvisor.dev/gvisor/pkg/sentry/kernel/auth"
	"gvisor.dev/gvisor/pkg/sentry/limits"
	"gvisor.dev/gvisor/pkg/sentry/loader"
	"gvisor.dev/gvisor/pkg/sentry/pgalloc"
	"gvisor.dev/gvisor/pkg/sentry/platform"
	_ "gvisor.dev/gvisor/pkg/sentry/platform/keep"
	_ "gvisor.dev/gvisor/pkg/sentry/socket/netlink"
	_ "gvisor.dev/gvisor/pkg/sentry/socket/netlink/route"
	_ "gvisor.dev/gvisor/pkg/sentry/socket/netstack"
	_ "gvisor.dev/gvisor/pkg/sentry/socket/unix"
	_ "gvisor.dev/gvisor/pkg/sentry/syscalls/linux"
	"gvisor.dev/gvisor/pkg/sentry/strace"
	"gvisor.dev/gvisor/pkg/sentry/time"
	"gvisor.dev/gvisor/pkg/sentry/usage"
	"gvisor.dev/gvisor/pkg/sentry/vfs"
)

// lineEnd is what ends a line that this program writes itself. At a
// terminal that is the container's, nothing turns a line feed into the two
// characters a terminal wants, so both are written.
func lineEnd() string {
	if _, _, ok := hostTerminal(); ok {
		return "\r\n"
	}
	return "\n"
}

func check(what string, err error) {
	if err != nil {
		fmt.Fprintf(os.Stderr, "kernel: %s: %v%s", what, err, lineEnd())
		os.Exit(125)
	}
}

func step(what string) {
	if os.Getenv("KERNEL_TRACE") != "" {
		fmt.Fprintf(os.Stderr, "kernel: %s%s", what, lineEnd())
	}
}

func main() {
	desc, err := describe(os.Args[1:])
	check("the description", err)
	if desc.memory != 0 {
		check("the memory", withMemory(desc.memory))
	}

	// gVisor's own log is for whoever asks for it, and the applications'
	// system calls in it too.
	if os.Getenv("KERNEL_LOG") == "" && os.Getenv("KERNEL_STRACE") == "" {
		log.SetTarget(log.GoogleEmitter{Writer: &log.Writer{Next: io.Discard}})
	}
	if os.Getenv("KERNEL_STRACE") != "" {
		strace.Initialize()
		strace.EnableAll(strace.SinkTypeLog)
	}

	// What gVisor's own start does first: its random numbers and its
	// account of memory.
	check("random numbers", rand.Init())
	check("the account of memory", usage.Init())
	// What the CPU has, as the host tells it (/proc/self/auxv): the kernel
	// passes it on to its applications.
	cpuid.Initialize()

	// The platform, the kernel and its memory.
	constructor, err := platform.Lookup("keep")
	check("the platform", err)
	p, err := constructor.New(platform.Options{})
	check("the platform", err)
	k := &kernel.Kernel{Platform: p}
	memfd, err := memutil.CreateMemFD("memory", 0)
	check("the memory file", err)
	mf, err := pgalloc.NewMemoryFile(os.NewFile(uintptr(memfd), "memory"), pgalloc.MemoryFileOpts{})
	check("the memory file", err)
	k.SetMemoryFile(mf)
	step("memory file")

	vdso, err := loader.PrepareVDSO(k.MemoryFile())
	check("the vdso", err)
	tk := kernel.NewTimekeeper()
	params := kernel.NewVDSOParamPage(k.MemoryFile(), vdso.ParamPage.FileRange())
	tk.SetClocks(time.NewCalibratedClocks(false), params)
	step("clocks")

	// The container's network stack. A container without a network has
	// one too, with its loopback interface alone.
	netStack, err := newStack(tk)
	check("the network", err)
	var outside *network
	poll := newPoller()
	if desc.network {
		outside, err = connect(netStack.Stack, poll)
		check("the network", err)
		outside.peers = desc.peers
		for handle, port := range desc.published {
			go outside.published(uint32(handle), port)
		}
	}
	step("network")

	userns := auth.NewRootUserNamespace()
	creds := auth.NewRootCredentials(userns)
	check("the kernel", k.Init(kernel.InitKernelArgs{
		FeatureSet:           cpuid.HostFeatureSet().Fixed(),
		Timekeeper:           tk,
		RootUserNamespace:    userns,
		RootNetworkNamespace: inet.NewRootNamespace(netStack, nil, userns),
		ApplicationCores:     1,
		Vdso:                 vdso,
		VdsoParams:           params,
		RootUTSNamespace:     kernel.NewUTSNamespace(desc.hostname, "", userns),
		RootIPCNamespace:     kernel.NewIPCNamespace(userns),
		RootPIDNamespace:     kernel.NewRootPIDNamespace(userns),
		MaxFDLimit:           kernel.MaxFdLimit,
		Cgroup2FSInit:        cgroup2fs.NewFilesystem,
	}))
	step("kernel")

	// The container's file system: in memory, with what the image holds.
	ctx := k.SupervisorContext()
	vfsObj := k.VFS()
	vfsObj.MustRegisterFilesystemType(tmpfs.Name, &tmpfs.FilesystemType{}, &vfs.RegisterFilesystemTypeOptions{
		AllowUserMount: true,
		AllowUserList:  true,
	})
	file, err := os.Open("/image")
	check("the image", err)
	config, all, compressed, err := layers(file)
	check("the image", err)
	// The image's files are read where they lie, and what the container
	// writes goes into memory above them. Layers that are compressed are
	// unpacked into memory instead, as `KERNEL_UNPACK=1` has every image.
	unpacked := compressed || os.Getenv("KERNEL_UNPACK") != ""
	var mntns *vfs.MountNamespace
	if unpacked {
		mntns, err = vfsObj.NewMountNamespace(ctx, creds, "", tmpfs.Name, &vfs.MountOptions{}, k)
		check("the file system", err)
	} else {
		tree, err := index(all)
		check("the image", err)
		lower, err := imagefs.New(ctx, vfsObj, tree, file)
		check("the image", err)
		upper, err := vfsObj.MountDisconnected(ctx, creds, "", tmpfs.Name, &vfs.MountOptions{})
		check("the file system", err)
		upperRoot := vfs.MakeVirtualDentry(upper, upper.Root())
		// The root has the owner and the mode the image gives it.
		check("the file system", vfsObj.SetStatAt(ctx, creds, &vfs.PathOperation{Root: upperRoot, Start: upperRoot},
			&vfs.SetStatOptions{Stat: linux.Statx{
				Mask: linux.STATX_UID | linux.STATX_GID | linux.STATX_MODE,
				UID:  tree.UID, GID: tree.GID, Mode: uint16(tree.Mode),
			}}))
		vfsObj.MustRegisterFilesystemType(overlay.Name, &overlay.FilesystemType{}, &vfs.RegisterFilesystemTypeOptions{})
		mntns, err = vfsObj.NewMountNamespace(ctx, creds, "", overlay.Name, &vfs.MountOptions{
			GetFilesystemOptions: vfs.GetFilesystemOptions{InternalData: overlay.FilesystemOptions{
				UpperRoot:  upperRoot,
				LowerRoots: []vfs.VirtualDentry{lower},
			}},
		}, k)
		check("the file system", err)
	}
	root := mntns.Root(ctx)
	defer root.DecRef(ctx)
	fs := &files{ctx: inNamespace{ctx, mntns}, vfs: vfsObj, creds: creds, root: root, dirs: map[string]int64{}}
	if unpacked {
		check("the image", unpack(all, fs))
		file.Close()
	}
	step("image")

	// What every container has beside its image: the kernel's own file
	// systems for processes, the system and devices, and memory for
	// shared memory.
	user := &vfs.RegisterFilesystemTypeOptions{AllowUserMount: true, AllowUserList: true}
	vfsObj.MustRegisterFilesystemType(proc.Name, &proc.FilesystemType{}, user)
	vfsObj.MustRegisterFilesystemType(sys.Name, &sys.FilesystemType{}, user)
	vfsObj.MustRegisterFilesystemType(devpts.Name, &devpts.FilesystemType{}, user)
	vfsObj.MustRegisterFilesystemType(devtmpfs.Name, &devtmpfs.FilesystemType{}, user)
	vfsObj.MustRegisterFilesystemType(dev.Name, &dev.FilesystemType{}, &vfs.RegisterFilesystemTypeOptions{})
	check("the devices", memdev.Register(vfsObj))
	check("the devices", ttydev.Register(vfsObj))
	for _, m := range []struct {
		at, kind string
		data     any
	}{
		{"/proc", proc.Name, &proc.InternalData{}},
		{"/sys", sys.Name, &sys.InternalData{}},
		{"/dev", dev.Name, nil},
		{"/dev/pts", devpts.Name, nil},
		{"/dev/shm", tmpfs.Name, nil},
	} {
		check(m.at, fs.mkdirAll(m.at))
		_, err := vfsObj.MountAt(ctx, creds, "none", fs.at(m.at), m.kind, &vfs.MountOptions{
			GetFilesystemOptions: vfs.GetFilesystemOptions{InternalData: m.data, InternalMount: true},
		})
		check(m.at, err)
	}
	check("the names", fs.names(desc.hostname, desc.hosts, desc.dns, desc.network))
	step("mounts")

	// Files in memory, where they were asked for.
	for _, at := range desc.tmpfs {
		at = path.Clean("/" + at)
		check(at, fs.mkdirAll(at))
		_, err := vfsObj.MountAt(ctx, creds, "none", fs.at(at), tmpfs.Name, &vfs.MountOptions{
			GetFilesystemOptions: vfs.GetFilesystemOptions{Data: "mode=1777"},
		})
		check(at, err)
	}

	// The container's directories of the host, if it was given any: file
	// systems that read and write the host's files as they are.
	var shared *hostFSType
	if len(desc.volumes) > 0 {
		shared = &hostFSType{mf: k.MemoryFile()}
		vfsObj.MustRegisterFilesystemType(hostFSName, shared, &vfs.RegisterFilesystemTypeOptions{})
		for handle, v := range desc.volumes {
			check(v.place, fs.mount(handle, path.Clean("/"+v.place), v.readOnly))
		}
		step("directory")
	}

	// The container's own files are as they are now, if that was asked
	// for: what is mounted over them is written all the same.
	if desc.readOnly {
		check("the file system", vfsObj.SetMountReadOnly(root.Mount(), true))
	}

	// The container's first process: its command, its user, its
	// environment and its directory, as the description says, or else
	// the image.
	argv := desc.argv(config)
	if len(argv) == 0 {
		check("the command", fmt.Errorf("the image names none, and none was given"))
	}
	// Its standard streams: a terminal of its own if the kernel's are a
	// terminal, and the kernel's streams otherwise.
	rows, cols, atTerminal := hostTerminal()
	box := &container{k: k, fs: fs, mntns: mntns, userns: userns, config: config, desc: desc, outside: outside}
	args, err := box.process(desc, argv, atTerminal)
	check("the process", err)
	fdTable := k.NewFDTable()
	args.FDTable = fdTable
	var pipes *streams
	if !atTerminal {
		pipes, err = newStreams(ctx, k, fdTable, args.Credentials)
		check("the descriptors", err)
	}
	args.Filename, err = fsuser.ResolveExecutablePath(args.NewContext(k), &args)
	check(argv[0], err)
	tg, _, err := k.CreateProcess(args)
	check(argv[0], err)
	box.first = tg
	step("process")
	var term *terminal
	if atTerminal {
		term, err = newTerminal(fs, tg, fdTable, rows, cols)
		check("the terminal", err)
		term.carry()
		step("terminal")
	}
	if pipes != nil {
		pipes.carry()
	}
	passOn(tg, term)
	// Starting the kernel starts the processes it has.
	check("the kernel's start", k.Start())
	// From now on, commands for the running container are taken.
	if desc.control != nil {
		go box.commands(poll, *desc.control)
	}
	tg.WaitExited()
	if term != nil {
		term.finish()
	}
	if pipes != nil {
		pipes.finish()
	}
	if outside != nil {
		// With its first process, the container's other processes end,
		// and their connections. What they sent last still goes out.
		over := make(chan struct{})
		go func() {
			k.WaitExited()
			outside.finish(3 * gotime.Second)
			close(over)
		}()
		select {
		case <-over:
		case <-gotime.After(5 * gotime.Second):
		}
	}
	step("over")

	// What was changed in mapped memory and is not on the host yet goes
	// there now, whoever still has it mapped.
	if shared != nil {
		for _, made := range shared.made {
			made.flush(ctx)
		}
	}

	// How its first process ended: as a shell says it, 128 and the
	// signal's number for a signal.
	status := tg.ExitStatus()
	if status.Signaled() {
		os.Exit(128 + int(status.TerminationSignal()))
	}
	os.Exit(int(status.ExitStatus()))
}

// What this program takes of the container's memory for itself: its own
// code and what it keeps in mind of the container, and the translated
// code of the container's processes, which the host counts too. It is
// about 140 MiB for a container that does nothing and grows slowly with
// what the container does.
const ownMemory = 192 << 20

// The least that is left for the container's processes and files.
const leastMemory = 48 << 20

// withMemory sets this program up for a container that may have limit
// bytes of the host's memory. The host holds the limit: it ends the
// container when more is asked for. So that it does not come to that,
// the container's processes and files together get what is left beside
// this program's own part, and no more: a process that wants more is
// refused the memory, and ends with the signal for that. And they are
// told that this is all the memory there is.
func withMemory(limit uint64) error {
	if limit < ownMemory+leastMemory {
		return fmt.Errorf("%d bytes are not enough: a container needs %d MiB at least, %d MiB of them for its kernel", limit, (ownMemory+leastMemory)>>20, ownMemory>>20)
	}
	left := limit - ownMemory
	pgalloc.MaxFileSize = left
	usage.MinimumTotalMemoryBytes = left
	usage.MaximumTotalMemoryBytes = left
	// This program collects its garbage before it has much of it.
	debug.SetMemoryLimit(ownMemory / 2)
	return nil
}

// container is what a process of the container is made from.
type container struct {
	k      *kernel.Kernel
	fs     *files
	mntns  *vfs.MountNamespace
	userns *auth.UserNamespace
	// What the image says, and what was said when the container started.
	config *config
	desc   *description
	// The container's first process, once it is made: the container ends
	// with it.
	first *kernel.ThreadGroup
	// The container's way out, if it has a network.
	outside *network
}

// process describes a process of the container that runs argv. Its user,
// its directory and its environment are what ask says; where ask says
// nothing, what was said when the container started; and where that says
// nothing, what the image says. It has no descriptors yet.
func (c *container) process(ask *description, argv []string, atTerminal bool) (kernel.CreateProcessArgs, error) {
	none := kernel.CreateProcessArgs{}
	ctx := c.k.SupervisorContext()
	// Root, if nobody says otherwise. Anyone but root has none of root's
	// powers.
	uid, gid, more, err := c.fs.who(cmp.Or(ask.user, c.desc.user, c.config.User, "0"))
	if err != nil {
		return none, fmt.Errorf("the user: %w", err)
	}
	groups := make([]auth.KGID, len(more))
	for i, g := range more {
		groups[i] = auth.KGID(g)
	}
	creds := auth.NewUserCredentials(auth.KUID(uid), auth.KGID(gid), groups, nil, c.userns)
	// The directory is made if it is not there, as Docker does.
	wd := path.Clean("/" + cmp.Or(ask.workdir, c.desc.workdir, c.config.WorkingDir))
	if err := c.fs.mkdirAll(wd); err != nil {
		return none, fmt.Errorf("%s: %w", wd, err)
	}
	var over []string
	if ask != c.desc {
		over = ask.env
	}
	envv, err := fsuser.MaybeAddExecUserHome(ctx, c.mntns, creds.RealKUID, c.desc.environment(c.config, atTerminal, over))
	if err != nil {
		return none, fmt.Errorf("the user's directory: %w", err)
	}
	// As many open files as Docker lets a container have. With no limit
	// at all, a program that raises its own to what is allowed asks for
	// more than there can be, and is refused.
	most := limits.NewLimitSet()
	most.SetUnchecked(limits.NumberOfFiles, limits.Limit{Cur: 1 << 20, Max: 1 << 20})
	// The process gets a reference to the container's files of its own.
	c.mntns.IncRef()
	return kernel.CreateProcessArgs{
		Argv:                 argv,
		Envv:                 envv,
		WorkingDirectory:     wd,
		Credentials:          creds,
		Umask:                0022,
		Limits:               most,
		MaxSymlinkTraversals: linux.MaxSymlinkTraversals,
		UTSNamespace:         c.k.RootUTSNamespace(),
		IPCNamespace:         c.k.RootIPCNamespace(),
		PIDNamespace:         c.k.RootPIDNamespace(),
		MountNamespace:       c.mntns,
		ContainerID:          "container",
	}, nil
}
