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
//	kernel [COMMAND [ARGUMENT]...]
//
// If the environment variable KERNEL_VOLUME names a directory of the
// container, the one directory of the host that the nucleus lets this
// program reach is copied there, and written back when the container's
// first process is over.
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
	"fmt"
	"io"
	"os"
	"path"
	"slices"
	"strings"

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
	_ "gvisor.dev/gvisor/pkg/sentry/syscalls/linux"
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
	// gVisor's own log is for whoever asks for it.
	if os.Getenv("KERNEL_LOG") == "" {
		log.SetTarget(log.GoogleEmitter{Writer: &log.Writer{Next: io.Discard}})
	}

	// What gVisor's own start does first: its random numbers and its
	// account of memory.
	check("random numbers", rand.Init())
	check("the account of memory", usage.Init())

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

	userns := auth.NewRootUserNamespace()
	creds := auth.NewRootCredentials(userns)
	check("the kernel", k.Init(kernel.InitKernelArgs{
		FeatureSet:           cpuid.HostFeatureSet().Fixed(),
		Timekeeper:           tk,
		RootUserNamespace:    userns,
		RootNetworkNamespace: inet.NewRootNamespace(nil, nil, userns),
		ApplicationCores:     1,
		Vdso:                 vdso,
		VdsoParams:           params,
		RootUTSNamespace:     kernel.NewUTSNamespace("container", "", userns),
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
	mntns, err := vfsObj.NewMountNamespace(ctx, creds, "", tmpfs.Name, &vfs.MountOptions{}, k)
	check("the file system", err)
	root := mntns.Root(ctx)
	defer root.DecRef(ctx)
	fs := &files{ctx: ctx, vfs: vfsObj, creds: creds, root: root}
	file, err := os.Open("/image")
	check("the image", err)
	config, err := unpack(file, fs)
	check("the image", err)
	file.Close()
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
	step("mounts")

	// The container's directory of the host, if it was given one: its
	// files are copied in now, and written back at the end.
	var shared *volume
	if at := os.Getenv("KERNEL_VOLUME"); at != "" {
		shared = &volume{fs: fs, at: path.Clean("/" + at), loaded: map[string]bool{}}
		check(shared.at, fs.mkdirAll(shared.at))
		check(shared.at, shared.load(0, shared.at))
		shared.note("symbolic links or special files were not copied into the container")
		step("directory")
	}

	// The container's first process: the command given here, or the one
	// the image names, with the image's environment and directory.
	argv := os.Args[1:]
	if len(argv) == 0 {
		argv = append(append(argv, config.Entrypoint...), config.Cmd...)
	}
	if len(argv) == 0 {
		check("the command", fmt.Errorf("the image names none, and none was given"))
	}
	if config.User != "" && config.User != "0" && config.User != "root" && config.User != "0:0" {
		check("the user", fmt.Errorf("%q: only root so far", config.User))
	}
	wd := config.WorkingDir
	if wd == "" {
		wd = "/"
	}
	// Its standard streams: a terminal of its own if the kernel's are a
	// terminal, and the kernel's streams otherwise.
	rows, cols, atTerminal := hostTerminal()
	envv := config.Env
	if atTerminal && !slices.ContainsFunc(envv, func(e string) bool { return strings.HasPrefix(e, "TERM=") }) {
		// What kind of terminal it is, for programs that draw on it: the
		// kind nearly every terminal understands.
		envv = append(slices.Clone(envv), "TERM=xterm")
	}
	fdTable := k.NewFDTable()
	if !atTerminal {
		for fd, flags := range []uint32{linux.O_RDONLY, linux.O_WRONLY, linux.O_WRONLY} {
			file, err := newStream(ctx, vfsObj, fd, flags)
			check("the descriptors", err)
			_, err = fdTable.NewFDAt(ctx, int32(fd), file, kernel.FDFlags{})
			check("the descriptors", err)
		}
	}
	args := kernel.CreateProcessArgs{
		Argv:                 argv,
		Envv:                 envv,
		WorkingDirectory:     wd,
		Credentials:          creds,
		FDTable:              fdTable,
		Umask:                0022,
		Limits:               limits.NewLimitSet(),
		MaxSymlinkTraversals: linux.MaxSymlinkTraversals,
		UTSNamespace:         k.RootUTSNamespace(),
		IPCNamespace:         k.RootIPCNamespace(),
		PIDNamespace:         k.RootPIDNamespace(),
		MountNamespace:       mntns,
		ContainerID:          "container",
	}
	args.Filename, err = fsuser.ResolveExecutablePath(args.NewContext(k), &args)
	check(argv[0], err)
	tg, _, err := k.CreateProcess(args)
	check(argv[0], err)
	step("process")
	var term *terminal
	if atTerminal {
		term, err = newTerminal(fs, tg, fdTable, rows, cols)
		check("the terminal", err)
		term.carry()
		step("terminal")
	}
	passOn(tg, term)
	// Starting the kernel starts the processes it has.
	check("the kernel's start", k.Start())
	tg.WaitExited()
	if term != nil {
		term.finish()
	}
	step("over")

	if shared != nil {
		check(shared.at, shared.store(0, shared.at))
		shared.note("files were not written back: symbolic links, special files, or files the host did not let be written")
	}

	// How its first process ended: as a shell says it, 128 and the
	// signal's number for a signal.
	status := tg.ExitStatus()
	if status.Signaled() {
		os.Exit(128 + int(status.TerminationSignal()))
	}
	os.Exit(int(status.ExitStatus()))
}
