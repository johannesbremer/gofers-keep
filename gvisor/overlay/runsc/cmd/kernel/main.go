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
// What the container writes to its standard output and error is shown when
// its first process is over, and this program leaves with that process's
// exit status.
//
// This is not gVisor's own way to start a container (runsc), which starts
// several processes of the host and passes them descriptors. There is no
// host to do that here.
package main

import (
	"fmt"
	"io"
	"os"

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
	"gvisor.dev/gvisor/pkg/usermem"
)

func check(what string, err error) {
	if err != nil {
		fmt.Fprintf(os.Stderr, "kernel: %s: %v\n", what, err)
		os.Exit(125)
	}
}

func step(what string) {
	if os.Getenv("KERNEL_TRACE") != "" {
		fmt.Fprintf(os.Stderr, "kernel: %s\n", what)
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
	in := fs.open("/.stdin", linux.O_CREAT|linux.O_RDONLY, 0600)
	out := fs.open("/.stdout", linux.O_CREAT|linux.O_RDWR, 0600)
	fdTable := k.NewFDTable()
	for fd, file := range []*vfs.FileDescription{in, out, out} {
		_, err := fdTable.NewFDAt(ctx, int32(fd), file, kernel.FDFlags{})
		check("the descriptors", err)
	}
	args := kernel.CreateProcessArgs{
		Argv:                 argv,
		Envv:                 config.Env,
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
	// Starting the kernel starts the processes it has.
	check("the kernel's start", k.Start())
	tg.WaitExited()
	step("over")

	// What the container wrote, and how its first process ended: as a
	// shell says it, 128 and the signal's number for a signal.
	written := make([]byte, 1<<16)
	for at := int64(0); ; {
		n, _ := out.PRead(ctx, usermem.BytesIOSequence(written), at, vfs.ReadOptions{})
		if n == 0 {
			break
		}
		os.Stdout.Write(written[:n])
		at += n
	}
	status := tg.ExitStatus()
	if status.Signaled() {
		os.Exit(128 + int(status.TerminationSignal()))
	}
	os.Exit(int(status.ExitStatus()))
}
