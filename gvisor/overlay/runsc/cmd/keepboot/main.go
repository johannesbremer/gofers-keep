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

// Binary keepboot boots gVisor's kernel on the platform for the
// gofers-keep nucleus and runs one program in it.
//
// It is what runsc's boot does, without the plumbing: no container
// description, no control socket, no gofer. The programs it can run are
// static Linux binaries that are built into this one; the first argument
// says which, and the others are the program's. The program runs with a
// file system in memory that holds nothing else. What it writes to its
// standard output and error is shown when it is over, with how it ended.
//
//	keepboot PROGRAM [ARGUMENT]...
package main

import (
	"embed"
	"fmt"
	"os"

	"gvisor.dev/gvisor/pkg/abi/linux"
	"gvisor.dev/gvisor/pkg/cpuid"
	"gvisor.dev/gvisor/pkg/fspath"
	"gvisor.dev/gvisor/pkg/memutil"
	"gvisor.dev/gvisor/pkg/sentry/fsimpl/cgroup2fs"
	"gvisor.dev/gvisor/pkg/sentry/fsimpl/tmpfs"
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
	"gvisor.dev/gvisor/pkg/sentry/vfs"
	"gvisor.dev/gvisor/pkg/usermem"
)

// The programs. gvisor/build.sh puts them here.
//
//go:embed apps
var apps embed.FS

func check(what string, err error) {
	if err != nil {
		fmt.Fprintf(os.Stderr, "keepboot: %s: %v\n", what, err)
		os.Exit(1)
	}
}

func step(what string) {
	if os.Getenv("KEEPBOOT_TRACE") != "" {
		fmt.Fprintf(os.Stderr, "keepboot: %s\n", what)
	}
}

func main() {
	if len(os.Args) < 2 {
		fmt.Fprintln(os.Stderr, "usage: keepboot PROGRAM [ARGUMENT]...")
		os.Exit(2)
	}
	app, err := apps.ReadFile("apps/" + os.Args[1])
	check("the program", err)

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
		RootUTSNamespace:     kernel.NewUTSNamespace("keep", "keep", userns),
		RootIPCNamespace:     kernel.NewIPCNamespace(userns),
		RootPIDNamespace:     kernel.NewRootPIDNamespace(userns),
		MaxFDLimit:           kernel.MaxFdLimit,
		Cgroup2FSInit:        cgroup2fs.NewFilesystem,
	}))
	step("kernel")

	// A file system in memory, with the program and a file for what it
	// writes.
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
	open := func(path string, flags uint32, mode linux.FileMode) *vfs.FileDescription {
		fd, err := vfsObj.OpenAt(ctx, creds, &vfs.PathOperation{
			Root:  root,
			Start: root,
			Path:  fspath.Parse(path),
		}, &vfs.OpenOptions{Flags: flags, Mode: mode})
		check(path, err)
		return fd
	}
	file := open("/app", linux.O_CREAT|linux.O_WRONLY, 0755)
	_, err = file.Write(ctx, usermem.BytesIOSequence(app), vfs.WriteOptions{})
	check("/app", err)
	file.DecRef(ctx)
	out := open("/out", linux.O_CREAT|linux.O_RDWR, 0644)
	step("file system")

	// The program, with an empty file as its standard input and the
	// other file as its standard output and error.
	in := open("/in", linux.O_CREAT|linux.O_RDONLY, 0644)
	fdTable := k.NewFDTable()
	for fd, file := range []*vfs.FileDescription{in, out, out} {
		_, err := fdTable.NewFDAt(ctx, int32(fd), file, kernel.FDFlags{})
		check("the descriptors", err)
	}
	tg, _, err := k.CreateProcess(kernel.CreateProcessArgs{
		Filename:             "/app",
		Argv:                 os.Args[1:],
		WorkingDirectory:     "/",
		Credentials:          creds,
		FDTable:              fdTable,
		Umask:                0022,
		Limits:               limits.NewLimitSet(),
		MaxSymlinkTraversals: linux.MaxSymlinkTraversals,
		UTSNamespace:         k.RootUTSNamespace(),
		IPCNamespace:         k.RootIPCNamespace(),
		PIDNamespace:         k.RootPIDNamespace(),
		MountNamespace:       mntns,
		ContainerID:          "keep",
	})
	check("the process", err)
	step("process")
	// Starting the kernel starts the processes it has.
	check("the kernel's start", k.Start())
	step("started")
	tg.WaitExited()
	step("exited")

	// What it wrote, and how it ended.
	written := make([]byte, 1<<20)
	n, _ := out.PRead(ctx, usermem.BytesIOSequence(written), 0, vfs.ReadOptions{})
	os.Stdout.Write(written[:n])
	status := tg.ExitStatus()
	if status.Signaled() {
		fmt.Printf("keepboot: the program was ended by signal %d\n", status.TerminationSignal())
	} else {
		fmt.Printf("keepboot: the program left with %d\n", status.ExitStatus())
	}
}
