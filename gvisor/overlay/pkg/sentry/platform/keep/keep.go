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

// Package keep is a platform for the gofers-keep nucleus.
//
// The Sentry runs inside a sandbox of the nucleus, as translated and
// checked code. It cannot run application code itself, and there is no
// host kernel under it to ask for processes. It asks the nucleus's
// supervisor instead, with six calls that look like system calls with
// numbers Linux does not use:
//
//   - an address space is one more sandbox (space_new, space_free);
//   - MapFile and Unmap map pages of a memory file into it (space_map,
//     space_unmap);
//   - Switch lets the calling thread go on in that sandbox with the
//     application's registers, until the application makes a system call
//     or faults (switch);
//   - Interrupt makes it come back (interrupt).
//
// The application's code is translated and checked like the Sentry's own.
// The contract is in supervisor/src/platform.rs of gofers-keep.
package keep

import (
	"encoding/binary"
	"fmt"
	"math"
	"sync/atomic"
	"unsafe"

	"golang.org/x/sys/unix"
	"gvisor.dev/gvisor/pkg/abi/linux"
	pkgcontext "gvisor.dev/gvisor/pkg/context"
	"gvisor.dev/gvisor/pkg/hostarch"
	"gvisor.dev/gvisor/pkg/seccomp"
	"gvisor.dev/gvisor/pkg/sentry/arch"
	"gvisor.dev/gvisor/pkg/sentry/memmap"
	"gvisor.dev/gvisor/pkg/sentry/platform"
)

// The calls.
const (
	sysSpaceNew   = 0x4B00
	sysSpaceFree  = 0x4B01
	sysSpaceMap   = 0x4B02
	sysSpaceUnmap = 0x4B03
	sysSwitch     = 0x4B04
	sysInterrupt  = 0x4B05
)

// Why a switch came back.
const (
	whySyscall     = 0
	whyFault       = 1
	whyInterrupted = 2
	whyIllegal     = 3
)

// The kinds of access, for space_map and for a fault.
const (
	accessRead  = 1
	accessWrite = 2
	accessExec  = 4
)

// An application's address space is a region of 4 GiB. The first 64 KiB
// are the nucleus's, and the last megabyte is the supervisor's, for its
// table of jumps.
const (
	regionSize     = 1 << 32
	minUserAddress = 0x10000
	maxUserAddress = regionSize - 1<<20
)

// state is the block of registers that a switch passes to the supervisor
// and gets back.
type state struct {
	x      [31]uint64
	sp     uint64
	pc     uint64
	flags  uint64
	tp     uint64
	addr   uint64
	access uint64
	_      [3]uint64
	v      [64]uint64
}

// Where the SIMD registers are in the floating-point state: behind the
// head of Linux's fpsimd_context and its two control words.
const fpVRegs = 16

// The flags among the bits of pstate.
const nzcv = 0xF0000000

// Keep is the platform.
type Keep struct {
	platform.NoCPUPreemptionDetection
	platform.NoCPUNumbers
}

// New returns the platform.
func New() *Keep {
	arch.ConfigureAddressSpace(regionSize)
	return &Keep{}
}

// SupportsAddressSpaceIO implements platform.Platform.SupportsAddressSpaceIO.
func (*Keep) SupportsAddressSpaceIO() bool { return false }

// HaveGlobalMemoryBarrier implements platform.Platform.HaveGlobalMemoryBarrier.
func (*Keep) HaveGlobalMemoryBarrier() bool { return false }

// GlobalMemoryBarrier implements platform.Platform.GlobalMemoryBarrier.
func (*Keep) GlobalMemoryBarrier() error {
	panic("the keep platform has no global memory barrier")
}

// MapUnit implements platform.Platform.MapUnit. A mapping costs one call,
// however large it is.
func (*Keep) MapUnit() uint64 { return 0 }

// MinUserAddress implements platform.Platform.MinUserAddress.
func (*Keep) MinUserAddress() hostarch.Addr { return minUserAddress }

// MaxUserAddress implements platform.Platform.MaxUserAddress.
func (*Keep) MaxUserAddress() hostarch.Addr { return maxUserAddress }

// ConcurrencyCount implements platform.Platform.ConcurrencyCount.
func (*Keep) ConcurrencyCount() int { return math.MaxInt }

// SeccompInfo implements platform.Platform.SeccompInfo.
func (*Keep) SeccompInfo() platform.SeccompInfo {
	return platform.StaticSeccompInfo{
		PlatformName: "keep",
		Filters: seccomp.MakeSyscallRules(map[uintptr]seccomp.SyscallRule{
			sysSpaceNew:   seccomp.MatchAll{},
			sysSpaceFree:  seccomp.MatchAll{},
			sysSpaceMap:   seccomp.MatchAll{},
			sysSpaceUnmap: seccomp.MatchAll{},
			sysSwitch:     seccomp.MatchAll{},
			sysInterrupt:  seccomp.MatchAll{},
		}),
	}
}

// NewAddressSpace implements platform.Platform.NewAddressSpace.
func (*Keep) NewAddressSpace(platform.AddressSpaceOptions) (platform.AddressSpace, error) {
	id, _, errno := unix.RawSyscall(sysSpaceNew, 0, 0, 0)
	if errno != 0 {
		return nil, fmt.Errorf("no sandbox for an address space: %w", errno)
	}
	return &addressSpace{id: id}, nil
}

// addressSpace is a sandbox of the nucleus.
type addressSpace struct {
	platform.NoAddressSpaceIO
	id uintptr
}

// MapFile implements platform.AddressSpace.MapFile.
func (as *addressSpace) MapFile(addr hostarch.Addr, f memmap.File, fr memmap.FileRange, at hostarch.AccessType, precommit bool) error {
	fd, err := f.DataFD(fr)
	if err != nil {
		return err
	}
	var access uintptr
	if at.Read {
		access |= accessRead
	}
	if at.Write {
		access |= accessWrite
	}
	if at.Execute {
		access |= accessExec
	}
	_, _, errno := unix.RawSyscall6(sysSpaceMap, as.id, uintptr(addr), uintptr(fr.Length()), uintptr(fd), uintptr(fr.Start), access)
	if errno != 0 {
		return errno
	}
	return nil
}

// Unmap implements platform.AddressSpace.Unmap.
func (as *addressSpace) Unmap(addr hostarch.Addr, length uint64) {
	if _, _, errno := unix.RawSyscall(sysSpaceUnmap, as.id, uintptr(addr), uintptr(length)); errno != 0 {
		panic(fmt.Sprintf("space_unmap(%#x, %#x) failed: %v", addr, length, errno))
	}
}

// Release implements platform.AddressSpace.Release.
func (as *addressSpace) Release() {
	unix.RawSyscall(sysSpaceFree, as.id, 0, 0)
}

// PreFork implements platform.AddressSpace.PreFork.
func (*addressSpace) PreFork() {}

// PostFork implements platform.AddressSpace.PostFork.
func (*addressSpace) PostFork() {}

// PrepareForPtrace implements platform.AddressSpace.PrepareForPtrace.
func (*addressSpace) PrepareForPtrace(pkgcontext.Context, platform.MemoryManager) error {
	return nil
}

// UserModifiedGS implements platform.AddressSpace.UserModifiedGS.
func (*addressSpace) UserModifiedGS(pkgcontext.Context, platform.MemoryManager) error {
	return nil
}

// The numbers of the contexts, for interrupt.
var lastContext atomic.Uint64

// context is what one application thread runs with.
type context struct {
	platform.NoCPUNumbers
	id uint64
	st state
}

// NewContext implements platform.Platform.NewContext.
func (*Keep) NewContext(pkgcontext.Context) platform.Context {
	return &context{id: lastContext.Add(1)}
}

// Switch implements platform.Context.Switch.
func (c *context) Switch(ctx pkgcontext.Context, mm platform.MemoryManager, ac *arch.Context64, cpu int32) (*linux.SignalInfo, hostarch.AccessType, error) {
	as := mm.AddressSpace().(*addressSpace)
	st := &c.st
	regs := &ac.Regs
	st.x = regs.Regs
	st.sp, st.pc, st.flags, st.tp = regs.Sp, regs.Pc, regs.Pstate&nzcv, regs.TPIDR_EL0
	fp := []byte(*ac.FloatingPointData())
	for i := range st.v {
		st.v[i] = binary.LittleEndian.Uint64(fp[fpVRegs+8*i:])
	}

	why, _, errno := unix.Syscall(sysSwitch, as.id, uintptr(c.id), uintptr(unsafe.Pointer(st)))
	if errno != 0 {
		return nil, hostarch.NoAccess, errno
	}

	regs.Regs = st.x
	regs.Sp, regs.Pc, regs.TPIDR_EL0 = st.sp, st.pc, st.tp
	regs.Pstate = regs.Pstate&^nzcv | st.flags&nzcv
	for i := range st.v {
		binary.LittleEndian.PutUint64(fp[fpVRegs+8*i:], st.v[i])
	}

	switch why {
	case whySyscall:
		return nil, hostarch.NoAccess, nil
	case whyInterrupted:
		return nil, hostarch.NoAccess, platform.ErrContextInterrupt
	case whyFault:
		info := linux.SignalInfo{Signo: int32(linux.SIGSEGV), Code: 1 /* SEGV_MAPERR */}
		info.SetAddr(st.addr)
		at := hostarch.AccessType{
			Read:    st.access == accessRead,
			Write:   st.access == accessWrite,
			Execute: st.access == accessExec,
		}
		return &info, at, platform.ErrContextSignal
	case whyIllegal:
		info := linux.SignalInfo{Signo: int32(linux.SIGILL), Code: 1 /* ILL_ILLOPC */}
		info.SetAddr(st.pc)
		return &info, hostarch.NoAccess, platform.ErrContextSignal
	default:
		panic(fmt.Sprintf("switch came back for reason %d", why))
	}
}

// Interrupt implements platform.Context.Interrupt.
func (c *context) Interrupt() {
	unix.RawSyscall(sysInterrupt, uintptr(c.id), 0, 0)
}

// Preempt implements platform.Context.Preempt.
func (c *context) Preempt() {}

// Release implements platform.Context.Release.
func (*context) Release() {}

// FullStateChanged implements platform.Context.FullStateChanged.
func (*context) FullStateChanged() {}

// PullFullState implements platform.Context.PullFullState.
func (*context) PullFullState(platform.AddressSpace, *arch.Context64) error { return nil }

// PrepareSleep implements platform.Context.PrepareSleep.
func (*context) PrepareSleep() {}

// PrepareUninterruptibleSleep implements platform.Context.PrepareUninterruptibleSleep.
func (*context) PrepareUninterruptibleSleep() {}

// PrepareStop implements platform.Context.PrepareStop.
func (*context) PrepareStop() {}

// PrepareExecve implements platform.Context.PrepareExecve.
func (*context) PrepareExecve() {}

// PrepareExit implements platform.Context.PrepareExit.
func (*context) PrepareExit() {}

type constructor struct{}

// New implements platform.Constructor.New.
func (*constructor) New(platform.Options) (platform.Platform, error) {
	return New(), nil
}

// PrecompiledSeccompInfo implements platform.Constructor.PrecompiledSeccompInfo.
func (*constructor) PrecompiledSeccompInfo() []platform.SeccompInfo {
	return []platform.SeccompInfo{(*Keep)(nil).SeccompInfo()}
}

func init() {
	platform.Register("keep", &constructor{})
}
