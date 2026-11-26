//! Signals for the guest's threads: the frame a handler is called with,
//! and the way back from it.
//!
//! Untrusted. A signal is delivered when its thread next gets its turn,
//! which is at an entry into the nucleus: there the whole thread is in the
//! context block, at the start of a block of guest code. The frame goes
//! onto the thread's own stack, as Linux on arm64 lays it out, so that a
//! handler can read the interrupted registers and change them, and
//! `rt_sigreturn` continues with what it finds there.
//!
//! A signal comes from a thread that sends it (`kill`, `tkill`, `tgkill`),
//! or from a fault in the guest's own code, which Linux reports to the
//! thread that faulted.

use crate::loader;
use crate::threads::{Registers, SP};
use alloc::vec;
use checker::gate::{Gate, Host};
use translator::CTX_EXCL;

/// `struct rt_sigframe` of Linux on arm64: `siginfo`, then `ucontext`.
const UC: usize = 128;
/// `uc_stack`, `uc_sigmask` and the registers in it.
const UC_STACK: usize = UC + 16;
const UC_SIGMASK: usize = UC + 40;
const REGS: usize = UC + 176 + 8;
const SAVED_SP: usize = REGS + 31 * 8;
const SAVED_PC: usize = SAVED_SP + 8;
const PSTATE: usize = SAVED_PC + 8;
/// The record with the SIMD registers: a tag, its size, two control
/// registers, then `v0` to `v31`.
const FPSIMD: usize = UC + 176 + 288;
const FPSIMD_MAGIC: u64 = 0x4650_8001;
const FPSIMD_SIZE: u64 = 528;
/// The whole frame.
const FRAME: usize = UC + 176 + 288 + 4096;

/// Where the flags and the SIMD registers are among a thread's registers.
const FLAGS: usize = 33;
const V: usize = 34;

const SA_ONSTACK: u64 = 0x0800_0000;
const SA_RESTORER: u64 = 0x0400_0000;
const SA_NODEFER: u64 = 0x4000_0000;
/// `si_code` of a signal sent with `tkill`.
const SI_TKILL: i32 = -6;

/// Where a signal comes from.
#[derive(Clone, Copy)]
pub enum Cause {
    /// A thread of the program sent it.
    Sent,
    /// The thread faulted: the code Linux gives the kind of fault, and the
    /// guest address it touched.
    Fault { code: i32, addr: u64 },
}

/// Call the handler `action` (handler, flags, restorer, mask) for `signal`
/// on the thread with registers `r`, which was to go on at `pc` (after a
/// fault: the instruction that faulted) with the signals `mask` blocked. `altstack` is the thread's alternate stack, and
/// `trampoline` the guest address of code that calls `rt_sigreturn`.
///
/// Returns where the thread goes on and the signals blocked meanwhile, or
/// `None` if the frame does not fit on the stack.
pub fn deliver<H: Host>(
    gate: &mut Gate<H>,
    r: &mut Registers,
    pc: u64,
    signal: u64,
    cause: Cause,
    action: &[u64; 4],
    mask: u64,
    altstack: &[u64; 3],
    trampoline: u64,
) -> Option<(u64, u64)> {
    let [handler, flags, restorer, blocked] = *action;
    let sp = r[SP];
    // The alternate stack, if the handler wants it and the thread is not
    // on it already.
    let [alt_sp, alt_flags, alt_size] = *altstack;
    let has_alt = alt_flags & 2 == 0 && alt_size != 0;
    let on_alt = has_alt && sp.wrapping_sub(alt_sp) < alt_size;
    let top = if flags & SA_ONSTACK != 0 && has_alt && !on_alt {
        alt_sp.checked_add(alt_size)?
    } else {
        sp
    };
    // The frame, and above it a record of the interrupted frame pointer
    // and return address, as a debugger expects.
    let frame = top.checked_sub(FRAME as u64 + 16)? & !15;
    let record = frame + FRAME as u64;
    let mut b = vec![0u8; FRAME + 16];
    let mut put = |at: usize, v: u64| b[at..at + 8].copy_from_slice(&v.to_le_bytes());
    // siginfo: the signal, then how it was sent and by whom (process 1),
    // or the kind of fault and the address.
    put(0, signal);
    match cause {
        Cause::Sent => {
            put(8, SI_TKILL as u32 as u64);
            put(16, 1);
        }
        Cause::Fault { code, addr } => {
            put(8, code as u32 as u64);
            put(16, addr);
            // The address again, where the saved registers start.
            put(REGS - 8, addr);
        }
    }
    // ucontext: the alternate stack, the blocked signals, the registers.
    put(UC_STACK, alt_sp);
    put(UC_STACK + 8, if on_alt { 1 } else { alt_flags });
    put(UC_STACK + 16, alt_size);
    put(UC_SIGMASK, mask);
    for i in 0..31 {
        put(REGS + 8 * i, r[i]);
    }
    put(SAVED_SP, sp);
    put(SAVED_PC, pc);
    put(PSTATE, r[FLAGS] & 0xF000_0000);
    put(FPSIMD, FPSIMD_MAGIC | FPSIMD_SIZE << 32);
    for i in 0..64 {
        put(FPSIMD + 16 + 8 * i, r[V + i]);
    }
    put(FRAME, r[29]);
    put(FRAME + 8, r[30]);
    loader::put(gate, frame, &b)?;
    // An exclusive load that the handler interrupts has lost its store:
    // the handler, or what runs before it is over, may write there.
    if !gate.write(CTX_EXCL, 0) {
        return None;
    }
    // handler(signal, &info, &context), to return into the trampoline.
    r[0] = signal;
    r[1] = frame;
    r[2] = frame + UC as u64;
    r[29] = record;
    r[30] = if flags & SA_RESTORER != 0 {
        restorer
    } else {
        trampoline
    };
    r[SP] = frame;
    let own = if flags & SA_NODEFER != 0 {
        0
    } else {
        1 << (signal - 1)
    };
    Some((handler, mask | blocked | own))
}

/// `rt_sigreturn`: continue with the registers in the frame at the
/// thread's stack pointer. Returns where the thread goes on and the
/// signals that are blocked again, or `None` if there is no memory there.
pub fn restore<H: Host>(gate: &mut Gate<H>, r: &mut Registers) -> Option<(u64, u64)> {
    // A pair the handler left open is not the interrupted code's.
    if !gate.write(CTX_EXCL, 0) {
        return None;
    }
    let frame = r[SP];
    let word = |at: usize| gate.read(frame.checked_add(at as u64)?);
    let mask = word(UC_SIGMASK)?;
    for i in 0..31 {
        r[i] = word(REGS + 8 * i)?;
    }
    let (sp, pc) = (word(SAVED_SP)?, word(SAVED_PC)?);
    r[FLAGS] = word(PSTATE)? & 0xF000_0000;
    if word(FPSIMD)? == FPSIMD_MAGIC | FPSIMD_SIZE << 32 {
        for i in 0..64 {
            r[V + i] = word(FPSIMD + 16 + 8 * i)?;
        }
    }
    r[SP] = sp;
    Some((pc, mask))
}
