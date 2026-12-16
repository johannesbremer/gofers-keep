//! The translator: rewrites guest arm64 code into code the checker accepts.
//!
//! The translator is untrusted. Whatever it emits passes the checker before
//! the nucleus writes it into the code cache, so a bug here breaks the
//! guest program and nothing else. It is safe Rust without `unsafe`: it
//! acts only through the words it returns.
//!
//! # How guest state is kept
//!
//! * Guest `x0` to `x15`, `x19` to `x23` and `x29` are in the host register
//!   of the same number.
//! * The guest's stack pointer is in host `x25`, as a host address inside
//!   the tenant's region.
//! * Guest `x16` to `x18`, `x24` to `x28` and `x30` are in memory, in the
//!   context block at guest address [`CTX`]. The checker reserves the host
//!   registers `x18`, `x24` to `x28` and `x30`; host `x16` and `x17` are
//!   this translator's scratch registers.
//! * Guest addresses are offsets into the tenant's region. Every access goes
//!   through `add x26, x28, wN, uxtw`, which adds the region's base.
//! * The condition flags are the host's.
//!
//! # Blocks
//!
//! Guest code is translated a block at a time: a straight run of
//! instructions up to the first branch or system call. A block ends by
//! storing the guest address to continue at into the context block
//! ([`CTX_PC`]) and jumping to a save stub, which leaves for the nucleus.
//! The nucleus finds or makes the block for that address. Blocks are not
//! linked to each other yet, so every branch goes through the nucleus.
//!
//! # Entering the nucleus and coming back
//!
//! The nucleus's entry code keeps no register of the guest. It keeps what
//! the calling convention of the host keeps, and the flags. So translated
//! code saves the rest itself: a save stub ([`save_stub`]) stores `x0` to
//! `x15` into the context block and jumps to the nucleus's entry slot, and
//! the nucleus comes back to the restore stub ([`restore_stub`]), which
//! loads them again and jumps to the block the supervisor chose
//! ([`CTX_NEXT`]). Both stubs are ordinary translated code and pass the
//! checker like any other.
//!
//! # What is translated so far
//!
//! In their 64-bit and 32-bit forms: `movz`, `movn`, `movk`; `add`, `sub`
//! and their flag-setting forms with an immediate or a shifted register;
//! the logical operations with a shifted register or an immediate; moves of
//! bit fields, which include shifts by a constant and sign and zero
//! extension; conditional select; multiply-add and the long and high
//! multiplications; `cbz`, `cbnz`. Loads and
//! stores, zero-extending, any size, with an unsigned offset, a signed
//! offset, a register offset, and with the address written back before or
//! after; pairs of registers; `adr`, `adrp`; `b`, `bl`, `b.cond`, `br`,
//! `blr`, `ret`; `svc`; `nop`.
//!
//! The SIMD and floating-point registers are not in host registers at all.
//! They live in the context block, and the instructions that only move
//! them (loads, stores, constants, copies, logical operations) are emulated
//! with copies through a general-purpose register. Floating-point
//! arithmetic is not translated.
//!
//! The checker's whitelist has one addressing mode for the tenant's own
//! data, `[x26, #off]`. Everything else is built from it: the translator
//! computes the guest address with ordinary arithmetic, guards it into
//! `x26`, and writes a changed base register back itself. Anything else ends the
//! block with a jump to the nucleus's entry point for unsupported
//! instructions.
//!
//! The crate has no `unsafe` and no standard library (`no_std`): it cannot
//! reach files, the network, the clock or threads, and what it returns
//! depends on nothing but its arguments.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

use alloc::vec::Vec;

/// Guest address of the context block. It holds the guest registers that
/// have no host register, and the guest address to continue at.
pub const CTX: u64 = 0x4000;
/// What a guest reads in the system register `ctr_el0`: lines of 16384
/// bytes in the instruction cache and of 64 in the data cache, and no need
/// to clean the data cache after code was written.
pub const CTR: u64 = 0x9444_C00C;
/// The bytes of a line of the instruction cache, as `CTR` says it.
pub const CODE_LINE: u64 = 4 << (CTR & 15);
/// Guest address of the slot for the guest address to continue at.
pub const CTX_PC: u64 = CTX + 8 * 32;
/// Guest address of the slot for the guest's stack pointer, while the guest
/// is in the nucleus. Translated code keeps it in `x25`, as a host address.
pub const CTX_SP: u64 = CTX + 8 * 31;
/// Guest address of the slot that says why the nucleus was entered: 0 for
/// a system call, 1 to continue at `CTX_PC`, 2 for an instruction that is
/// not translated, 3 for an instruction the supervisor is to emulate, 4
/// after a fault in translated code, 5 to continue at `CTX_PC` after a
/// jump through a register.
pub const CTX_KIND: u64 = CTX + 8 * 33;
/// Guest address of the slot for the block to continue in, as the index of
/// its first word in the code cache. Written by the supervisor, read by
/// the restore stub.
pub const CTX_NEXT: u64 = CTX + 8 * 34;
/// Guest address of the slot for the guest's thread pointer, the system
/// register `tpidr_el0`.
pub const CTX_TP: u64 = CTX + 8 * 35;
/// Guest address of the slot for the guest's flags, as the system register
/// `nzcv` has them, while the guest is in the nucleus.
pub const CTX_FLAGS: u64 = CTX + 8 * 36;
/// Guest address of the slot that is all ones between an exclusive load
/// and the exclusive store that belongs to it, and 0 otherwise. The
/// supervisor makes it 0 when another thread gets its turn or a signal
/// handler is called, and the store then does not go through.
pub const CTX_EXCL: u64 = CTX + 8 * 37;
/// Guest address of the slot that counts down the jumps a thread makes
/// before it comes back to the nucleus by itself. Blocks jump to each
/// other without the nucleus. A jump to the address of the jumping
/// instruction or to a lower one, and every jump through a register,
/// takes one off this count first, and at 0 it enters the nucleus, so
/// that no thread runs for ever while another waits: code that jumps
/// only forward, to addresses that are in the code, comes to an end. The
/// supervisor fills the count up at every entry, and reads from what is
/// left how many such jumps the thread made.
pub const CTX_FUEL: u64 = CTX + 8 * 38;
/// Guest address of the guest's clock, in nanoseconds: what the timer's
/// count reads (`mrs xt, cntvct_el0`). The supervisor writes it at every
/// entry, so it goes on whenever the nucleus is entered.
pub const CTX_CLOCK: u64 = CTX + 8 * 39;
/// Guest address of 16 bytes where translated code keeps a SIMD register
/// that it borrows within one guest instruction.
pub const CTX_SPILL: u64 = CTX + 8 * 40;
/// Guest address of the table of jumps: for guest addresses that code
/// jumped to through a register, where their blocks are. 65536 entries of
/// two numbers: a guest address, and its block as the index of the
/// block's first word in the code cache. An entry is at the place that
/// bits 2 to 17 of its guest address give, with bits 16 to 31 mixed in
/// ([`jump_slot`]): the places that code jumps to through a register are
/// often multiples of 64, and 256 KiB apart is not far in a large
/// program. An entry of zeros is for no block, except the first, which is
/// where the guest address 0 has its place: fresh memory is an empty
/// table once the first entry says [`NO_JUMP`].
///
/// Translated code looks here before it enters the nucleus for a jump
/// through a register. The supervisor writes the table, in the last
/// megabyte of the region, which the supervisor gives to no program and
/// to no kernel in the sandbox for its applications. Like the context
/// block it is the guest's own memory: what a guest writes there sends its
/// own jumps astray, to other blocks of its own code cache, which it could
/// reach anyway.
///
/// A program with many places that it comes back to, such as a Java
/// machine, has that many addresses it jumps to through a register. With
/// 2048 entries, as the table had at first, most of its jumps found
/// another address at their place and entered the nucleus.
pub const JUMPS: u64 = 0xFFF0_0000;
/// How many entries the table of jumps has.
pub const JUMP_SLOTS: u64 = 1 << 16;
/// How many bytes it has.
pub const JUMPS_SIZE: u64 = 16 * JUMP_SLOTS;
/// Where the memory of the context block ends, and a program's own may
/// begin.
pub const CTX_END: u64 = 0x1_0000;
/// The guest address in an entry of the table of jumps that stands for no
/// block. No block starts at it: it is no multiple of 4.
pub const NO_JUMP: u64 = 2;

/// Guest address of the entry of the table of jumps for the guest address
/// `pc`.
pub const fn jump_slot(pc: u64) -> u64 {
    JUMPS + (((pc ^ (pc & 0xFFFF_FFFF) >> 14) & 0x3_FFFC) << 2)
}
/// Guest address of the SIMD and floating-point registers `v0` to `v31`,
/// 16 bytes each.
pub const CTX_V: u64 = CTX + 0x200;

/// Guest address of the slot for SIMD register `v`.
pub const fn vslot(v: u32) -> u64 {
    CTX_V + 16 * v as u64
}

/// Guest address of the slot for guest register `r`.
pub const fn slot(r: u32) -> u64 {
    CTX + 8 * r as u64
}

/// Is guest register `r` (0 to 30) kept in the context block?
pub const fn in_memory(r: u32) -> bool {
    matches!(r, 16 | 17 | 18 | 24 | 25 | 26 | 27 | 28 | 30)
}

/// Code-cache addresses of the stubs through which a block leaves for the
/// nucleus (see [`save_stub`]).
#[derive(Clone, Copy)]
pub struct Entries {
    /// Serve the guest's system call, then continue at `CTX_PC`.
    pub syscall: u64,
    /// Continue at `CTX_PC`.
    pub resolve: u64,
    /// The instruction at `CTX_PC` is not translated yet.
    pub unsupported: u64,
    /// The supervisor emulates the instruction at `CTX_PC`, then the guest
    /// continues behind it.
    pub emulate: u64,
    /// Continue at `CTX_PC`, which a jump through a register did not find
    /// in the table of jumps, or that came when the thread's count of
    /// jumps had run out.
    pub jump: u64,
}

/// The guest registers that are in host registers: `x0` to `x15`, `x19` to
/// `x23` and `x29`. The stubs move all of them to the context block and
/// back, so that the supervisor has the whole guest thread there: it can
/// emulate an instruction on it, or continue with another thread.
fn in_host(r: u32) -> bool {
    r < 31 && !in_memory(r)
}

/// The longest run of guest instructions in one block.
pub const MAX_BLOCK: usize = 32;

// Host registers with a fixed role.
/// `fmov dV, xN`: the low half of a SIMD register from a general one, and
/// zeros in the upper half.
const FMOV_TO_D: u32 = 0x9E67_0000;
/// `fmov vV.d[1], xN`: the upper half of a SIMD register.
const FMOV_TO_HIGH: u32 = 0x9EAF_0000;
/// `fmov xD, dV`: the low half of a SIMD register into a general one.
const FMOV_FROM_D: u32 = 0x9E66_0000;
/// `fmov xD, vV.d[1]`: the upper half.
const FMOV_FROM_HIGH: u32 = 0x9EAE_0000;

const T0: u32 = 16; // scratch
const T1: u32 = 17; // scratch
const RT: u32 = 24; // code target
const RS: u32 = 25; // guest stack pointer, as a host address
const RA: u32 = 26; // data address
const RC: u32 = 27; // base of the code cache
const RB: u32 = 28; // base of the region

fn fld(w: u32, lo: u32, len: u32) -> u32 {
    (w >> lo) & ((1 << len) - 1)
}

fn with_fld(w: u32, lo: u32, len: u32, v: u32) -> u32 {
    let mask = ((1 << len) - 1) << lo;
    (w & !mask) | ((v << lo) & mask)
}

fn sign_extend(v: u32, bits: u32) -> i64 {
    let shift = 64 - bits;
    ((v as i64) << shift) >> shift
}

/// What a load or store instruction does with its register.
#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Store,
    /// Load, with the upper bits of the register cleared.
    Load,
    /// Load, with the sign extended to 64 or to 32 bits.
    LoadSigned {
        to64: bool,
    },
    /// A hint that memory will be used. Nothing to do.
    Prefetch,
}

/// The kind of a load or store of general-purpose registers, from the
/// fields `size` and `opc` of its encoding.
fn kind(size: u32, opc: u32) -> Option<Kind> {
    match (opc, size) {
        (0, _) => Some(Kind::Store),
        (1, _) => Some(Kind::Load),
        (2, 3) => Some(Kind::Prefetch),
        (2, _) => Some(Kind::LoadSigned { to64: true }),
        (3, 0 | 1) => Some(Kind::LoadSigned { to64: false }),
        _ => None,
    }
}

/// How many bytes a load or store of a SIMD register moves, as a power of
/// two: 0 to 4, or more for an encoding that does not exist.
fn vscale(w: u32) -> u32 {
    if fld(w, 23, 1) == 1 {
        if fld(w, 30, 2) == 0 { 4 } else { 5 }
    } else {
        fld(w, 30, 2)
    }
}

/// What a register field of value 31 means in an instruction.
#[derive(Clone, Copy, PartialEq)]
enum R31 {
    Sp,
    Zr,
}

struct Out {
    /// Where the block jumps on to a guest address that is known when it
    /// is translated: the index of the first word of the code that enters
    /// the nucleus for it, and the guest address.
    exits: Vec<(u32, u64)>,
    words: Vec<u32>,
    at: u64,
    entries: Entries,
}

impl Out {
    fn here(&self) -> u64 {
        self.at + 4 * self.words.len() as u64
    }

    fn emit(&mut self, w: u32) {
        self.words.push(w);
    }

    /// `ldr xt, [x28, #off]`
    fn load_ctx(&mut self, t: u32, off: u64) {
        self.emit(0xF940_0000 | ((off / 8) as u32) << 10 | RB << 5 | t);
    }

    /// `str xt, [x28, #off]`
    fn store_ctx(&mut self, t: u32, off: u64) {
        self.emit(0xF900_0000 | ((off / 8) as u32) << 10 | RB << 5 | t);
    }

    /// `movz`/`movk`: `xd := v`
    fn mov_imm(&mut self, d: u32, v: u64) {
        self.emit(0xD280_0000 | ((v & 0xFFFF) as u32) << 5 | d);
        for hw in 1..4 {
            let chunk = ((v >> (16 * hw)) & 0xFFFF) as u32;
            if chunk != 0 {
                self.emit(0xF280_0000 | hw << 21 | chunk << 5 | d);
            }
        }
    }

    /// `b target`
    fn b(&mut self, target: u64) {
        let off = (target.wrapping_sub(self.here()) as i64) / 4;
        self.emit(0x1400_0000 | (off as u32 & 0x03FF_FFFF));
    }

    /// The host register that holds guest register `r`, loading it into
    /// `scratch` first if it lives in memory. `r` is not 31.
    fn read(&mut self, r: u32, scratch: u32) -> u32 {
        if in_memory(r) {
            self.load_ctx(scratch, slot(r));
            scratch
        } else {
            r
        }
    }

    /// As `read`, for a field in which 31 has the meaning `r31`. The guest's
    /// stack pointer is a guest address: `x25 - x28`.
    fn read31(&mut self, r: u32, r31: R31, scratch: u32) -> u32 {
        if r != 31 {
            self.read(r, scratch)
        } else if r31 == R31::Zr {
            31
        } else {
            // sub scratch, x25, x28
            self.emit(0xCB00_0000 | RB << 16 | RS << 5 | scratch);
            scratch
        }
    }

    /// The host register an instruction should write for guest register
    /// `r`. Follow the instruction with `finish(r, r31)`.
    fn dest(&self, r: u32, r31: R31) -> u32 {
        if r == 31 {
            if r31 == R31::Zr { 31 } else { T0 }
        } else if in_memory(r) {
            T0
        } else {
            r
        }
    }

    /// Put the value written through `dest(r, r31)` where it belongs.
    fn finish(&mut self, r: u32, r31: R31) {
        if r == 31 {
            if r31 == R31::Sp {
                // add x25, x28, w16, uxtw
                self.emit(0x8B20_4000 | T0 << 16 | RB << 5 | RS);
            }
        } else if in_memory(r) {
            self.store_ctx(T0, slot(r));
        }
    }

    /// `xd := xn + imm`, for any `imm` of up to 24 bits either way. `d` and
    /// `n` are host registers; `n` may be the same as `d`.
    fn add_imm(&mut self, d: u32, n: u32, imm: i64) {
        // add or sub xd, xn, #imm12 {, lsl #12}
        let op: u32 = if imm < 0 { 0xD100_0000 } else { 0x9100_0000 };
        let mag = imm.unsigned_abs() as u32;
        let (hi, lo) = ((mag >> 12) & 0xFFF, mag & 0xFFF);
        let mut from = n;
        if hi != 0 {
            self.emit(op | 1 << 22 | hi << 10 | from << 5 | d);
            from = d;
        }
        if lo != 0 || from != d {
            self.emit(op | lo << 10 | from << 5 | d);
        }
    }

    /// The guest's value of base register `rn` (31 is the stack pointer), in
    /// a host register: the register itself or `scratch`.
    fn base(&mut self, rn: u32, scratch: u32) -> u32 {
        self.read31(rn, R31::Sp, scratch)
    }

    /// Point `x26` at the guest address in host register `a`.
    fn guard(&mut self, a: u32) {
        // add x26, x28, wa, uxtw
        self.emit(0x8B20_4000 | a << 16 | RB << 5 | RA);
    }

    /// Give guest base register `rn` (31 is the stack pointer) the value in
    /// host register `v`.
    fn set_base(&mut self, rn: u32, v: u32) {
        if rn == 31 {
            // add x25, x28, wv, uxtw
            self.emit(0x8B20_4000 | v << 16 | RB << 5 | RS);
        } else if in_memory(rn) {
            self.store_ctx(v, slot(rn));
        } else if rn != v {
            // mov xrn, xv
            self.emit(0xAA00_03E0 | v << 16 | rn);
        }
    }

    /// A load or store of `1 << size` bytes between guest register `rt` (31
    /// is the zero register) and the memory at `[xb, #off]`, where `b` is
    /// `x25` or `x26` and `off` a multiple of the size. Uses `x16` for a
    /// register that lives in memory.
    fn access(&mut self, kind: Kind, size: u32, rt: u32, b: u32, off: u32) {
        let word = 0x3900_0000 | size << 30 | (off >> size) << 10 | b << 5;
        match kind {
            Kind::Store => {
                let t = self.read31(rt, R31::Zr, T0);
                self.emit(word | t);
            }
            Kind::Load | Kind::LoadSigned { .. } => {
                let t = self.dest(rt, R31::Zr);
                self.emit(word | 1 << 22 | t);
                if let Kind::LoadSigned { to64 } = kind {
                    // The whitelist has loads that zero-extend. Sign-extend
                    // afterwards: sxtb, sxth, sxtw xt, wt.
                    let top = (8 << size) - 1;
                    let sbfm: u32 = if to64 { 0x9340_0000 } else { 0x1300_0000 };
                    if t != 31 {
                        self.emit(sbfm | top << 10 | t << 5 | t);
                    }
                }
                self.finish(rt, R31::Zr);
            }
            Kind::Prefetch => {}
        }
    }

    /// Load or store SIMD register `v` (`1 << scale` bytes, `scale` up to 4)
    /// at `[x26, #off]`, through x16: the SIMD registers are the machine's
    /// while translated code runs. A load writes the whole register, with
    /// zeros above what it loads.
    fn vaccess(&mut self, is_load: bool, scale: u32, v: u32, off: u32) {
        let size = scale.min(3);
        let word = 0x3900_0000 | size << 30 | RA << 5 | T0;
        let at = |off: u32| (off >> size) << 10;
        if is_load {
            self.emit(word | 1 << 22 | at(off));
            self.emit(FMOV_TO_D | T0 << 5 | v);
            if scale == 4 {
                self.emit(word | 1 << 22 | at(off + 8));
                self.emit(FMOV_TO_HIGH | T0 << 5 | v);
            }
        } else {
            self.emit(FMOV_FROM_D | v << 5 | T0);
            self.emit(word | at(off));
            if scale == 4 {
                self.emit(FMOV_FROM_HIGH | v << 5 | T0);
                self.emit(word | at(off + 8));
            }
        }
    }

    /// After an access with a post-index: base `rn` (31 is the stack
    /// pointer) goes on by `xm`, or by `imm` if `rm` is 31.
    fn post_index(&mut self, rn: u32, rm: u32, imm: u32) {
        let b = self.base(rn, T1);
        if rm == 31 {
            self.add_imm(T1, b, imm as i64);
        } else {
            let m = self.read(rm, T0);
            // add x17, xb, xm
            self.emit(0x8B00_0000 | m << 16 | b << 5 | T1);
        }
        self.set_base(rn, T1);
    }

    /// Try the load of `1 << size` bytes at `[x26, #off]` and drop what it
    /// gives. An instruction that loads more than once tries its last load
    /// first. All its bytes lie on the pages of its first and its last
    /// byte, so once the last and the first load went through, none of its
    /// loads faults: a fault comes before the instruction has changed any
    /// register of the guest, and the instruction can run again.
    fn probe(&mut self, size: u32, off: u32) {
        self.emit(0x3940_0000 | size << 30 | (off >> size) << 10 | RA << 5 | T0);
    }

    /// As `probe`, for the last load of `vaccess` with the same `scale` and
    /// `off`.
    fn vprobe(&mut self, scale: u32, off: u32) {
        self.probe(scale.min(3), if scale == 4 { off + 8 } else { off });
    }

    /// Leave the block from the instruction at guest address `from`:
    /// continue at guest address `g`. One word of this, which is noted in
    /// `exits`, enters the nucleus for it until the supervisor makes it a
    /// jump to the block for `g`. A jump that does not go forward is
    /// counted first.
    fn exit_to(&mut self, g: u64, from: u64) {
        if g > from {
            self.exits.push((self.words.len() as u32, g));
            self.leave_to(g);
            return;
        }
        // cbnz x16, the word that is noted; the way into the nucleus; and
        // the word: a jump back to that way.
        self.count_jump();
        let branch = self.words.len();
        self.emit(0);
        self.leave_to(g);
        let word = self.words.len();
        self.words[branch] = 0xB500_0000 | ((word - branch) as u32) << 5 | T0;
        self.exits.push((word as u32, g));
        self.emit(0x1400_0000 | ((branch + 1).wrapping_sub(word) as u32 & 0x03FF_FFFF));
    }

    /// Take one off the count in [`CTX_FUEL`], and leave what remains in
    /// x16. `ldr x16, fuel; sub x16, x16, #1; str x16, fuel`: no flag
    /// changes.
    fn count_jump(&mut self) {
        self.load_ctx(T0, CTX_FUEL);
        self.emit(0xD100_0400 | T0 << 5 | T0);
        self.store_ctx(T0, CTX_FUEL);
    }

    /// Enter the nucleus to go on at guest address `g`, and never any
    /// other way.
    fn leave_to(&mut self, g: u64) {
        self.mov_imm(T0, g);
        self.store_ctx(T0, CTX_PC);
        self.b(self.entries.resolve);
    }
}

/// The instruction word at code-cache address `from` that jumps to
/// code-cache address `to`: `b to`. The supervisor puts it in the place of
/// the first word of an exit, once the block for the exit's guest address
/// is there.
pub fn jump(from: u64, to: u64) -> u32 {
    let off = (to.wrapping_sub(from) as i64) / 4;
    0x1400_0000 | (off as u32 & 0x03FF_FFFF)
}

/// The stub through which blocks leave for the nucleus, to be placed at
/// code-cache address `at`. It saves the guest's registers, stack pointer
/// and flags in the context block, notes `kind` in [`CTX_KIND`], and jumps
/// to the nucleus's entry slot at code-cache address `slot`.
pub fn save_stub(at: u64, kind: u64, slot: u64) -> Vec<u32> {
    let mut o = Out {
        exits: Vec::new(),
        words: Vec::new(),
        at,
        entries: NO_ENTRIES,
    };
    for r in (0..31).filter(|r| in_host(*r)) {
        o.store_ctx(r, self::slot(r));
    }
    // The stack pointer as a guest address: sub x16, x25, x28
    o.emit(0xCB00_0000 | RB << 16 | RS << 5 | T0);
    o.store_ctx(T0, CTX_SP);
    // The flags: mrs x16, nzcv
    o.emit(0xD53B_4200 | T0);
    o.store_ctx(T0, CTX_FLAGS);
    o.mov_imm(T0, kind);
    o.store_ctx(T0, CTX_KIND);
    o.b(slot);
    o.words
}

/// The stub the nucleus comes back to. It loads the guest's registers,
/// stack pointer and flags from the context block and jumps to the block
/// whose index the supervisor put into [`CTX_NEXT`]. It can be placed
/// anywhere.
pub fn restore_stub() -> Vec<u32> {
    let mut o = Out {
        exits: Vec::new(),
        words: Vec::new(),
        at: 0,
        entries: NO_ENTRIES,
    };
    // msr nzcv, x16
    o.load_ctx(T0, CTX_FLAGS);
    o.emit(0xD51B_4200 | T0);
    // add x25, x28, w16, uxtw
    o.load_ctx(T0, CTX_SP);
    o.emit(0x8B20_4000 | T0 << 16 | RB << 5 | RS);
    for r in (0..31).filter(|r| in_host(*r)) {
        o.load_ctx(r, self::slot(r));
    }
    o.load_ctx(T0, CTX_NEXT);
    // add x24, x27, w16, uxtw #2
    o.emit(0x8B20_4800 | T0 << 16 | RC << 5 | RT);
    // br x24
    o.emit(0xD61F_0000 | RT << 5);
    o.words
}

const NO_ENTRIES: Entries = Entries {
    syscall: 0,
    resolve: 0,
    unsupported: 0,
    emulate: 0,
    jump: 0,
};

/// A block of guest code, translated.
pub struct Block {
    /// The words, to be placed where the translator was told.
    pub words: Vec<u32>,
    /// Where the code for each guest instruction starts: entry `i` is the
    /// index of the first word for the instruction at `pc + 4 * i`. With
    /// it, an address in the translated code can be traced back to the
    /// guest instruction it belongs to.
    pub starts: Vec<u32>,
    /// Where the block goes on at a guest address that was known when it
    /// was translated: the index of the first word of the code that enters
    /// the nucleus for it, and the guest address. That word can be
    /// replaced by a jump to the block for the address ([`jump`]).
    pub exits: Vec<(u32, u64)>,
}

/// Translate the block of guest code that starts at guest address `pc`, to
/// be placed at code-cache address `at`. `read` gives the guest instruction
/// word at a guest address, or `None` where the guest has no memory.
///
/// The result is never empty.
pub fn translate(
    read: &mut dyn FnMut(u64) -> Option<u32>,
    pc: u64,
    at: u64,
    entries: &Entries,
) -> Vec<u32> {
    translate_block(read, pc, at, entries).words
}

/// As [`translate`], with what the supervisor needs to know of the block.
pub fn translate_block(
    read: &mut dyn FnMut(u64) -> Option<u32>,
    pc: u64,
    at: u64,
    entries: &Entries,
) -> Block {
    let mut o = Out {
        exits: Vec::with_capacity(2),
        words: Vec::with_capacity(8 * MAX_BLOCK),
        at,
        entries: *entries,
    };
    let mut starts = Vec::with_capacity(MAX_BLOCK);
    let mut pc = pc;
    let done = |o: Out, starts: Vec<u32>| Block {
        words: o.words,
        starts,
        exits: o.exits,
    };
    for _ in 0..MAX_BLOCK {
        starts.push(o.words.len() as u32);
        let Some(w) = read(pc) else {
            // No memory here. After other instructions, leave that to the
            // block that starts here, so that the guest may get the memory
            // in the meantime.
            if starts.len() == 1 {
                unsupported(&mut o, pc);
            } else {
                o.leave_to(pc);
            }
            return done(o, starts);
        };
        if !instruction(&mut o, pc, w) {
            return done(o, starts);
        }
        pc = pc.wrapping_add(4);
    }
    o.exit_to(pc, pc.wrapping_sub(4));
    done(o, starts)
}

/// What the translator makes of one guest instruction word, for tools that
/// look at a program before running it.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Fate {
    /// Translated: the code for it does what it does.
    Translated,
    /// Left to the supervisor, which emulates it or not.
    Emulated,
    /// Not known: a program that comes to it ends.
    Unknown,
}

/// What the translator makes of the guest instruction word `w`.
pub fn fate(w: u32) -> Fate {
    let entries = Entries {
        syscall: 0x1000,
        resolve: 0x1004,
        unsupported: 0x1008,
        emulate: 0x100c,
        jump: 0x1010,
    };
    let mut o = Out {
        exits: Vec::new(),
        words: Vec::new(),
        at: 0x2000,
        entries,
    };
    if instruction(&mut o, 0x40_0000, w) {
        return Fate::Translated;
    }
    // The last word of what was emitted, if it is the jump to `entry`.
    let jumps_to = |entry: u64| {
        let mut probe = Out {
            exits: Vec::new(),
            words: Vec::new(),
            at: 0x2000 + 4 * o.words.len().saturating_sub(1) as u64,
            entries,
        };
        probe.b(entry);
        o.words.last() == Some(&probe.words[0])
    };
    if jumps_to(entries.unsupported) {
        Fate::Unknown
    } else if jumps_to(entries.emulate) {
        Fate::Emulated
    } else {
        Fate::Translated
    }
}

/// Does the translator know the guest instruction word `w`?
pub fn supported(w: u32) -> bool {
    fate(w) != Fate::Unknown
}

/// Does the guest instruction word `w` store to memory? For telling what a
/// fault was about. Loads, and everything that is neither, give `false`.
pub fn is_store(w: u32) -> bool {
    // Loads and stores have bit 27 set and bit 25 clear.
    if w & 0x0A00_0000 != 0x0800_0000 {
        return false;
    }
    // The atomic instructions of ARMv8.1 load and store in one, and need
    // what a store needs: `casp`, `cas`, and `ldadd` and its like with
    // `swp`. Their bits 22 and 23 say in what order, not which way.
    if w & 0xBFA0_7C00 == 0x0820_7C00
        || w & 0x3FA0_7C00 == 0x08A0_7C00
        || (w & 0x3F20_0C00 == 0x3820_0000 && (fld(w, 15, 1) == 0 || fld(w, 12, 3) == 0))
    {
        return true;
    }
    match fld(w, 28, 2) {
        // One register: SIMD has the direction in bit 22 alone.
        3 if fld(w, 26, 1) == 1 => fld(w, 22, 1) == 0,
        3 => fld(w, 22, 2) == 0,
        // A word near the code is only ever loaded.
        1 => false,
        // Pairs, exclusives and SIMD structures.
        _ => fld(w, 22, 1) == 0,
    }
}

fn unsupported(o: &mut Out, pc: u64) {
    o.mov_imm(T0, pc);
    o.store_ctx(T0, CTX_PC);
    o.b(o.entries.unsupported);
}

/// An instruction that reads the registers in the five-bit fields at bit
/// positions `sources` and writes the register in the field at bit 0, where
/// 31 means the zero register in all of them, or in the destination the
/// stack pointer if `d31` says so. The instruction is emitted as it is, with
/// the registers that live in memory replaced by scratch registers.
///
/// Returns false, with nothing emitted, if more than two different source
/// registers live in memory: there are two scratch registers.
fn arith(o: &mut Out, w: u32, sources: &[u32], d31: R31) -> bool {
    let mut loaded: Vec<(u32, u32)> = Vec::new();
    for &lo in sources {
        let r = fld(w, lo, 5);
        if r != 31 && in_memory(r) && !loaded.iter().any(|(g, _)| *g == r) {
            if loaded.len() == 2 {
                return false;
            }
            loaded.push((r, [T0, T1][loaded.len()]));
        }
    }
    let mut word = w;
    for (r, scratch) in &loaded {
        o.load_ctx(*scratch, slot(*r));
        for &lo in sources {
            if fld(w, lo, 5) == *r {
                word = with_fld(word, lo, 5, *scratch);
            }
        }
    }
    let rd = fld(w, 0, 5);
    let d = o.dest(rd, d31);
    o.emit(with_fld(word, 0, 5, d));
    o.finish(rd, d31);
    true
}

/// Translate the guest instruction `w` at guest address `pc`. Returns
/// whether the block goes on after it.
fn instruction(o: &mut Out, pc: u64, w: u32) -> bool {
    let rd = fld(w, 0, 5);
    let rn = fld(w, 5, 5);
    let rm = fld(w, 16, 5);

    // nop
    if w == 0xD503_201F {
        return true;
    }
    // Bit 31 chooses between the 64-bit and the 32-bit form of the
    // arithmetic below. The register fields are the same in both.
    let is64 = w >> 31 == 1;
    // movn, movz, movk xd, #imm16, lsl #shift
    if w & 0x1F80_0000 == 0x1280_0000 && fld(w, 29, 2) != 1 && (is64 || fld(w, 21, 2) < 2) {
        let d = o.dest(rd, R31::Zr);
        if fld(w, 29, 2) == 3 && rd != 31 {
            // movk keeps the other bits of xd
            let s = o.read(rd, T0);
            debug_assert_eq!(s, d);
        }
        o.emit(with_fld(w, 0, 5, d));
        o.finish(rd, R31::Zr);
        return true;
    }
    // add, adds, sub, subs xd, xn, #imm
    if w & 0x1F80_0000 == 0x1100_0000 {
        let sets_flags = fld(w, 29, 1) == 1;
        let d31 = if sets_flags { R31::Zr } else { R31::Sp };
        let n = o.read31(rn, R31::Sp, T0);
        let d = o.dest(rd, d31);
        o.emit(with_fld(with_fld(w, 5, 5, n), 0, 5, d));
        o.finish(rd, d31);
        return true;
    }
    // add, adds, sub, subs xd, xn, xm, shift #amount
    // and, bic, orr, orn, eor, eon, ands, bics xd, xn, xm, shift #amount
    if ((w & 0x1F20_0000 == 0x0B00_0000 && fld(w, 22, 2) != 3) || w & 0x1F00_0000 == 0x0A00_0000)
        && (is64 || fld(w, 10, 6) < 32)
    {
        let n = o.read31(rn, R31::Zr, T0);
        let m = o.read31(rm, R31::Zr, T1);
        let d = o.dest(rd, R31::Zr);
        o.emit(with_fld(with_fld(with_fld(w, 16, 5, m), 5, 5, n), 0, 5, d));
        o.finish(rd, R31::Zr);
        return true;
    }
    // and, orr, eor, ands xd, xn, #mask
    if w & 0x1F80_0000 == 0x1200_0000 && (is64 || fld(w, 22, 1) == 0) {
        // The size of an element of the mask, less one.
        let imms = fld(w, 10, 6);
        let levels = match (fld(w, 22, 1), imms) {
            (1, _) => 63,
            (_, 0..32) => 31,
            (_, 32..48) => 15,
            (_, 48..56) => 7,
            (_, 56..60) => 3,
            (_, 60..62) => 1,
            _ => 0,
        };
        // An element of all ones is no mask: no CPU has that word.
        if imms & levels != levels {
            // A CPU ignores the bits of the rotation that are beyond the
            // element. The checker accepts no word that has them, so they
            // are taken off: it is the same instruction.
            let w = with_fld(w, 16, 6, fld(w, 16, 6) & levels);
            let d31 = if fld(w, 29, 2) == 3 { R31::Zr } else { R31::Sp };
            if arith(o, w, &[5], d31) {
                return true;
            }
        }
    }
    // sbfm, bfm, ubfm xd, xn, #immr, #imms
    if w & 0x1F80_0000 == 0x1300_0000
        && fld(w, 29, 2) != 3
        && fld(w, 31, 1) == fld(w, 22, 1)
        && (is64 || (fld(w, 16, 6) < 32 && fld(w, 10, 6) < 32))
    {
        // bfm keeps the other bits of xd, so it reads xd too. The field at
        // bit 0 comes first, so that a destination in memory is loaded into
        // the scratch register it is written through.
        let sources: &[u32] = if fld(w, 29, 2) == 1 { &[0, 5] } else { &[5] };
        if arith(o, w, sources, R31::Zr) {
            return true;
        }
    }
    // csel, csinc, csinv, csneg xd, xn, xm, cond
    if w & 0x3FE0_0800 == 0x1A80_0000 && arith(o, w, &[5, 16], R31::Zr) {
        return true;
    }
    // madd, msub xd, xn, xm, xa and the long and high multiplications
    if w & 0x7F00_0000 == 0x1B00_0000 {
        let op = fld(w, 21, 3);
        let high = (op == 2 || op == 6) && fld(w, 15, 1) == 0 && fld(w, 10, 5) == 31;
        let known = op == 0 || (is64 && (op == 1 || op == 5 || high));
        if known && arith(o, w, &[5, 16, 10], R31::Zr) {
            return true;
        }
        // Three sources that live in memory are one too many for the two
        // scratch registers. The product first, then the sum or the
        // difference with the third. The high multiplications have two
        // sources only.
        if known && !high {
            let ra = fld(w, 10, 5);
            let n = o.read31(rn, R31::Zr, T0);
            let m = o.read31(rm, R31::Zr, T1);
            // The same multiplication, with nothing added: into x16.
            let product = with_fld(with_fld(w, 10, 5, 31), 15, 1, 0);
            o.emit(with_fld(
                with_fld(with_fld(product, 16, 5, m), 5, 5, n),
                0,
                5,
                T0,
            ));
            let a = o.read31(ra, R31::Zr, T1);
            let d = o.dest(rd, R31::Zr);
            // add or sub xd, xa, x16: of 32 bits for the 32-bit form.
            let sum = if fld(w, 15, 1) == 0 {
                0x0B00_0000
            } else {
                0x4B00_0000
            };
            o.emit(sum | (w & 0x8000_0000) | T0 << 16 | a << 5 | d);
            o.finish(rd, R31::Zr);
            return true;
        }
    }
    // add, sub xd|sp, xn|sp, wm|xm, extend #amount and adds, subs
    if w & 0x1FE0_0000 == 0x0B20_0000 && fld(w, 10, 3) <= 4 {
        let sets_flags = fld(w, 29, 1) == 1;
        let d31 = if sets_flags { R31::Zr } else { R31::Sp };
        let n = o.read31(rn, R31::Sp, T0);
        let m = o.read31(rm, R31::Zr, T1);
        let d = o.dest(rd, d31);
        o.emit(with_fld(with_fld(with_fld(w, 16, 5, m), 5, 5, n), 0, 5, d));
        o.finish(rd, d31);
        return true;
    }
    // adc, adcs, sbc, sbcs xd, xn, xm
    if w & 0x1FE0_FC00 == 0x1A00_0000 && arith(o, w, &[5, 16], R31::Zr) {
        return true;
    }
    // ccmp, ccmn xn, xm|#imm, #nzcv, cond. The field at bit 0 holds flags,
    // not a register, and stays as it is.
    if w & 0x3FE0_0410 == 0x3A40_0000 {
        let sources: &[u32] = if fld(w, 11, 1) == 1 { &[5] } else { &[5, 16] };
        if arith(o, w, sources, R31::Zr) {
            return true;
        }
    }
    // extr xd, xn, xm, #lsb
    if w & 0x7F80_0000 == 0x1380_0000
        && fld(w, 31, 1) == fld(w, 22, 1)
        && fld(w, 21, 1) == 0
        && (is64 || fld(w, 10, 6) < 32)
        && arith(o, w, &[5, 16], R31::Zr)
    {
        return true;
    }
    // rbit, rev16, rev32, rev, clz, cls xd, xn
    if w & 0x7FFF_0000 == 0x5AC0_0000 {
        let op = fld(w, 10, 6);
        if (op <= 2 || (op == 3 && is64) || op == 4 || op == 5) && arith(o, w, &[5], R31::Zr) {
            return true;
        }
    }
    // udiv, sdiv, lslv, lsrv, asrv, rorv xd, xn, xm
    if w & 0x7FE0_0000 == 0x1AC0_0000 {
        let op = fld(w, 10, 6);
        if (op == 2 || op == 3 || (8..=11).contains(&op)) && arith(o, w, &[5, 16], R31::Zr) {
            return true;
        }
    }
    // Loads and stores of one general-purpose register, of any size:
    // xt, [xn, #off] with an unsigned offset
    if w & 0x3F00_0000 == 0x3900_0000 {
        if let Some(k) = kind(fld(w, 30, 2), fld(w, 22, 2)) {
            let size = fld(w, 30, 2);
            let off = fld(w, 10, 12) << size;
            if rn == 31 {
                o.access(k, size, rd, RS, off);
            } else {
                let b = o.read(rn, T1);
                o.guard(b);
                o.access(k, size, rd, RA, off);
            }
            return true;
        }
    }
    // xt, [xn, #simm9] with or without writing the address back:
    // ldur/stur, [xn, #imm]!, [xn], #imm
    if w & 0x3F20_0000 == 0x3800_0000 && fld(w, 10, 2) != 2 {
        if let Some(k) = kind(fld(w, 30, 2), fld(w, 22, 2)) {
            let size = fld(w, 30, 2);
            let imm = sign_extend(fld(w, 12, 9), 9);
            let (pre, post) = (fld(w, 10, 2) == 3, fld(w, 10, 2) == 1);
            let b = o.base(rn, T1);
            if post {
                o.guard(b);
                o.access(k, size, rd, RA, 0);
                // The access may have used x16; x17 still holds the base if
                // the base was put there.
                o.add_imm(T1, b, imm);
                o.set_base(rn, T1);
            } else {
                o.add_imm(T1, b, imm);
                o.guard(T1);
                o.access(k, size, rd, RA, 0);
                // The base changes only when the access went through, so
                // that a fault leaves the guest's registers as they were.
                if pre {
                    o.set_base(rn, T1);
                }
            }
            return true;
        }
    }
    // xt, [xn, xm|wm {, extend {#s}}]
    if w & 0x3F20_0C00 == 0x3820_0800 && fld(w, 14, 1) == 1 {
        if let Some(k) = kind(fld(w, 30, 2), fld(w, 22, 2)) {
            let size = fld(w, 30, 2);
            let shift = if fld(w, 12, 1) == 1 { size } else { 0 };
            let b = o.base(rn, T1);
            let m = o.read31(rm, R31::Zr, T0);
            // add x17, xb, xm|wm, extend #shift, with the extension of the
            // load or store
            o.emit(0x8B20_0000 | m << 16 | fld(w, 13, 3) << 13 | shift << 10 | b << 5 | T1);
            o.guard(T1);
            o.access(k, size, rd, RA, 0);
            return true;
        }
    }
    // ldp, stp xt, xt2, [xn, #imm] with or without writing the address
    // back, and ldpsw, which loads two words and extends their signs
    let pair_of_words = fld(w, 30, 2) == 1 && fld(w, 22, 1) == 1;
    if w & 0x3E00_0000 == 0x2800_0000 && (fld(w, 30, 1) == 0 || pair_of_words) && fld(w, 23, 2) != 0
    {
        let k = if pair_of_words {
            Kind::LoadSigned { to64: true }
        } else if fld(w, 22, 1) == 1 {
            Kind::Load
        } else {
            Kind::Store
        };
        let size = if pair_of_words { 2 } else { 2 + fld(w, 31, 1) };
        let imm = sign_extend(fld(w, 15, 7), 7) << size;
        let (pre, post) = (fld(w, 23, 2) == 3, fld(w, 23, 2) == 1);
        let rt2 = fld(w, 10, 5);
        let step = 1 << size;
        let b = o.base(rn, T1);
        if post {
            o.guard(b);
        } else {
            o.add_imm(T1, b, imm);
            o.guard(T1);
        }
        if k != Kind::Store {
            o.probe(size, step);
        }
        o.access(k, size, rd, RA, 0);
        o.access(k, size, rt2, RA, step);
        if pre {
            o.set_base(rn, T1);
        }
        if post {
            let b = o.base(rn, T1);
            o.add_imm(T1, b, imm);
            o.set_base(rn, T1);
        }
        return true;
    }
    // Loads of a word that lies near the code: ldr xt|wt, label and
    // ldrsw xt, label
    if w & 0x3F00_0000 == 0x1800_0000 && fld(w, 30, 2) != 3 {
        let from = pc.wrapping_add((sign_extend(fld(w, 5, 19), 19) * 4) as u64);
        let (k, size) = match fld(w, 30, 2) {
            0 => (Kind::Load, 2),
            1 => (Kind::Load, 3),
            _ => (Kind::LoadSigned { to64: true }, 2),
        };
        o.mov_imm(T1, from);
        o.guard(T1);
        o.access(k, size, rd, RA, 0);
        return true;
    }
    // The SIMD and floating-point registers are the machine's while
    // translated code runs; the host moves them to the context block and
    // back whenever the nucleus is entered.
    //
    // Loads and stores of one SIMD register, of 1 to 16 bytes:
    // vt, [xn, #off] with an unsigned offset
    if w & 0x3F00_0000 == 0x3D00_0000 {
        let (is_load, scale) = (fld(w, 22, 1) == 1, vscale(w));
        if scale <= 4 {
            let b = o.base(rn, T1);
            o.add_imm(T1, b, (fld(w, 10, 12) << scale) as i64);
            o.guard(T1);
            if is_load && scale == 4 {
                o.vprobe(scale, 0);
            }
            o.vaccess(is_load, scale, rd, 0);
            return true;
        }
    }
    // vt, [xn, #simm9] with or without writing the address back
    if w & 0x3F20_0000 == 0x3C00_0000 && fld(w, 10, 2) != 2 && vscale(w) <= 4 {
        let (is_load, scale) = (fld(w, 22, 1) == 1, vscale(w));
        let imm = sign_extend(fld(w, 12, 9), 9);
        let (pre, post) = (fld(w, 10, 2) == 3, fld(w, 10, 2) == 1);
        let b = o.base(rn, T1);
        let probe = is_load && scale == 4;
        if post {
            o.guard(b);
            if probe {
                o.vprobe(scale, 0);
            }
            o.vaccess(is_load, scale, rd, 0);
            let b = o.base(rn, T1);
            o.add_imm(T1, b, imm);
            o.set_base(rn, T1);
        } else {
            o.add_imm(T1, b, imm);
            o.guard(T1);
            if probe {
                o.vprobe(scale, 0);
            }
            o.vaccess(is_load, scale, rd, 0);
            if pre {
                o.set_base(rn, T1);
            }
        }
        return true;
    }
    // vt, [xn, xm|wm {, extend {#s}}]
    if w & 0x3F20_0C00 == 0x3C20_0800 && fld(w, 14, 1) == 1 && vscale(w) <= 4 {
        let (is_load, scale) = (fld(w, 22, 1) == 1, vscale(w));
        let shift = if fld(w, 12, 1) == 1 { scale } else { 0 };
        let b = o.base(rn, T1);
        let m = o.read31(rm, R31::Zr, T0);
        o.emit(0x8B20_0000 | m << 16 | fld(w, 13, 3) << 13 | shift << 10 | b << 5 | T1);
        o.guard(T1);
        if is_load && scale == 4 {
            o.vprobe(scale, 0);
        }
        o.vaccess(is_load, scale, rd, 0);
        return true;
    }
    // ldp, stp vt, vt2, [xn, #imm] with or without writing the address back
    if w & 0x3E00_0000 == 0x2C00_0000 && fld(w, 30, 2) != 3 && fld(w, 23, 2) != 0 {
        let is_load = fld(w, 22, 1) == 1;
        let scale = 2 + fld(w, 30, 2);
        let imm = sign_extend(fld(w, 15, 7), 7) << scale;
        let (pre, post) = (fld(w, 23, 2) == 3, fld(w, 23, 2) == 1);
        let rt2 = fld(w, 10, 5);
        let b = o.base(rn, T1);
        if post {
            o.guard(b);
        } else {
            o.add_imm(T1, b, imm);
            o.guard(T1);
        }
        if is_load {
            o.vprobe(scale, 1 << scale);
        }
        o.vaccess(is_load, scale, rd, 0);
        o.vaccess(is_load, scale, rt2, 1 << scale);
        if pre {
            o.set_base(rn, T1);
        }
        if post {
            let b = o.base(rn, T1);
            o.add_imm(T1, b, imm);
            o.set_base(rn, T1);
        }
        return true;
    }
    // ldr vt, label
    if w & 0x3F00_0000 == 0x1C00_0000 && fld(w, 30, 2) != 3 {
        let from = pc.wrapping_add((sign_extend(fld(w, 5, 19), 19) * 4) as u64);
        o.mov_imm(T1, from);
        o.guard(T1);
        if fld(w, 30, 2) == 2 {
            o.vprobe(4, 0);
        }
        o.vaccess(true, 2 + fld(w, 30, 2), rd, 0);
        return true;
    }
    // Floating-point and vector instructions that the checker accepts run
    // as they are. Some read a general-purpose register in the field at
    // bit 5 or write one in the field at bit 0, which the checker says:
    // those that live in the context block go through x16.
    if w & 0x0E00_0000 == 0x0E00_0000 {
        if let Some(checker::Instr::Alu { d, a, .. }) = checker::decode(w) {
            let mut word = w;
            if a != checker::XZR {
                word = with_fld(word, 5, 5, o.read31(rn, R31::Zr, T0));
            }
            if d != checker::XZR {
                let to = o.dest(rd, R31::Zr);
                o.emit(with_fld(word, 0, 5, to));
                o.finish(rd, R31::Zr);
            } else {
                o.emit(word);
            }
            return true;
        }
    }
    // Exclusive loads and stores. The guest's threads run one at a time,
    // so the pair is atomic if no other thread got its turn in between,
    // and no signal handler ran on this one. The load notes in the context
    // block that a pair is open: all ones. The supervisor makes that 0
    // when it gives the context block to a thread. The store goes through
    // only if the pair is still open, and says whether it did, as on the
    // machine; a program tries a pair again whose store did not.
    // ldxr, ldaxr xt, [xn]; ldar, ldlar xt, [xn]
    if w & 0x3F7F_7C00 == 0x085F_7C00 {
        let size = fld(w, 30, 2);
        let b = o.base(rn, T1);
        o.guard(b);
        o.access(Kind::Load, size, rd, RA, 0);
        // ldar, ldlar (bit 23) are loads like any other.
        if fld(w, 23, 1) == 0 {
            o.mov_imm(T0, u64::MAX);
            o.store_ctx(T0, CTX_EXCL);
        }
        return true;
    }
    // stxr, stlxr ws, xt, [xn]; stlr, stllr xt, [xn]
    if w & 0x3F60_7C00 == 0x0800_7C00 {
        let size = fld(w, 30, 2);
        let b = o.base(rn, T1);
        o.guard(b);
        // stlr, stllr (bit 23) are stores like any other.
        if fld(w, 23, 1) == 1 {
            o.access(Kind::Store, size, rd, RA, 0);
            return true;
        }
        // Without a branch: what is stored is the new value if the pair
        // is open, and what the memory holds if it is not. No other
        // thread runs within this code, so storing what is there changes
        // nothing.
        //   x16 := new ^ old;  x16 &= open;  x16 ^= old
        let load = 0x3940_0000 | size << 30 | RA << 5 | T1;
        let t = o.read31(rd, R31::Zr, T0);
        o.emit(load);
        if t == 31 {
            // mov x16, x17
            o.emit(0xAA00_03E0 | T1 << 16 | T0);
        } else {
            // eor x16, xt, x17
            o.emit(0xCA00_0000 | T1 << 16 | t << 5 | T0);
        }
        o.load_ctx(T1, CTX_EXCL);
        // and x16, x16, x17
        o.emit(0x8A00_0000 | T1 << 16 | T0 << 5 | T0);
        o.emit(load);
        // eor x16, x16, x17
        o.emit(0xCA00_0000 | T1 << 16 | T0 << 5 | T0);
        o.emit(0x3900_0000 | size << 30 | RA << 5 | T0);
        // ws := 0 if the store went through, 1 if not; and the pair is
        // closed.
        o.load_ctx(T1, CTX_EXCL);
        o.store_ctx(31, CTX_EXCL);
        let ws = rm;
        if ws != 31 {
            let d = o.dest(ws, R31::Zr);
            o.add_imm(d, T1, 1);
            o.finish(ws, R31::Zr);
        }
        return true;
    }
    // ldxp, ldaxp xt, xt2, [xn]: two registers, and the pair open.
    if w & 0xBFFF_0000 == 0x887F_0000 {
        let size = 2 + fld(w, 30, 1);
        let rt2 = fld(w, 10, 5);
        let b = o.base(rn, T1);
        o.guard(b);
        // The two halves lie on one page: the address is aligned to their
        // size together, or the CPU refuses it.
        o.access(Kind::Load, size, rd, RA, 0);
        o.access(Kind::Load, size, rt2, RA, 1 << size);
        o.mov_imm(T0, u64::MAX);
        o.store_ctx(T0, CTX_EXCL);
        return true;
    }
    // stxp, stlxp ws, xt, xt2, [xn]: both halves stored if the pair is
    // open, as stxr does with one.
    if w & 0xBFE0_0000 == 0x8820_0000 {
        let size = 2 + fld(w, 30, 1);
        let rt2 = fld(w, 10, 5);
        let b = o.base(rn, T1);
        o.guard(b);
        for (half, t) in [(0, rd), (1, rt2)] {
            let at = half << 10;
            let load = 0x3940_0000 | size << 30 | at | RA << 5 | T1;
            let t = o.read31(t, R31::Zr, T0);
            o.emit(load);
            if t == 31 {
                // mov x16, x17
                o.emit(0xAA00_03E0 | T1 << 16 | T0);
            } else {
                // eor x16, xt, x17
                o.emit(0xCA00_0000 | T1 << 16 | t << 5 | T0);
            }
            o.load_ctx(T1, CTX_EXCL);
            // and x16, x16, x17
            o.emit(0x8A00_0000 | T1 << 16 | T0 << 5 | T0);
            o.emit(load);
            // eor x16, x16, x17
            o.emit(0xCA00_0000 | T1 << 16 | T0 << 5 | T0);
            o.emit(0x3900_0000 | size << 30 | at | RA << 5 | T0);
        }
        o.load_ctx(T1, CTX_EXCL);
        o.store_ctx(31, CTX_EXCL);
        let ws = rm;
        if ws != 31 {
            let d = o.dest(ws, R31::Zr);
            o.add_imm(d, T1, 1);
            o.finish(ws, R31::Zr);
        }
        return true;
    }
    // The atomic instructions of ARMv8.1 (cas, ldadd, ldclr, ldeor, ldset,
    // swp, in all sizes and orders). The guest's threads run one at a time
    // and change turns only in the nucleus, so a load and a store with the
    // operation in between are atomic. No flags are touched.
    //
    // cas ws, wt, [xn]: if [xn] = ws (of the size), [xn] := wt; ws := what
    // was there.
    if w & 0x3FA0_7C00 == 0x08A0_7C00 {
        let size = fld(w, 30, 2);
        let b = o.base(rn, T1);
        o.guard(b);
        o.emit(0x3940_0000 | size << 30 | RA << 5 | T0);
        // x17 := (x16 ^ ws) in the size: 0 if they are the same
        let s = o.read31(rm, R31::Zr, T1);
        o.emit(0xCA00_0000 | s << 16 | T0 << 5 | T1);
        if size < 3 {
            // and x17, x17, #(the size's mask)
            o.emit(0x9240_0000 | ((8 << size) - 1) << 10 | T1 << 5 | T1);
        }
        let at_branch = o.words.len();
        o.emit(0);
        let t = o.read31(rd, R31::Zr, T1);
        o.emit(0x3900_0000 | size << 30 | RA << 5 | t);
        // cbnz x17, past the store
        let skip = (o.words.len() - at_branch) as u32;
        o.words[at_branch] = 0xB500_0000 | skip << 5 | T1;
        if rm != 31 {
            let d = o.dest(rm, R31::Zr);
            if d != T0 {
                // mov xs, x16
                o.emit(0xAA00_03E0 | T0 << 16 | d);
            }
            o.finish(rm, R31::Zr);
        }
        return true;
    }
    // ldadd, ldclr, ldeor, ldset, swp ws, wt, [xn]: wt := [xn];
    // [xn] := [xn] op ws.
    if w & 0x3F20_0C00 == 0x3820_0000 {
        let (size, o3, opc) = (fld(w, 30, 2), fld(w, 15, 1), fld(w, 12, 3));
        // The operation on x16 (what was there) and xs, into x17.
        let op: Option<u32> = match (o3, opc) {
            (0, 0) => Some(0x8B00_0000),
            (0, 1) => Some(0x8A20_0000),
            (0, 2) => Some(0xCA00_0000),
            (0, 3) => Some(0xAA00_0000),
            (1, 0) => Some(0xAA00_03E0),
            _ => None,
        };
        if let Some(op) = op {
            let b = o.base(rn, T1);
            o.guard(b);
            o.emit(0x3940_0000 | size << 30 | RA << 5 | T0);
            let s = o.read31(rm, R31::Zr, T1);
            if op == 0xAA00_03E0 {
                // swp: mov x17, xs
                o.emit(op | s << 16 | T1);
            } else {
                o.emit(op | s << 16 | T0 << 5 | T1);
            }
            o.emit(0x3900_0000 | size << 30 | RA << 5 | T1);
            if rd != 31 {
                let d = o.dest(rd, R31::Zr);
                if d != T0 {
                    // mov xt, x16
                    o.emit(0xAA00_03E0 | T0 << 16 | d);
                }
                o.finish(rd, R31::Zr);
            }
            return true;
        }
    }
    // The other atomic instructions of ARMv8.1: a pair that is compared
    // and swapped (casp), and the greater and the lesser of two (ldsmax,
    // ldsmin, ldumax, ldumin). The supervisor emulates them on the
    // registers in the context block.
    if w & 0xBFA0_7C00 == 0x0820_7C00 || w & 0x3F20_CC00 == 0x3820_4000 {
        o.mov_imm(T0, pc);
        o.store_ctx(T0, CTX_PC);
        o.b(o.entries.emulate);
        return false;
    }
    // clrex: no exclusive load is open any more.
    if w & 0xFFFF_F0FF == 0xD503_305F {
        o.store_ctx(31, CTX_EXCL);
        return true;
    }
    // Barriers and hints: nothing to do with one thread.
    if w & 0xFFFF_F01F == 0xD503_301F || w & 0xFFFF_F01F == 0xD503_201F {
        return true;
    }
    // mrs xt, tpidr_el0 and msr tpidr_el0, xt: the guest's thread pointer
    // is a slot of the context block.
    if w & 0xFFDF_FFE0 == 0xD51B_D040 {
        if fld(w, 21, 1) == 1 {
            let d = o.dest(rd, R31::Zr);
            o.load_ctx(d, CTX_TP);
            o.finish(rd, R31::Zr);
        } else {
            let t = o.read31(rd, R31::Zr, T0);
            o.store_ctx(t, CTX_TP);
        }
        return true;
    }
    // mrs xt, nzcv and msr nzcv, xt: the flags
    if w & 0xFFDF_FFE0 == 0xD51B_4200 {
        if fld(w, 21, 1) == 1 {
            let d = o.dest(rd, R31::Zr);
            o.emit(0xD53B_4200 | d);
            o.finish(rd, R31::Zr);
        } else {
            let t = o.read31(rd, R31::Zr, T0);
            o.emit(0xD51B_4200 | t);
        }
        return true;
    }
    // mrs xt, fpcr|fpsr and msr fpcr|fpsr, xt: the control and status of
    // floating point. Floating point is emulated with the default
    // rounding and without status flags: they read as 0, and a write does
    // nothing.
    if w & 0xFFDF_FFC0 == 0xD51B_4400 {
        if fld(w, 21, 1) == 1 {
            let d = o.dest(rd, R31::Zr);
            o.mov_imm(d, 0);
            o.finish(rd, R31::Zr);
        }
        return true;
    }
    // mrs xt, <a register that describes the CPU>: Linux answers these for
    // a program, and shows only what a program may rely on. Here: none of
    // the optional features, as the guest is told elsewhere too.
    if w & 0xFFFF_F800 == 0xD538_0000 {
        let d = o.dest(rd, R31::Zr);
        o.mov_imm(d, 0);
        o.finish(rd, R31::Zr);
        return true;
    }
    // mrs xt, cntfrq_el0: the timer counts nanoseconds.
    if w & 0xFFFF_FFE0 == 0xD53B_E000 {
        let d = o.dest(rd, R31::Zr);
        o.mov_imm(d, 1_000_000_000);
        o.finish(rd, R31::Zr);
        return true;
    }
    // mrs xt, cntpct_el0|cntvct_el0: the timer's count is the guest's
    // time, which the supervisor keeps in the context block.
    if matches!(w & 0xFFFF_FFE0, 0xD53B_E020 | 0xD53B_E040) {
        let d = o.dest(rd, R31::Zr);
        o.load_ctx(d, CTX_CLOCK);
        o.finish(rd, R31::Zr);
        return true;
    }
    // mrs xt, ctr_el0: how the caches are laid out. What matters of it
    // here is what a program does after it has written code: it has to
    // say so for every line of the instruction cache (bit 29 is 0), and a
    // line is a page of the host, so that it says so once for each page.
    // It need not do anything for the data cache (bit 28).
    if w & 0xFFFF_FFE0 == 0xD53B_0020 {
        let d = o.dest(rd, R31::Zr);
        o.mov_imm(d, CTR);
        o.finish(rd, R31::Zr);
        return true;
    }
    // ic ivau, xt: the program has written code in the line at the address
    // in xt. The supervisor drops what was translated from there.
    if w & 0xFFFF_FFE0 == 0xD50B_7520 {
        o.mov_imm(T0, pc);
        o.store_ctx(T0, CTX_PC);
        o.b(o.entries.emulate);
        return false;
    }
    // dc cvau|cvac|cvap|civac, xt: data that was written is to reach the
    // memory. There is one memory here: nothing to do.
    if matches!(
        w & 0xFFFF_FFE0,
        0xD50B_7B20 | 0xD50B_7A20 | 0xD50B_7C20 | 0xD50B_7E20
    ) {
        return true;
    }
    // mrs xt, dczid_el0: memory is zeroed by blocks of 64 bytes (`dc zva`).
    if w & 0xFFFF_FFE0 == 0xD53B_00E0 {
        let d = o.dest(rd, R31::Zr);
        o.mov_imm(d, 4);
        o.finish(rd, R31::Zr);
        return true;
    }
    // dc zva, xt: zero the 64 bytes of the block xt is in, with eight stores.
    if w & 0xFFFF_FFE0 == 0xD50B_7420 {
        let t = o.read31(rd, R31::Zr, T1);
        // and x17, xt, #~63
        o.emit(0x927A_E400 | t << 5 | T1);
        o.guard(T1);
        for i in 0..8 {
            // str xzr, [x26, #8i]
            o.emit(0xF900_0000 | i << 10 | RA << 5 | 31);
        }
        return true;
    }
    // adr, adrp xd, label
    if w & 0x1F00_0000 == 0x1000_0000 {
        let imm = sign_extend(fld(w, 5, 19) << 2 | fld(w, 29, 2), 21);
        let v = if w >> 31 == 0 {
            pc.wrapping_add(imm as u64)
        } else {
            (pc & !0xFFF).wrapping_add((imm << 12) as u64)
        };
        let d = o.dest(rd, R31::Zr);
        o.mov_imm(d, v);
        o.finish(rd, R31::Zr);
        return true;
    }
    // b, bl label
    if w & 0x7C00_0000 == 0x1400_0000 {
        let target = pc.wrapping_add((sign_extend(fld(w, 0, 26), 26) * 4) as u64);
        if w >> 31 == 1 {
            o.mov_imm(T0, pc.wrapping_add(4));
            o.store_ctx(T0, slot(30));
        }
        o.exit_to(target, pc);
        return false;
    }
    // tbz, tbnz xt, #bit, label
    if w & 0x7E00_0000 == 0x3600_0000 {
        let target = pc.wrapping_add((sign_extend(fld(w, 5, 14), 14) * 4) as u64);
        let t = o.read31(rd, R31::Zr, T0);
        let at_branch = o.words.len();
        o.emit(0);
        o.exit_to(pc.wrapping_add(4), pc);
        let taken = (o.words.len() - at_branch) as u32;
        o.words[at_branch] = with_fld(with_fld(w, 0, 5, t), 5, 14, taken);
        o.exit_to(target, pc);
        return false;
    }
    // b.cond label; cbz, cbnz xt, label
    let is_bcond = w & 0xFF00_0010 == 0x5400_0000;
    let is_cbz = w & 0x7E00_0000 == 0x3400_0000;
    if is_bcond || is_cbz {
        let target = pc.wrapping_add((sign_extend(fld(w, 5, 19), 19) * 4) as u64);
        let mut branch = w;
        if is_cbz {
            let t = o.read31(rd, R31::Zr, T0);
            branch = with_fld(branch, 0, 5, t);
        }
        let at_branch = o.words.len();
        o.emit(0);
        o.exit_to(pc.wrapping_add(4), pc);
        let taken = (o.words.len() - at_branch) as u32;
        o.words[at_branch] = with_fld(branch, 5, 19, taken);
        o.exit_to(target, pc);
        return false;
    }
    // br, blr xn; ret
    if w & 0xFF9F_FC1F == 0xD61F_0000 && fld(w, 21, 2) <= 2 {
        let n = o.read31(rn, R31::Zr, T0);
        o.store_ctx(n, CTX_PC);
        if fld(w, 21, 2) == 1 {
            o.mov_imm(T0, pc.wrapping_add(4));
            o.store_ctx(T0, slot(30));
        }
        // The jump is counted: with nothing left of the count, it enters
        // the nucleus. cbz x16, the last word of this
        o.count_jump();
        let branch = o.words.len();
        o.emit(0);
        // Where to is known only now. Look in the table of jumps: if the
        // entry for the address is for this address, jump to its block,
        // and enter the nucleus otherwise. No flags are touched.
        o.load_ctx(T0, CTX_PC);
        // eor w17, w16, w16, lsr #14; and w17, w17, #0x3fffc;
        // lsl w17, w17, #2; orr w17, w17, #0xfff00000
        o.emit(0x4A40_0000 | T0 << 16 | 14 << 10 | T0 << 5 | T1);
        o.emit(0x121E_3C00 | T1 << 5 | T1);
        o.emit(0x531E_7400 | T1 << 5 | T1);
        o.emit(0x320C_2C00 | T1 << 5 | T1);
        o.guard(T1);
        // ldr x17, [x26]; eor x17, x17, x16; cbnz x17, to the nucleus
        o.emit(0xF940_0000 | RA << 5 | T1);
        o.emit(0xCA00_0000 | T0 << 16 | T1 << 5 | T1);
        o.emit(0xB500_0000 | 4 << 5 | T1);
        // ldr x17, [x26, #8]; add x24, x27, w17, uxtw #2; br x24
        o.emit(0xF940_0400 | RA << 5 | T1);
        o.emit(0x8B20_4800 | T1 << 16 | RC << 5 | RT);
        o.emit(0xD61F_0000 | RT << 5);
        o.words[branch] = 0xB400_0000 | ((o.words.len() - branch) as u32) << 5 | T0;
        o.b(o.entries.jump);
        return false;
    }
    // crc32b to crc32x, crc32cb to crc32cx: checksums in general registers,
    // as they are.
    if w & 0x7FE0_E000 == 0x1AC0_4000
        && (fld(w, 31, 1) == 1) == (fld(w, 10, 2) == 3)
        && arith(o, w, &[5, 16], R31::Zr)
    {
        return true;
    }
    // svc
    if w & 0xFFE0_001F == 0xD400_0001 {
        o.mov_imm(T0, pc.wrapping_add(4));
        o.store_ctx(T0, CTX_PC);
        o.b(o.entries.syscall);
        return false;
    }
    // Scalar forms of vector instructions, which the checker does not
    // accept: the same through general-purpose registers.
    //
    // scvtf, ucvtf sd|dd, sn|dn: an integer in a SIMD register to floating
    // point. fmov w16|x16, sn|dn; scvtf|ucvtf sd|dd, w16|x16
    if w & 0xDFBF_FC00 == 0x5E21_D800 {
        let (double, unsigned) = (fld(w, 22, 1), fld(w, 29, 1));
        o.emit(
            if double == 1 {
                FMOV_FROM_D
            } else {
                0x1E26_0000
            } | rn << 5
                | T0,
        );
        o.emit(0x1E22_0000 | double << 31 | double << 22 | unsigned << 16 | T0 << 5 | rd);
        return true;
    }
    // fcvtzs, fcvtzu sd|dd, sn|dn: floating point to an integer in a SIMD
    // register. fcvtzs|fcvtzu w16|x16, sn|dn; fmov sd|dd, w16|x16
    if w & 0xDFBF_FC00 == 0x5EA1_B800 {
        let (double, unsigned) = (fld(w, 22, 1), fld(w, 29, 1));
        o.emit(0x1E38_0000 | double << 31 | double << 22 | unsigned << 16 | rn << 5 | T0);
        o.emit(if double == 1 { FMOV_TO_D } else { 0x1E27_0000 } | T0 << 5 | rd);
        return true;
    }
    // add, sub dd, dn, dm. fmov x16, dn; fmov x17, dm; add|sub x16, x16,
    // x17; fmov dd, x16
    if w & 0xDFE0_FC00 == 0x5EE0_8400 {
        o.emit(FMOV_FROM_D | rn << 5 | T0);
        o.emit(FMOV_FROM_D | rm << 5 | T1);
        o.emit(0x8B00_0000 | fld(w, 29, 1) << 30 | T1 << 16 | T0 << 5 | T0);
        o.emit(FMOV_TO_D | T0 << 5 | rd);
        return true;
    }
    // shl, ushr, sshr dd, dn, #shift. fmov x16, dn; lsl|lsr|asr x16, x16,
    // #shift; fmov dd, x16
    let shl = w & 0xFFC0_FC00 == 0x5F40_5400;
    let ushr = w & 0xFFC0_FC00 == 0x7F40_0400;
    let sshr = w & 0xFFC0_FC00 == 0x5F40_0400;
    if shl || ushr || sshr {
        let f = fld(w, 16, 6);
        o.emit(FMOV_FROM_D | rn << 5 | T0);
        if shl {
            // lsl x16, x16, #f: ubfm x16, x16, #(-f mod 64), #(63 - f)
            o.emit(0xD340_0000 | ((64 - f) % 64) << 16 | (63 - f) << 10 | T0 << 5 | T0);
        } else {
            // A shift right by 64 - f, from 1 to 64; by 64 is by 63 for
            // the signed one and gives 0 for the other.
            let by = 64 - f;
            if ushr && by == 64 {
                o.emit(0xD280_0000 | T0);
            } else {
                // lsr: ubfm x16, x16, #by, #63; asr: sbfm x16, x16, #by, #63
                let op = if ushr { 0xD340_0000 } else { 0x9340_0000 };
                o.emit(op | by.min(63) << 16 | 63 << 10 | T0 << 5 | T0);
            }
        }
        o.emit(FMOV_TO_D | T0 << 5 | rd);
        return true;
    }
    // mul, mla, mls, smull, umull, smlal, umlal, smlsl, umlsl with one lane
    // of the second source, of 16 or 32 bits: with a register that is none
    // of the three, kept in the context block meanwhile, the lane in all
    // its lanes (dup), and the instruction on whole registers.
    if w & 0x9F00_0400 == 0x0F00_0000 && matches!(fld(w, 22, 2), 1 | 2) {
        let (q, u, size, opcode) = (fld(w, 30, 1), fld(w, 29, 1), fld(w, 22, 2), fld(w, 12, 4));
        // The instruction on whole registers, without its registers.
        let whole: Option<u32> = match (u, opcode) {
            (0, 0b1000) => Some(0x0E20_9C00),
            (1, 0b0000) => Some(0x0E20_9400),
            (1, 0b0100) => Some(0x2E20_9400),
            (_, 0b1010) => Some(0x0E20_C000 | u << 29),
            (_, 0b0010) => Some(0x0E20_8000 | u << 29),
            (_, 0b0110) => Some(0x0E20_A000 | u << 29),
            _ => None,
        };
        if let Some(whole) = whole {
            let (l, m, h) = (fld(w, 21, 1), fld(w, 20, 1), fld(w, 11, 1));
            let (index, vm) = if size == 1 {
                (h << 2 | l << 1 | m, fld(w, 16, 4))
            } else {
                (h << 1 | l, m << 4 | fld(w, 16, 4))
            };
            let t = (0..32)
                .rev()
                .find(|&t| t != rd && t != rn && t != vm)
                .unwrap_or(0);
            o.emit(FMOV_FROM_D | t << 5 | T0);
            o.store_ctx(T0, CTX_SPILL);
            o.emit(FMOV_FROM_HIGH | t << 5 | T0);
            o.store_ctx(T0, CTX_SPILL + 8);
            // dup vt.T, vm.T[index], all of the register
            let imm5 = index << (size + 1) | 1 << size;
            o.emit(0x4E00_0400 | imm5 << 16 | vm << 5 | t);
            o.emit(whole | q << 30 | size << 22 | t << 16 | rn << 5 | rd);
            o.load_ctx(T0, CTX_SPILL);
            o.emit(FMOV_TO_D | T0 << 5 | t);
            o.load_ctx(T0, CTX_SPILL + 8);
            o.emit(FMOV_TO_HIGH | T0 << 5 | t);
            return true;
        }
    }
    // ld1, st1 {vt, ...}, [xn] and [xn], #imm|xm: one to four registers,
    // whose bytes lie one after the other in memory, whatever the size of
    // their elements.
    if w & 0xBFBF_0000 == 0x0C00_0000 || w & 0xBFA0_0000 == 0x0C80_0000 {
        let regs = match fld(w, 12, 4) {
            7 => 1,
            10 => 2,
            6 => 3,
            2 => 4,
            _ => 0,
        };
        if regs > 0 {
            let is_load = fld(w, 22, 1) == 1;
            let (scale, each) = if fld(w, 30, 1) == 1 { (4, 16) } else { (3, 8) };
            let b = o.base(rn, T1);
            o.guard(b);
            if is_load {
                o.probe(3, regs * each - 8);
            }
            for i in 0..regs {
                o.vaccess(is_load, scale, (rd + i) % 32, i * each);
            }
            if fld(w, 23, 1) == 1 {
                o.post_index(rn, rm, regs * each);
            }
            return true;
        }
    }
    // ld2r, ld3r, ld4r {vt.T, ...}, [xn] and [xn], #imm|xm: as many elements
    // one after the other, each into every lane of one register. Through
    // x16 and dup, or fmov for 1d. The last element is tried first, so that
    // a fault comes before a register has changed.
    if w & 0xBFDF_C000 == 0x0D40_C000 || w & 0xBFC0_C000 == 0x0DC0_C000 {
        let (q, r, opc, s, size) = (
            fld(w, 30, 1),
            fld(w, 21, 1),
            fld(w, 13, 3),
            fld(w, 12, 1),
            fld(w, 10, 2),
        );
        let regs = (opc & 1) << 1 | r;
        // opcode 110 with R = 0 is ld1r, below.
        if (opc == 6 || opc == 7) && s == 0 && regs > 0 {
            let regs = regs + 1;
            let each = 1 << size;
            let b = o.base(rn, T1);
            o.guard(b);
            let word = 0x3940_0000 | size << 30 | RA << 5 | T0;
            o.emit(word | ((regs - 1) * each >> size) << 10);
            for i in 0..regs {
                let t = (rd + i) % 32;
                o.emit(word | (i * each >> size) << 10);
                if size == 3 && q == 0 {
                    o.emit(FMOV_TO_D | T0 << 5 | t);
                } else {
                    o.emit(0x0E00_0C00 | q << 30 | (1 << size) << 16 | T0 << 5 | t);
                }
            }
            if fld(w, 23, 1) == 1 {
                o.post_index(rn, rm, regs * each);
            }
            return true;
        }
    }
    // ld1, st1 {vt.T}[i], [xn] and [xn], #imm|xm: one element of a register;
    // ld1r {vt.T}, [xn]: one element into every one of a register. Through
    // x16 and ins, umov, dup.
    if (w & 0xBF9F_0000 == 0x0D00_0000 || w & 0xBF80_0000 == 0x0D80_0000) && fld(w, 21, 1) == 0 {
        let (q, is_load, opc, s, size) = (
            fld(w, 30, 1),
            fld(w, 22, 1) == 1,
            fld(w, 13, 3),
            fld(w, 12, 1),
            fld(w, 10, 2),
        );
        // The size of the element as a power of 2, and its index; none for
        // ld1r.
        let what = match (opc, size) {
            (0, _) => Some((0, Some(q << 3 | s << 2 | size))),
            (2, 0 | 2) => Some((1, Some(q << 2 | s << 1 | size >> 1))),
            (4, 0) => Some((2, Some(q << 1 | s))),
            (4, 1) if s == 0 => Some((3, Some(q))),
            (6, _) if is_load && s == 0 => Some((size, None)),
            _ => None,
        };
        if let Some((sz, index)) = what {
            let b = o.base(rn, T1);
            o.guard(b);
            let word = 0x3900_0000 | sz << 30 | RA << 5 | T0;
            match index {
                Some(i) => {
                    let imm5 = (i << (sz + 1) | 1 << sz) << 16;
                    if is_load {
                        // ldr x16, [x26]; ins vt.T[i], x16
                        o.emit(word | 1 << 22);
                        o.emit(0x4E00_1C00 | imm5 | T0 << 5 | rd);
                    } else {
                        // umov x16, vt.T[i]; str x16, [x26]
                        let wide = if sz == 3 { 1 << 30 } else { 0 };
                        o.emit(0x0E00_3C00 | wide | imm5 | rd << 5 | T0);
                        o.emit(word);
                    }
                }
                None => {
                    // ldr x16, [x26]; dup vt.T, x16, or fmov dt, x16 for 1d
                    o.emit(word | 1 << 22);
                    if sz == 3 && q == 0 {
                        o.emit(FMOV_TO_D | T0 << 5 | rd);
                    } else {
                        o.emit(0x0E00_0C00 | q << 30 | (1 << sz) << 16 | T0 << 5 | rd);
                    }
                }
            }
            if fld(w, 23, 1) == 1 {
                o.post_index(rn, rm, 1 << sz);
            }
            return true;
        }
    }
    // Floating-point and SIMD arithmetic that the checker does not accept,
    // and the SIMD loads and stores that are not translated above: the
    // supervisor emulates them on the registers in the context block.
    if (w >> 25) & 7 == 7 || w & 0xBE00_0000 == 0x0C00_0000 {
        o.mov_imm(T0, pc);
        o.store_ctx(T0, CTX_PC);
        o.b(o.entries.emulate);
        return false;
    }
    unsupported(o, pc);
    false
}
