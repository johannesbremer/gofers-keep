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
//! 64-bit forms of: `movz`, `movn`, `movk`; `add`, `sub` and their
//! flag-setting forms with an immediate or a shifted register; the logical
//! operations with a shifted register; loads and stores with an unsigned
//! offset, zero-extending, any size; `adr`, `adrp`; `b`, `bl`, `b.cond`,
//! `cbz`, `cbnz`, `br`, `blr`, `ret`; `svc`; `nop`. Anything else ends the
//! block with a jump to the nucleus's entry point for unsupported
//! instructions.

#![forbid(unsafe_code)]

/// Guest address of the context block. It holds the guest registers that
/// have no host register, and the guest address to continue at.
pub const CTX: u64 = 0x4000;
/// Guest address of the slot for the guest address to continue at.
pub const CTX_PC: u64 = CTX + 8 * 32;
/// Guest address of the slot that says why the nucleus was entered: 0 for
/// a system call, 1 to continue at `CTX_PC`, 2 for an instruction that is
/// not translated.
pub const CTX_KIND: u64 = CTX + 8 * 33;
/// Guest address of the slot for the block to continue in, as the index of
/// its first word in the code cache. Written by the supervisor, read by
/// the restore stub.
pub const CTX_NEXT: u64 = CTX + 8 * 34;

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
}

/// The guest registers that are in host registers and that a call into the
/// nucleus does not keep: `x0` to `x15`. (`x19` to `x23` and `x29` are kept
/// by the calling convention of the host.)
const VOLATILE: u32 = 16;

/// The longest run of guest instructions in one block.
const MAX_BLOCK: usize = 32;

// Host registers with a fixed role.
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

/// What a register field of value 31 means in an instruction.
#[derive(Clone, Copy, PartialEq)]
enum R31 {
    Sp,
    Zr,
}

struct Out {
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

    /// Leave the block: continue at guest address `g`.
    fn exit_to(&mut self, g: u64) {
        self.mov_imm(T0, g);
        self.store_ctx(T0, CTX_PC);
        self.b(self.entries.resolve);
    }
}

/// The stub through which blocks leave for the nucleus, to be placed at
/// code-cache address `at`. It saves the guest registers that the nucleus
/// does not keep, notes `kind` in [`CTX_KIND`], and jumps to the nucleus's
/// entry slot at code-cache address `slot`.
pub fn save_stub(at: u64, kind: u64, slot: u64) -> Vec<u32> {
    let none = Entries {
        syscall: 0,
        resolve: 0,
        unsupported: 0,
    };
    let mut o = Out {
        words: Vec::new(),
        at,
        entries: none,
    };
    for r in 0..VOLATILE {
        o.store_ctx(r, self::slot(r));
    }
    o.mov_imm(T0, kind);
    o.store_ctx(T0, CTX_KIND);
    o.b(slot);
    o.words
}

/// The stub the nucleus comes back to. It loads the guest registers that
/// the nucleus does not keep and jumps to the block whose index the
/// supervisor put into [`CTX_NEXT`]. It can be placed anywhere.
pub fn restore_stub() -> Vec<u32> {
    let none = Entries {
        syscall: 0,
        resolve: 0,
        unsupported: 0,
    };
    let mut o = Out {
        words: Vec::new(),
        at: 0,
        entries: none,
    };
    for r in 0..VOLATILE {
        o.load_ctx(r, self::slot(r));
    }
    o.load_ctx(T0, CTX_NEXT);
    // add x24, x27, w16, uxtw #2
    o.emit(0x8B20_4800 | T0 << 16 | RC << 5 | RT);
    // br x24
    o.emit(0xD61F_0000 | RT << 5);
    o.words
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
    let mut o = Out {
        words: Vec::new(),
        at,
        entries: *entries,
    };
    let mut pc = pc;
    for _ in 0..MAX_BLOCK {
        let Some(w) = read(pc) else {
            unsupported(&mut o, pc);
            return o.words;
        };
        if !instruction(&mut o, pc, w) {
            return o.words;
        }
        pc = pc.wrapping_add(4);
    }
    o.exit_to(pc);
    o.words
}

fn unsupported(o: &mut Out, pc: u64) {
    o.mov_imm(T0, pc);
    o.store_ctx(T0, CTX_PC);
    o.b(o.entries.unsupported);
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
    // movn, movz, movk xd, #imm16, lsl #shift
    if w & 0x9F80_0000 == 0x9280_0000 && fld(w, 29, 2) != 1 {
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
    if w & 0x9F80_0000 == 0x9100_0000 {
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
    if (w & 0x9F20_0000 == 0x8B00_0000 && fld(w, 22, 2) != 3) || w & 0x9F00_0000 == 0x8A00_0000 {
        let n = o.read31(rn, R31::Zr, T0);
        let m = o.read31(rm, R31::Zr, T1);
        let d = o.dest(rd, R31::Zr);
        o.emit(with_fld(with_fld(with_fld(w, 16, 5, m), 5, 5, n), 0, 5, d));
        o.finish(rd, R31::Zr);
        return true;
    }
    // ldr, str (any size, zero-extending) xt, [xn, #off]
    if w & 0x3F00_0000 == 0x3900_0000 && fld(w, 22, 2) <= 1 {
        let is_load = fld(w, 22, 2) == 1;
        let rt = rd;
        let t = if is_load {
            o.dest(rt, R31::Zr)
        } else {
            o.read31(rt, R31::Zr, T0)
        };
        let base = if rn == 31 {
            RS
        } else {
            let b = o.read(rn, T1);
            // add x26, x28, wb, uxtw
            o.emit(0x8B20_4000 | b << 16 | RB << 5 | RA);
            RA
        };
        o.emit(with_fld(with_fld(w, 5, 5, base), 0, 5, t));
        if is_load {
            o.finish(rt, R31::Zr);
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
        o.exit_to(target);
        return false;
    }
    // b.cond label; cbz, cbnz xt, label
    let is_bcond = w & 0xFF00_0010 == 0x5400_0000;
    let is_cbz = w & 0xFE00_0000 == 0xB400_0000;
    if is_bcond || is_cbz {
        let target = pc.wrapping_add((sign_extend(fld(w, 5, 19), 19) * 4) as u64);
        let mut branch = w;
        if is_cbz {
            let t = o.read31(rd, R31::Zr, T0);
            branch = with_fld(branch, 0, 5, t);
        }
        let at_branch = o.words.len();
        o.emit(0);
        o.exit_to(pc.wrapping_add(4));
        let taken = (o.words.len() - at_branch) as u32;
        o.words[at_branch] = with_fld(branch, 5, 19, taken);
        o.exit_to(target);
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
        o.b(o.entries.resolve);
        return false;
    }
    // svc
    if w & 0xFFE0_001F == 0xD400_0001 {
        o.mov_imm(T0, pc.wrapping_add(4));
        o.store_ctx(T0, CTX_PC);
        o.b(o.entries.syscall);
        return false;
    }
    unsupported(o, pc);
    false
}
