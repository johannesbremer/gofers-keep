//! The checker: decides which arm64 instruction words may enter the code
//! cache.
//!
//! Sandboxed code can execute the code cache and nothing else, so what this
//! crate accepts is all a tenant can ever run. The rules are those of
//! `sfi/Sfi/Rules.lean` and the decoder is that of `sfi/Sfi/Word.lean`; the
//! Lean proof that accepted code stays in its sandbox is about those
//! definitions. `tests/model.rs` compares this crate with them on random
//! words, and `refinement/` proves that [`accepts_word`] decides exactly as
//! the Lean `acceptsWord`.
//!
//! The module [`gate`] holds what the nucleus does for sandboxed code with
//! these decisions: the only way to write to the code cache, and the only
//! way to choose the registers sandboxed code runs with.
//!
//! The structure follows the Lean files on purpose: [`decode`] turns a word
//! into an [`Instr`] or refuses it, [`accepts`] judges the instruction at its
//! address. Each instruction is judged on its own.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod account;
pub mod gate;
pub mod policy;

/// Size of a tenant region: what a 32-bit offset can reach.
pub const DATA_SIZE: u64 = 4294967296;
/// Size of the code cache: what a 32-bit instruction index can reach.
pub const CODE_SIZE: u64 = 17179869184;

/// Code target: always the address of an instruction in the code cache.
pub const RT: u32 = 24;
/// The guest's stack pointer: always an address in the tenant's region.
pub const RS: u32 = 25;
/// Data address: always an address in the tenant's region.
pub const RA: u32 = 26;
/// Base of the code cache.
pub const RC: u32 = 27;
/// Base of the tenant's region.
pub const RB: u32 = 28;
/// Link register: always the address of an instruction in the code cache.
pub const LR: u32 = 30;
/// The platform's register on macOS and Windows.
pub const X18: u32 = 18;
/// The hardware stack pointer. It stays on a stack of the nucleus.
pub const SP: u32 = 31;
/// The zero register, for encodings where register field 31 means it.
pub const XZR: u32 = 32;

/// Where a tenant's region and the code cache lie.
#[derive(Clone, Copy)]
pub struct Layout {
    /// Start of the tenant's region.
    pub base: u64,
    /// Size of the unmapped guard zone that follows the region.
    pub guard: u64,
    /// Start of the code cache.
    pub code_base: u64,
}

/// User-space addresses lie below this on the hosts the nucleus runs on.
/// At higher addresses a CPU may ignore the top byte of an address, which
/// the proofs' model of memory does not know.
pub const ADDR_LIMIT: u64 = 140737488355328;

/// Gives the layout with these three numbers, if it is one the proofs
/// apply to:
/// * the guard zone holds a whole access (8 bytes);
/// * region, guard zone and code cache lie below [`ADDR_LIMIT`], so no
///   address computation wraps around;
/// * the code cache starts at a multiple of 4, and not at address 0;
/// * the code cache does not overlap the region or its guard zone.
///
/// The nucleus must get its layout from here. That the memory at these
/// addresses is mapped as the layout says is the host layer's duty.
pub fn layout(base: u64, guard: u64, code_base: u64) -> Option<Layout> {
    if guard < 8 || guard > ADDR_LIMIT - DATA_SIZE {
        None
    } else if base > ADDR_LIMIT - DATA_SIZE - guard {
        None
    } else if code_base == 0 || code_base % 4 != 0 || code_base > ADDR_LIMIT - CODE_SIZE {
        None
    } else if base + DATA_SIZE + guard > code_base && code_base + CODE_SIZE > base {
        None
    } else {
        Some(Layout {
            base,
            guard,
            code_base,
        })
    }
}

/// The two addressing modes for loads and stores.
#[derive(Clone, Copy)]
pub enum Mode {
    /// `[xb, #off]`
    Imm { b: u32, off: u64 },
    /// `[xb, wn, uxtw]`
    Uxtw { b: u32, n: u32 },
}

/// The instructions the whitelist can stand for.
#[derive(Clone, Copy)]
pub enum Instr {
    Ldr {
        t: u32,
        m: Mode,
    },
    Str {
        t: u32,
        m: Mode,
    },
    /// `add xd, xb, wn, uxtw #sh`
    AddUxtw {
        d: u32,
        b: u32,
        n: u32,
        sh: u32,
    },
    Mov {
        d: u32,
        n: u32,
    },
    /// Any other arithmetic or logic instruction; `op` is the word itself.
    Alu {
        op: u32,
        d: u32,
        a: u32,
        b: u32,
    },
    /// Offsets are in bytes.
    B {
        off: i64,
    },
    Bcond {
        c: u32,
        off: i64,
    },
    Bl {
        off: i64,
    },
    Br {
        r: u32,
    },
    Blr {
        r: u32,
    },
    Ret,
}

/// Bits `lo` to `lo + len - 1` of a word. Needs `lo < 32` and `len < 32`.
fn fld(w: u32, lo: u32, len: u32) -> u32 {
    (w >> lo) & ((1u32 << len) - 1)
}

/// A register field in which 31 means `sp`.
fn reg_sp(w: u32, lo: u32) -> Option<u32> {
    let r = fld(w, lo, 5);
    if r == 31 { None } else { Some(r) }
}

/// A register field in which 31 means the zero register.
fn reg_zr(w: u32, lo: u32) -> u32 {
    let r = fld(w, lo, 5);
    if r == 31 { XZR } else { r }
}

/// A branch offset in bytes: a signed field of `len` bits counting
/// instructions. Needs `1 <= len < 32`.
fn br_off(w: u32, lo: u32, len: u32) -> i64 {
    let x = fld(w, lo, len);
    // The value of the field's top bit.
    let half = 1u32 << (len - 1);
    if x >= half {
        ((x as i64) - 2 * (half as i64)) * 4
    } else {
        (x as i64) * 4
    }
}

/// `x` scaled by an access size of `2^size` bytes. Needs `x < 4096` and
/// `size < 4`.
fn scaled(x: u32, size: u32) -> u64 {
    (x as u64) * (1u64 << size)
}

/// A load or store: `opc` 0 stores, 1 loads zero-extending, others are
/// refused.
fn load_store(w: u32, m: Mode) -> Option<Instr> {
    let opc = fld(w, 22, 2);
    let t = reg_zr(w, 0);
    if opc == 0 {
        Some(Instr::Str { t, m })
    } else if opc == 1 {
        Some(Instr::Ldr { t, m })
    } else {
        None
    }
}

/// The whitelist. The comment on each case gives the assembly it matches.
/// It is written in three parts, [`decode`], `decode_more` and
/// `decode_rest`, each continuing where the one before found no match.
pub fn decode(w: u32) -> Option<Instr> {
    // add xd, xn, wm, uxtw #sh
    if w & 0xFFE0E000 == 0x8B204000 {
        match (reg_sp(w, 0), reg_sp(w, 5)) {
            (Some(d), Some(b)) => {
                let sh = fld(w, 10, 3);
                if sh <= 4 {
                    Some(Instr::AddUxtw {
                        d,
                        b,
                        n: reg_zr(w, 16),
                        sh,
                    })
                } else {
                    None
                }
            }
            _ => None,
        }
    // ldr/str (any size, zero-extending) xt, [xn, #off]
    } else if w & 0x3F000000 == 0x39000000 {
        match reg_sp(w, 5) {
            Some(b) => {
                let off = scaled(fld(w, 10, 12), fld(w, 30, 2));
                load_store(w, Mode::Imm { b, off })
            }
            None => None,
        }
    // ldr/str (any size, zero-extending) xt, [xn, wm, uxtw]
    } else if w & 0x3F20FC00 == 0x38204800 {
        match reg_sp(w, 5) {
            Some(b) => load_store(
                w,
                Mode::Uxtw {
                    b,
                    n: reg_zr(w, 16),
                },
            ),
            None => None,
        }
    // mov xd, xm
    } else if w & 0xFFE0FFE0 == 0xAA0003E0 {
        Some(Instr::Mov {
            d: reg_zr(w, 0),
            n: reg_zr(w, 16),
        })
    // and/bic/orr/orn/eor/eon/ands/bics xd, xn, xm, shift #amount
    } else if w & 0x9F000000 == 0x8A000000 {
        Some(Instr::Alu {
            op: w,
            d: reg_zr(w, 0),
            a: reg_zr(w, 5),
            b: reg_zr(w, 16),
        })
    // add/adds/sub/subs xd, xn, xm, shift #amount
    } else if w & 0x9F200000 == 0x8B000000 {
        if fld(w, 22, 2) == 3 {
            None
        } else {
            Some(Instr::Alu {
                op: w,
                d: reg_zr(w, 0),
                a: reg_zr(w, 5),
                b: reg_zr(w, 16),
            })
        }
    // add/sub xd, xn, #imm   and   adds/subs xd, xn, #imm
    } else if w & 0x9F800000 == 0x91000000 {
        match reg_sp(w, 5) {
            Some(n) => {
                if fld(w, 29, 1) == 1 {
                    Some(Instr::Alu {
                        op: w,
                        d: reg_zr(w, 0),
                        a: n,
                        b: n,
                    })
                } else {
                    match reg_sp(w, 0) {
                        Some(d) => Some(Instr::Alu {
                            op: w,
                            d,
                            a: n,
                            b: n,
                        }),
                        None => None,
                    }
                }
            }
            None => None,
        }
    // movn/movz/movk xd, #imm16, lsl #shift
    } else if w & 0x9F800000 == 0x92800000 {
        if fld(w, 29, 2) == 1 {
            None
        } else {
            let d = reg_zr(w, 0);
            Some(Instr::Alu {
                op: w,
                d,
                a: d,
                b: d,
            })
        }
    // b
    } else if w & 0xFC000000 == 0x14000000 {
        Some(Instr::B {
            off: br_off(w, 0, 26),
        })
    // bl
    } else if w & 0xFC000000 == 0x94000000 {
        Some(Instr::Bl {
            off: br_off(w, 0, 26),
        })
    // b.cond
    } else if w & 0xFF000010 == 0x54000000 {
        Some(Instr::Bcond {
            c: fld(w, 0, 4),
            off: br_off(w, 5, 19),
        })
    // cbz/cbnz xt
    } else if w & 0xFE000000 == 0xB4000000 {
        Some(Instr::Bcond {
            c: w,
            off: br_off(w, 5, 19),
        })
    // br xn
    } else if w & 0xFFFFFC1F == 0xD61F0000 {
        Some(Instr::Br { r: reg_zr(w, 5) })
    // blr xn
    } else if w & 0xFFFFFC1F == 0xD63F0000 {
        Some(Instr::Blr { r: reg_zr(w, 5) })
    // ret (through x30)
    } else if w == 0xD65F03C0 {
        Some(Instr::Ret)
    } else {
        decode_more(w)
    }
}

/// The whitelist, second part.
fn decode_more(w: u32) -> Option<Instr> {
    // The 32-bit forms of the arithmetic above. They write the low half of
    // the destination and clear the upper half. An encoding with a field
    // that no 32-bit form has (a shift by 32 or more, a move into the upper
    // half) is refused.
    // and/bic/orr/orn/eor/eon/ands/bics wd, wn, wm, shift #amount
    if w & 0x9F000000 == 0x0A000000 {
        if fld(w, 10, 6) < 32 {
            Some(Instr::Alu {
                op: w,
                d: reg_zr(w, 0),
                a: reg_zr(w, 5),
                b: reg_zr(w, 16),
            })
        } else {
            None
        }
    // add/adds/sub/subs wd, wn, wm, shift #amount
    } else if w & 0x9F200000 == 0x0B000000 {
        if fld(w, 22, 2) == 3 {
            None
        } else if fld(w, 10, 6) < 32 {
            Some(Instr::Alu {
                op: w,
                d: reg_zr(w, 0),
                a: reg_zr(w, 5),
                b: reg_zr(w, 16),
            })
        } else {
            None
        }
    // add/sub wd, wn, #imm   and   adds/subs wd, wn, #imm
    } else if w & 0x9F800000 == 0x11000000 {
        match reg_sp(w, 5) {
            Some(n) => {
                if fld(w, 29, 1) == 1 {
                    Some(Instr::Alu {
                        op: w,
                        d: reg_zr(w, 0),
                        a: n,
                        b: n,
                    })
                } else {
                    match reg_sp(w, 0) {
                        Some(d) => Some(Instr::Alu {
                            op: w,
                            d,
                            a: n,
                            b: n,
                        }),
                        None => None,
                    }
                }
            }
            None => None,
        }
    // movn/movz/movk wd, #imm16, lsl #shift
    } else if w & 0x9F800000 == 0x12800000 {
        if fld(w, 29, 2) == 1 {
            None
        } else if fld(w, 21, 2) < 2 {
            let d = reg_zr(w, 0);
            Some(Instr::Alu {
                op: w,
                d,
                a: d,
                b: d,
            })
        } else {
            None
        }
    // cbz/cbnz wt
    } else if w & 0xFE000000 == 0x34000000 {
        Some(Instr::Bcond {
            c: w,
            off: br_off(w, 5, 19),
        })
    // More arithmetic, in 64-bit and 32-bit forms. All of it writes one
    // register, or the flags.
    // and/orr/eor xd, xn, #mask   and   ands xd, xn, #mask
    } else if w & 0x1F800000 == 0x12000000 {
        if fld(w, 31, 1) == 0 && fld(w, 22, 1) == 1 {
            None
        } else if fld(w, 29, 2) == 3 {
            Some(Instr::Alu {
                op: w,
                d: reg_zr(w, 0),
                a: reg_zr(w, 5),
                b: reg_zr(w, 5),
            })
        } else {
            match reg_sp(w, 0) {
                Some(d) => Some(Instr::Alu {
                    op: w,
                    d,
                    a: reg_zr(w, 5),
                    b: reg_zr(w, 5),
                }),
                None => None,
            }
        }
    // sbfm/bfm/ubfm xd, xn, #immr, #imms: shifts by a constant, sign and
    // zero extension, moves of bit fields
    } else if w & 0x1F800000 == 0x13000000 {
        if fld(w, 29, 2) == 3 || fld(w, 31, 1) != fld(w, 22, 1) {
            None
        } else if fld(w, 31, 1) == 0 && (fld(w, 16, 6) >= 32 || fld(w, 10, 6) >= 32) {
            None
        } else {
            Some(Instr::Alu {
                op: w,
                d: reg_zr(w, 0),
                a: reg_zr(w, 5),
                b: reg_zr(w, 5),
            })
        }
    // csel/csinc/csinv/csneg xd, xn, xm, cond
    } else if w & 0x3FE00800 == 0x1A800000 {
        Some(Instr::Alu {
            op: w,
            d: reg_zr(w, 0),
            a: reg_zr(w, 5),
            b: reg_zr(w, 16),
        })
    // madd/msub xd, xn, xm, xa   and the long and high multiplications
    } else if w & 0x7F000000 == 0x1B000000 {
        if fld(w, 21, 3) == 0
            || (fld(w, 31, 1) == 1
                && (fld(w, 21, 3) == 1
                    || fld(w, 21, 3) == 5
                    || ((fld(w, 21, 3) == 2 || fld(w, 21, 3) == 6)
                        && fld(w, 15, 1) == 0
                        && fld(w, 10, 5) == 31)))
        {
            Some(Instr::Alu {
                op: w,
                d: reg_zr(w, 0),
                a: reg_zr(w, 5),
                b: reg_zr(w, 16),
            })
        } else {
            None
        }
    } else {
        decode_rest(w)
    }
}

/// The whitelist, third part.
fn decode_rest(w: u32) -> Option<Instr> {
    // tbz/tbnz xt, #bit, label
    if w & 0x7E000000 == 0x36000000 {
        Some(Instr::Bcond {
            c: w,
            off: br_off(w, 5, 14),
        })
    // add/sub xd, xn, wm|xm, extend #amount   and   adds/subs, where the
    // destination is none of the registers the guards are for
    } else if w & 0x1FE00000 == 0x0B200000 {
        if fld(w, 10, 3) > 4 {
            None
        } else {
            match reg_sp(w, 5) {
                Some(n) => {
                    if fld(w, 29, 1) == 1 {
                        Some(Instr::Alu {
                            op: w,
                            d: reg_zr(w, 0),
                            a: n,
                            b: reg_zr(w, 16),
                        })
                    } else {
                        match reg_sp(w, 0) {
                            Some(d) => Some(Instr::Alu {
                                op: w,
                                d,
                                a: n,
                                b: reg_zr(w, 16),
                            }),
                            None => None,
                        }
                    }
                }
                None => None,
            }
        }
    // adc/adcs/sbc/sbcs xd, xn, xm
    } else if w & 0x1FE0FC00 == 0x1A000000 {
        Some(Instr::Alu {
            op: w,
            d: reg_zr(w, 0),
            a: reg_zr(w, 5),
            b: reg_zr(w, 16),
        })
    // ccmp/ccmn xn, xm|#imm, #nzcv, cond: writes the flags only
    } else if w & 0x3FE00410 == 0x3A400000 {
        Some(Instr::Alu {
            op: w,
            d: XZR,
            a: reg_zr(w, 5),
            b: reg_zr(w, 5),
        })
    // extr xd, xn, xm, #lsb, which includes rotation by a constant
    } else if w & 0x7F800000 == 0x13800000 {
        if fld(w, 31, 1) != fld(w, 22, 1) || fld(w, 21, 1) == 1 {
            None
        } else if fld(w, 31, 1) == 0 && fld(w, 10, 6) >= 32 {
            None
        } else {
            Some(Instr::Alu {
                op: w,
                d: reg_zr(w, 0),
                a: reg_zr(w, 5),
                b: reg_zr(w, 16),
            })
        }
    // rbit/rev16/rev32/rev/clz/cls xd, xn
    } else if w & 0x7FFF0000 == 0x5AC00000 {
        if fld(w, 10, 6) <= 2
            || (fld(w, 10, 6) == 3 && fld(w, 31, 1) == 1)
            || fld(w, 10, 6) == 4
            || fld(w, 10, 6) == 5
        {
            Some(Instr::Alu {
                op: w,
                d: reg_zr(w, 0),
                a: reg_zr(w, 5),
                b: reg_zr(w, 5),
            })
        } else {
            None
        }
    // udiv/sdiv/lslv/lsrv/asrv/rorv xd, xn, xm
    } else if w & 0x7FE00000 == 0x1AC00000 {
        if fld(w, 10, 6) == 2 || fld(w, 10, 6) == 3 || (fld(w, 10, 6) >= 8 && fld(w, 10, 6) <= 11) {
            Some(Instr::Alu {
                op: w,
                d: reg_zr(w, 0),
                a: reg_zr(w, 5),
                b: reg_zr(w, 16),
            })
        } else {
            None
        }
    // mrs xt, nzcv: the flags into a register. No other system register.
    } else if w & 0xFFFFFFE0 == 0xD53B4200 {
        Some(Instr::Alu {
            op: w,
            d: reg_zr(w, 0),
            a: XZR,
            b: XZR,
        })
    // msr nzcv, xt: a register into the flags
    } else if w & 0xFFFFFFE0 == 0xD51B4200 {
        Some(Instr::Alu {
            op: w,
            d: XZR,
            a: reg_zr(w, 0),
            b: reg_zr(w, 0),
        })
    } else {
        None
    }
}

/// The registers tenant code cannot write freely.
fn reserved(r: u32) -> bool {
    r == RT || r == RS || r == RA || r == RC || r == RB || r == LR || r == X18 || r == SP
}

/// `a` is the address of an instruction in the code cache.
pub fn valid_pc(l: &Layout, a: u64) -> bool {
    a >= l.code_base && a - l.code_base < CODE_SIZE && a % 4 == 0
}

/// `a` is the address of a byte of the code cache. The host asks this about
/// the pc of a thread that faulted: only a thread that was running sandboxed
/// code is taken out of the sandbox.
pub fn in_code(l: &Layout, a: u64) -> bool {
    a >= l.code_base && a - l.code_base < CODE_SIZE
}

/// The instruction after the one at `a` is in the code cache.
fn fall(l: &Layout, a: u64) -> bool {
    if a > 0xFFFF_FFFF_FFFF_FFFB {
        false
    } else {
        valid_pc(l, a + 4)
    }
}

/// The target of a branch at `a` is in the code cache.
fn target_ok(l: &Layout, a: u64, off: i64) -> bool {
    if off >= 0 {
        let m = off as u64;
        if a > 0xFFFF_FFFF_FFFF_FFFF - m {
            false
        } else {
            valid_pc(l, a + m)
        }
    } else {
        // -off, without overflow for the smallest i64.
        let m = (-(off + 1)) as u64 + 1;
        if a >= m {
            valid_pc(l, a - m)
        } else {
            valid_pc(l, 0)
        }
    }
}

/// A load or store may only go through a data-address register with a small
/// offset, through the region base with an offset that stays in the region,
/// or through the region base with a 32-bit index.
fn mode_ok(l: &Layout, m: Mode) -> bool {
    match m {
        Mode::Imm { b, off } => {
            ((b == RA || b == RS) && off <= l.guard && l.guard - off >= 8)
                || (b == RB && off <= DATA_SIZE - 8)
        }
        Mode::Uxtw { b, n: _ } => b == RB,
    }
}

/// May instruction `i` be placed at address `a` of the code cache?
pub fn accepts(l: &Layout, a: u64, i: Instr) -> bool {
    match i {
        Instr::Ldr { t, m } => !reserved(t) && mode_ok(l, m) && fall(l, a),
        Instr::Str { t: _, m } => mode_ok(l, m) && fall(l, a),
        Instr::AddUxtw { d, b, n: _, sh } => {
            fall(l, a)
                && (if d == RA || d == RS {
                    b == RB && sh == 0
                } else if d == RT || d == LR {
                    b == RC && sh == 2
                } else {
                    !reserved(d)
                })
        }
        Instr::Mov { d, n } => {
            fall(l, a)
                && (if d == RA || d == RS {
                    n == RA || n == RS
                } else if d == RT || d == LR {
                    n == RT || n == LR
                } else {
                    !reserved(d)
                })
        }
        Instr::Alu {
            op: _,
            d,
            a: _,
            b: _,
        } => !reserved(d) && fall(l, a),
        Instr::B { off } => target_ok(l, a, off),
        Instr::Bcond { c: _, off } => target_ok(l, a, off) && fall(l, a),
        Instr::Bl { off } => target_ok(l, a, off) && fall(l, a),
        Instr::Br { r } => r == RT || r == LR,
        Instr::Blr { r } => (r == RT || r == LR) && fall(l, a),
        Instr::Ret => true,
    }
}

/// May the instruction word `w` be placed at address `a` of the code cache?
/// `a` is not checked to be an address of the code cache; see
/// [`may_install`].
pub fn accepts_word(l: &Layout, a: u64, w: u32) -> bool {
    match decode(w) {
        Some(i) => accepts(l, a, i),
        None => false,
    }
}

/// May the nucleus write the instruction word `w` at address `a`? This is
/// the one question the nucleus asks before every write to the code cache.
pub fn may_install(l: &Layout, a: u64, w: u32) -> bool {
    valid_pc(l, a) && accepts_word(l, a, w)
}
