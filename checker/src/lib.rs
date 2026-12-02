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

/// A sandbox lies below this. macOS has no user-space addresses above it;
/// on Linux the host layer asks for addresses below it. Far above it a CPU
/// may ignore the top byte of an address, which the model does not know.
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

/// The size of an element of a logical immediate's bit mask, less one:
/// the whole register with `N`, and otherwise what the leading ones of
/// `imms` say. 0 if they say none.
fn mask_levels(n: u32, imms: u32) -> u32 {
    if n == 1 {
        63
    } else if imms < 32 {
        31
    } else if imms < 48 {
        15
    } else if imms < 56 {
        7
    } else if imms < 60 {
        3
    } else if imms < 62 {
        1
    } else {
        0
    }
}

/// Is there a bit mask for the fields `N`, `imms` and `immr` of a logical
/// instruction with an immediate? The element may not be all ones: no CPU
/// has that word. And the rotation has to be within the element. A CPU
/// does execute a word whose rotation is beyond it, and ignores the bits
/// that are too many; but the model of the CPU that the proofs are about
/// refuses such a word, and no assembler writes one. So it is not on the
/// whitelist, and the model and the machine do the same with every word
/// that is.
fn mask_ok(n: u32, imms: u32, immr: u32) -> bool {
    let levels = mask_levels(n, imms);
    imms % (levels + 1) != levels && immr <= levels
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
        } else if !mask_ok(fld(w, 22, 1), fld(w, 10, 6), fld(w, 16, 6)) {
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
    // crc32b/h/w/x, crc32cb/ch/cw/cx wd, wn, wm|xm: a checksum into a
    // general-purpose register. 64 bits of data exactly in the 64-bit form.
    } else if w & 0x7FE0E000 == 0x1AC04000 {
        if (fld(w, 31, 1) == 1) == (fld(w, 10, 2) == 3) {
            Some(Instr::Alu {
                op: w,
                d: reg_zr(w, 0),
                a: reg_zr(w, 5),
                b: reg_zr(w, 16),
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
        decode_fp(w)
    }
}

// Floating point and vectors.
//
// These instructions compute on the 32 SIMD and floating-point registers.
// Some move a value between one of those and a general-purpose register,
// or set the flags. None touches memory or `sp`, so each is an `Alu`
// instruction that writes the general-purpose register `d`, or `XZR` if it
// writes none. The SIMD and floating-point registers are no concern of the
// rules.
//
// The arm64 engine of the proofs models only some of these instructions,
// and some only for some values of their fields. The conditions below are
// those under which it executes the word: `sfi-arm64/SfiArm64/Vector.lean`
// proves of every word accepted here that the engine executes it and
// moves on. An instruction the engine does not model is not accepted, even
// if a CPU executes it. Each condition takes the fields of the word as
// numbers, as `sfi/Sfi/Word.lean` does.

/// The fields `q`, `u`, `size` and `opcode` of a vector instruction that
/// has three registers of the same arrangement (`and`, `add`, `cmeq`,
/// `umaxp`, ...). Floating-point vector arithmetic is not modelled.
///
/// The conditions of this part are written with `&` and `|`, which take
/// both sides, so that each is one expression without branches for the
/// translation to Lean.
fn ok_three_same(q: u32, u: u32, size: u32, op: u32) -> bool {
    (op == 3)
        | (!((size == 3) & (q == 0))
            & ((op == 1)
                | (op == 5)
                | (op == 6)
                | (op == 7)
                | (op == 8)
                | (op == 9)
                | (op == 10)
                | (op == 11)
                | (op == 16)
                | (op == 17)
                | ((u == 0) & (op == 23))
                | ((size != 3)
                    & ((op == 0)
                        | (op == 2)
                        | (op == 4)
                        | (op == 12)
                        | (op == 13)
                        | (op == 14)
                        | (op == 15)
                        | (op == 18)
                        | (op == 20)
                        | (op == 21)))
                | ((op == 19) & (((u == 0) & (size != 3)) | ((u == 1) & (size == 0))))
                | ((op == 22) & ((size == 1) | (size == 2)))))
}

/// The fields of a vector instruction with two registers (`rev64`,
/// `cmeq #0`, `cnt`, `xtn`, `abs`, ...).
fn ok_two_misc(q: u32, u: u32, size: u32, op: u32) -> bool {
    ((op == 0) & (((u == 0) & (size != 3)) | ((u == 1) & (size < 2))))
        | ((op == 1) & (u == 0) & (size == 0))
        | (((op == 2) | (op == 4) | (op == 6) | (op == 18) | (op == 20)) & (size != 3))
        | (((op == 3) | (op == 7) | (op == 8) | (op == 9) | (op == 11)) & !((size == 3) & (q == 0)))
        | ((op == 10) & (u == 0) & !((size == 3) & (q == 0)))
        | ((op == 5) & ((size == 0) | ((u == 1) & (size == 1))))
        | ((op == 15) & (2 <= size) & !((size == 3) & (q == 0)))
        | ((op == 19) & (u == 1) & (size != 3))
        | ((op == 28) & (size == 2))
}

/// The fields of a vector instruction across the lanes of one register
/// (`addv`, `umaxv`, `uaddlv`, ...).
fn ok_across(q: u32, u: u32, size: u32, op: u32) -> bool {
    !(((size == 2) & (q == 0)) | (size == 3))
        & ((op == 3) | ((u == 0) & (op == 27)) | (op == 10) | (op == 26))
}

/// The fields `q`, `op`, `immh` and `opcode` of a vector instruction with
/// an immediate (`movi`, `mvni`, `orr #imm`, `shl`, `ushr`, `shrn`,
/// `ushll`, ...).
fn ok_imm_shift(q: u32, op: u32, immh: u32, opc: u32) -> bool {
    if immh == 0 {
        (opc % 2 == 0) & !((op == 1) & (opc == 30) & (q == 0))
    } else {
        (((opc == 0) | (opc == 2) | (opc == 4) | (opc == 6) | (opc == 14))
            & !((8 <= immh) & (q == 0)))
            | ((op == 0) & (opc == 10) & !((8 <= immh) & (q == 0)))
            | ((op == 1) & ((opc == 8) | (opc == 10) | (opc == 12)) & !((8 <= immh) & (q == 0)))
            | (((opc == 16) | (opc == 17) | (opc == 18) | (opc == 19) | (opc == 20)) & (immh < 8))
    }
}

/// The size in bits of the elements that `imm5` of `dup`, `ins`, `umov`
/// and `smov` names: given by its lowest bit that is set.
fn ins_size(imm5: u32) -> u32 {
    if imm5 % 2 == 1 {
        8
    } else if imm5 % 4 == 2 {
        16
    } else if imm5 % 8 == 4 {
        32
    } else {
        64
    }
}

/// `umov` and `smov`: an element of a vector into a general-purpose
/// register. The fields `q`, `op`, `imm5` and `imm4`.
fn ins_to_gpr(q: u32, op: u32, imm5: u32, imm4: u32) -> bool {
    let size = ins_size(imm5);
    (imm5 % 16 != 0)
        & (op == 0)
        & (((imm4 == 7) & (((q == 1) & (size == 64)) | ((q == 0) & (size < 64))))
            | ((imm4 == 5) & (((q == 1) & (size < 64)) | ((q == 0) & (size < 32)))))
}

/// `dup` and `ins` of a general-purpose register into a vector.
fn ins_from_gpr(q: u32, op: u32, imm5: u32, imm4: u32) -> bool {
    let size = ins_size(imm5);
    (imm5 % 16 != 0)
        & (op == 0)
        & (((imm4 == 1) & !((size == 64) & (q == 0))) | ((q == 1) & (imm4 == 3)))
}

/// `dup` and `ins` of an element of a vector.
fn ins_vec(q: u32, op: u32, imm5: u32, imm4: u32) -> bool {
    let size = ins_size(imm5);
    (imm5 % 16 != 0)
        & (((op == 0) & (imm4 == 0) & !((size == 64) & (q == 0))) | ((q == 1) & (op == 1)))
}

/// The forms of `fmov` between a general-purpose register and a SIMD
/// register that exist: 32 bits, 64 bits, and the upper half of a vector.
fn fmov_pair(sf: u32, ftype: u32, rmode: u32) -> bool {
    ((sf == 0) & (ftype == 0) & (rmode == 0))
        | ((sf == 1) & (ftype == 1) & (rmode == 0))
        | ((sf == 1) & (ftype == 2) & (rmode == 1))
}

/// A conversion or move from a floating-point register into a
/// general-purpose register (`fmov xd, dn`, `fcvtzs`, `fcvtns`, `fcvtas`,
/// ...). The fields `sf`, `ftype`, `rmode` and `opcode`.
fn fmov_to_gpr(sf: u32, ftype: u32, rmode: u32, op: u32) -> bool {
    ((op == 6) & fmov_pair(sf, ftype, rmode))
        | (((op == 0) | (op == 1)) & (ftype < 2))
        | (((op == 4) | (op == 5)) & (rmode == 0) & (ftype < 2))
}

/// A conversion or move from a general-purpose register into a
/// floating-point register (`fmov dd, xn`, `scvtf`, `ucvtf`).
fn fmov_from_gpr(sf: u32, ftype: u32, rmode: u32, op: u32) -> bool {
    ((op == 7) & fmov_pair(sf, ftype, rmode))
        | (((op == 2) | (op == 3)) & (rmode == 0) & (ftype < 2))
}

/// A conversion between floating point and fixed point: `fcvtzs`,
/// `fcvtzu` into a general-purpose register (`to_gpr`), `scvtf`, `ucvtf`
/// from one. The fields `sf`, `ftype`, `rmode`, `opcode` and `scale`.
fn ok_fixed(to_gpr: bool, sf: u32, ftype: u32, rmode: u32, op: u32, scale: u32) -> bool {
    !((sf == 0) & (scale < 32))
        & (ftype < 2)
        & ((to_gpr & (rmode == 3) & (op < 2)) | (!to_gpr & (rmode == 0) & ((op == 2) | (op == 3))))
}

/// Floating point with one source (`fmov`, `fabs`, `fneg`, `fsqrt`, `fcvt`
/// between single and double, `frint*`): the fields `ftype` and `opcode`.
/// Half precision is not modelled.
fn ok_fp1(ftype: u32, op: u32) -> bool {
    ((ftype < 2) & ((op < 4) | ((8 <= op) & (op <= 15) & (op != 13))))
        | ((ftype == 0) & (op == 5))
        | ((ftype == 1) & (op == 4))
}

/// An instruction on SIMD and floating-point registers that writes no
/// general-purpose register.
fn vector(w: u32) -> Instr {
    Instr::Alu {
        op: w,
        d: XZR,
        a: XZR,
        b: XZR,
    }
}

/// One that writes the general-purpose register in the field at bit 0.
fn vector_to_gpr(w: u32) -> Instr {
    Instr::Alu {
        op: w,
        d: reg_zr(w, 0),
        a: XZR,
        b: XZR,
    }
}

/// One that reads the general-purpose register in the field at bit 5.
fn vector_from_gpr(w: u32) -> Instr {
    Instr::Alu {
        op: w,
        d: XZR,
        a: reg_zr(w, 5),
        b: reg_zr(w, 5),
    }
}

/// `Some(vector(w))` if `ok`, else nothing.
fn vector_if(ok: bool, w: u32) -> Option<Instr> {
    if ok { Some(vector(w)) } else { None }
}

/// Scalar floating point, in single and double precision.
fn decode_fp(w: u32) -> Option<Instr> {
    let ftype = fld(w, 22, 2);
    // fmov, fabs, fneg, fsqrt, fcvt, frint* sd|dd, sn|dn
    if w & 0xFF207C00 == 0x1E204000 {
        vector_if(ok_fp1(ftype, fld(w, 15, 6)), w)
    // fmul, fdiv, fadd, fsub, fmax, fmin, fmaxnm, fminnm, fnmul
    } else if w & 0xFF200C00 == 0x1E200800 {
        vector_if((ftype < 2) & (fld(w, 12, 4) <= 8), w)
    // fcmp, fcmpe: write the flags
    } else if w & 0xFF203C00 == 0x1E202000 {
        let op2 = fld(w, 0, 5);
        vector_if(
            (ftype < 2)
                & (fld(w, 14, 2) == 0)
                & ((op2 == 0) | (op2 == 8) | (op2 == 16) | (op2 == 24)),
            w,
        )
    // fmov sd|dd, #imm
    } else if w & 0xFF201FE0 == 0x1E201000 {
        vector_if(ftype < 2, w)
    // fccmp, fccmpe: write the flags
    } else if w & 0xFF200C00 == 0x1E200400 {
        vector_if(ftype < 2, w)
    // fcsel
    } else if w & 0xFF200C00 == 0x1E200C00 {
        vector_if(ftype < 2, w)
    // fmadd, fmsub, fnmadd, fnmsub
    } else if w & 0xFF000000 == 0x1F000000 {
        vector_if(ftype < 2, w)
    // fcvtzs, fcvtzu, scvtf, ucvtf with a fixed point
    } else if w & 0x7F200000 == 0x1E000000 {
        let (sf, rmode, op, scale) = (fld(w, 31, 1), fld(w, 19, 2), fld(w, 16, 3), fld(w, 10, 6));
        if ok_fixed(true, sf, ftype, rmode, op, scale) {
            Some(vector_to_gpr(w))
        } else if ok_fixed(false, sf, ftype, rmode, op, scale) {
            Some(vector_from_gpr(w))
        } else {
            None
        }
    } else {
        decode_vec(w)
    }
}

/// Vector instructions: AES, SHA, polynomial multiplication, table lookup,
/// and the integer instructions on vectors that the engine models.
fn decode_vec(w: u32) -> Option<Instr> {
    let (q, u, size) = (fld(w, 30, 1), fld(w, 29, 1), fld(w, 22, 2));
    // aese/aesd/aesmc/aesimc vd.16b, vn.16b
    if w & 0xFFFFCC00 == 0x4E284800 {
        Some(vector(w))
    // fmov, fcvt*, scvtf, ucvtf between a general-purpose and a
    // floating-point register
    } else if w & 0x7F20FC00 == 0x1E200000 {
        let (sf, rmode, op) = (fld(w, 31, 1), fld(w, 19, 2), fld(w, 16, 3));
        if fmov_to_gpr(sf, size, rmode, op) {
            Some(vector_to_gpr(w))
        } else if fmov_from_gpr(sf, size, rmode, op) {
            Some(vector_from_gpr(w))
        } else {
            None
        }
    // movi, mvni, orr, bic vd, #imm; shl, ushr, sshr, sri, sli, shrn,
    // ushll, sshll vd, vn, #shift and their rounding and saturating forms
    } else if w & 0x9F800400 == 0x0F000400 {
        vector_if(ok_imm_shift(q, u, fld(w, 19, 4), fld(w, 11, 5)), w)
    // tbl/tbx vd, {vn..}, vm
    } else if w & 0xBFE08C00 == 0x0E000000 {
        Some(vector(w))
    // addp dd, vn.2d
    } else if w & 0xFFFFFC00 == 0x5EF1B800 {
        Some(vector(w))
    // dup (mov) vd, vn.t[i] into a scalar
    } else if w & 0xFFE0FC00 == 0x5E000400 {
        vector_if(fld(w, 16, 5) % 16 != 0, w)
    // dup, ins, umov, smov
    } else if w & 0x9FE08400 == 0x0E000400 {
        let (imm5, imm4) = (fld(w, 16, 5), fld(w, 11, 4));
        if ins_to_gpr(q, u, imm5, imm4) {
            Some(vector_to_gpr(w))
        } else if ins_from_gpr(q, u, imm5, imm4) {
            Some(vector_from_gpr(w))
        } else {
            vector_if(ins_vec(q, u, imm5, imm4), w)
        }
    // three registers of the same arrangement
    } else if w & 0x9F200400 == 0x0E200400 {
        vector_if(ok_three_same(q, u, size, fld(w, 11, 5)), w)
    // two registers
    } else if w & 0x9F3E0C00 == 0x0E200800 {
        vector_if(ok_two_misc(q, u, size, fld(w, 12, 5)), w)
    // across the lanes
    } else if w & 0x9F3E0C00 == 0x0E300800 {
        vector_if(ok_across(q, u, size, fld(w, 12, 5)), w)
    // uzp1/uzp2/zip1/zip2/trn1/trn2
    } else if w & 0xBF208C00 == 0x0E000800 {
        let op = fld(w, 12, 3);
        vector_if(!((op == 0) | (op == 4) | ((size == 3) & (q == 0))), w)
    // ext
    } else if w & 0xBFE08400 == 0x2E000000 {
        vector_if(!((q == 0) & (8 <= fld(w, 11, 4))), w)
    // pmull/pmull2
    } else if w & 0xBF20FC00 == 0x0E20E000 {
        vector_if((size == 0) | (size == 3), w)
    // three registers, wider or narrower (saddl, umull, addhn, ...)
    } else if w & 0x9F200C00 == 0x0E200000 {
        let op = fld(w, 12, 4);
        vector_if((size != 3) & ((op <= 8) | (op == 10) | (op == 12)), w)
    // sha1h, sha1su1, sha256su0
    } else if w & 0xFFFE0C00 == 0x5E280800 {
        vector_if(fld(w, 12, 5) <= 2, w)
    // sha1c, sha1p, sha1m, sha1su0, sha256h, sha256h2, sha256su1
    } else if w & 0xFFE08C00 == 0x5E000000 {
        vector_if(fld(w, 12, 3) != 7, w)
    // sha512su0
    } else if w & 0xFFFFFC00 == 0xCEC08000 {
        Some(vector(w))
    // sha512h, sha512h2, sha512su1, rax1
    } else if w & 0xFFE0F000 == 0xCE608000 {
        Some(vector(w))
    // eor3, bcax
    } else if w & 0xFFC08000 == 0xCE000000 {
        Some(vector(w))
    // xar
    } else if w & 0xFFE00000 == 0xCE800000 {
        Some(vector(w))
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
