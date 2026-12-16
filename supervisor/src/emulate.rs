//! Emulates the guest's floating-point and SIMD instructions, and a few
//! others that the translator has no code for.
//!
//! Untrusted. These instructions are not on the checker's whitelist, so the
//! translator does not emit them: it sends the guest here instead. The
//! guest's registers are in the context block in its own region, and
//! everything here reads and writes them through the gate. A wrong result
//! is the guest's loss only.
//!
//! The host is an arm64 machine too, and Rust's arithmetic on `f32` and
//! `f64` is the machine's: sums, products, quotients and conversions come
//! out as the guest's instruction would give them, rounding to nearest.
//!
//! One instruction costs a trip through the nucleus. An instruction that
//! turns out to matter for speed can go onto the whitelist, with its proof.

use checker::gate::{Gate, Host};
use translator::{CTX_FLAGS, CTX_SP, slot, vslot};

/// The guest thread as the stubs left it in the context block.
struct Cpu<'a, H: Host> {
    gate: &'a mut Gate<H>,
    /// The guest address at which the instruction reached for memory that
    /// is not there, and whether that was to write.
    fault: Option<(u64, bool)>,
}

/// Why an instruction was not emulated.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Trouble {
    /// It is not known here.
    Unknown,
    /// It reaches for memory at this guest address, to write or to read,
    /// and the guest has none there. No register has changed.
    Fault { addr: u64, write: bool },
}

/// What a register field of value 31 means.
#[derive(Clone, Copy, PartialEq)]
enum R31 {
    Sp,
    Zr,
}

fn fld(w: u32, lo: u32, len: u32) -> u32 {
    (w >> lo) & ((1 << len) - 1)
}

impl<H: Host> Cpu<'_, H> {
    fn x(&self, r: u32, r31: R31) -> Option<u64> {
        match (r, r31) {
            (31, R31::Zr) => Some(0),
            (31, R31::Sp) => self.gate.read(CTX_SP),
            _ => self.gate.read(slot(r)),
        }
    }

    fn set_x(&mut self, r: u32, r31: R31, v: u64) -> Option<()> {
        match (r, r31) {
            (31, R31::Zr) => Some(()),
            (31, R31::Sp) => self.gate.write(CTX_SP, v).then_some(()),
            _ => self.gate.write(slot(r), v).then_some(()),
        }
    }

    fn v(&self, r: u32) -> Option<u128> {
        let lo = self.gate.read(vslot(r))?;
        let hi = self.gate.read(vslot(r) + 8)?;
        Some((hi as u128) << 64 | lo as u128)
    }

    fn set_v(&mut self, r: u32, v: u128) -> Option<()> {
        (self.gate.write(vslot(r), v as u64) && self.gate.write(vslot(r) + 8, (v >> 64) as u64))
            .then_some(())
    }

    /// The low 64 bits as a double, and the low 32 bits as a single.
    fn d(&self, r: u32) -> Option<f64> {
        Some(f64::from_bits(self.gate.read(vslot(r))?))
    }

    fn s(&self, r: u32) -> Option<f32> {
        Some(f32::from_bits(self.gate.read(vslot(r))? as u32))
    }

    /// Writing a scalar clears the rest of the register.
    fn set_d(&mut self, r: u32, v: f64) -> Option<()> {
        self.set_v(r, v.to_bits() as u128)
    }

    fn set_s(&mut self, r: u32, v: f32) -> Option<()> {
        self.set_v(r, v.to_bits() as u128)
    }

    /// The flags, as the four bits N, Z, C, V.
    fn flags(&self) -> Option<u32> {
        Some((self.gate.read(CTX_FLAGS)? >> 28) as u32 & 0xF)
    }

    fn set_flags(&mut self, nzcv: u32) -> Option<()> {
        self.gate
            .write(CTX_FLAGS, (nzcv as u64 & 0xF) << 28)
            .then_some(())
    }

    /// Bytes of guest memory. A guest address is its low 32 bits, as in
    /// translated code. Where there is no memory, the address is noted.
    fn load(&mut self, addr: u64, buf: &mut [u8]) -> Option<()> {
        for (i, b) in buf.iter_mut().enumerate() {
            let a = addr.wrapping_add(i as u64) & 0xFFFF_FFFF;
            // The gate reads eight bytes: at the end of memory, take the
            // byte from the eight that end there.
            let got = match self.gate.read(a) {
                Some(v) => Some(v as u8),
                None => a
                    .checked_sub(7)
                    .and_then(|low| self.gate.read(low))
                    .map(|v| (v >> 56) as u8),
            };
            let Some(got) = got else {
                self.fault = Some((a, false));
                return None;
            };
            *b = got;
        }
        Some(())
    }

    fn store(&mut self, addr: u64, buf: &[u8]) -> Option<()> {
        for (i, b) in buf.iter().enumerate() {
            let a = addr.wrapping_add(i as u64) & 0xFFFF_FFFF;
            let done = match self.gate.read(a) {
                Some(v) => self.gate.write(a, v & !0xFF | *b as u64),
                None => match a
                    .checked_sub(7)
                    .and_then(|low| Some((low, self.gate.read(low)?)))
                {
                    Some((low, v)) => self.gate.write(low, v & !(0xFF << 56) | (*b as u64) << 56),
                    None => false,
                },
            };
            if !done {
                self.fault = Some((a, true));
                return None;
            }
        }
        Some(())
    }
}

/// Does the condition `cond` of an instruction hold under the flags `nzcv`?
fn holds(cond: u32, nzcv: u32) -> bool {
    let (n, z, c, v) = (nzcv & 8 != 0, nzcv & 4 != 0, nzcv & 2 != 0, nzcv & 1 != 0);
    let base = match cond >> 1 {
        0 => z,
        1 => c,
        2 => n,
        3 => v,
        4 => c && !z,
        5 => n == v,
        6 => n == v && !z,
        _ => true,
    };
    if cond & 1 == 1 && cond != 15 {
        !base
    } else {
        base
    }
}

/// The flags after comparing `a` with `b`.
fn compare(a: f64, b: f64) -> u32 {
    if a.is_nan() || b.is_nan() {
        0b0011
    } else if a == b {
        0b0110
    } else if a < b {
        0b1000
    } else {
        0b0010
    }
}

/// `fmax` and `fmin`: a NaN operand gives NaN, and -0 is less than +0.
fn max(a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() {
        a + b
    } else if a == b {
        // Equal, or the two zeros.
        if a.is_sign_negative() { b } else { a }
    } else if a > b {
        a
    } else {
        b
    }
}

fn min(a: f64, b: f64) -> f64 {
    -max(-a, -b)
}

/// The square root, correctly rounded, without a library: by integers.
fn sqrt(x: f64) -> f64 {
    if x.is_nan() || x == 0.0 || x == f64::INFINITY {
        return x + x;
    }
    if x < 0.0 {
        return f64::NAN;
    }
    // x = m * 2^e with m a 53-bit integer; make e even.
    let bits = x.to_bits();
    let mut e = ((bits >> 52) & 0x7FF) as i64;
    let mut m = bits & ((1 << 52) - 1);
    if e == 0 {
        // Subnormal: normalise.
        let shift = m.leading_zeros() as i64 - 11;
        m <<= shift;
        e = 1 - shift;
    } else {
        m |= 1 << 52;
    }
    e -= 1075;
    if e & 1 != 0 {
        m <<= 1;
        e -= 1;
    }
    // The root of m * 2^54 has 54 bits: one more than the result needs, to
    // round with, and whatever is left over decides a tie.
    let n = (m as u128) << 54;
    let mut r: u128 = 0;
    let mut bit: u128 = 1 << 110;
    let mut rest = n;
    while bit != 0 {
        if rest >= r + bit {
            rest -= r + bit;
            r = (r >> 1) + bit;
        } else {
            r >>= 1;
        }
        bit >>= 2;
    }
    let mut root = r as u64;
    let half = root & 1;
    root >>= 1;
    if half == 1 && (rest != 0 || root & 1 == 1) {
        root += 1;
    }
    // root * 2^((e - 54) / 2 + 1) with root of 53 bits
    let exp = (e - 54) / 2 + 1 + 52 + 1023;
    f64::from_bits(((exp as u64) << 52) + (root - (1 << 52)))
}

/// A finite number that is not zero as `m * 2^e`, with a mantissa `m` of
/// exactly 53 bits.
fn parts(x: f64) -> (u64, i32) {
    let bits = x.to_bits();
    let field = ((bits >> 52) & 0x7FF) as i32;
    let frac = bits & ((1 << 52) - 1);
    if field == 0 {
        let shift = frac.leading_zeros() as i32 - 11;
        (frac << shift, -1074 - shift)
    } else {
        (frac | 1 << 52, field - 1075)
    }
}

/// `a * b + c` with one rounding at the end, to double precision or, with
/// `single`, to single precision (the operands are then singles). Done with
/// integers: the product of two mantissas fits in 128 bits.
fn fma(a: f64, b: f64, c: f64, single: bool) -> f64 {
    if a.is_nan() || b.is_nan() || c.is_nan() || a.is_infinite() || b.is_infinite() {
        return a * b + c;
    }
    if c.is_infinite() {
        return c;
    }
    if a == 0.0 || b == 0.0 {
        return a * b + c;
    }
    if c == 0.0 && !single {
        return a * b;
    }
    let negative_p = a.is_sign_negative() != b.is_sign_negative();
    let ((ma, ea), (mb, eb)) = (parts(a), parts(b));
    // The product, with its highest bit at bit 126.
    let p = ma as u128 * mb as u128;
    let sh = p.leading_zeros() as i32 - 1;
    let (mut x, mut ex, mut negative) = (p << sh, ea + eb - sh, negative_p);
    // The sum of product and addend as `r * 2^ex`. The lowest bit of `r`
    // may stand for bits that were shifted out below it.
    let r = if c == 0.0 {
        x
    } else {
        let (mc, ec) = parts(c);
        let (mut y, mut ey, mut negative_y) = ((mc as u128) << 74, ec - 74, c.is_sign_negative());
        // `x` is the larger of the two in magnitude.
        if (ey, y) > (ex, x) {
            core::mem::swap(&mut x, &mut y);
            core::mem::swap(&mut ex, &mut ey);
            core::mem::swap(&mut negative, &mut negative_y);
        }
        let d = (ex - ey) as u32;
        let y = if d == 0 {
            y
        } else if d >= 127 {
            1
        } else {
            (y >> d) | (y & ((1 << d) - 1) != 0) as u128
        };
        if negative == negative_y { x + y } else { x - y }
    };
    if r == 0 {
        return 0.0;
    }
    // Round to `p` bits, or to fewer where the result is subnormal.
    let (precision, emin, emax) = if single {
        (24, -126, 127)
    } else {
        (53, -1022, 1023)
    };
    let top = 127 - r.leading_zeros() as i32;
    let e = ex + top;
    let mut drop = top - (precision - 1);
    if e < emin {
        drop += emin - e;
    }
    let mut m = if drop <= 0 {
        (r << -drop) as u64
    } else if drop >= 128 {
        0
    } else {
        let (kept, rest, half) = (
            (r >> drop) as u64,
            r & ((1 << drop) - 1),
            1u128 << (drop - 1),
        );
        kept + (rest > half || (rest == half && kept & 1 == 1)) as u64
    };
    // `m * 2^scale` is the result.
    let mut scale = e.max(emin) - (precision - 1);
    if m == 1 << precision {
        m >>= 1;
        scale += 1;
    }
    let value = if m == 0 {
        0.0
    } else if scale + precision - 1 > emax {
        f64::INFINITY
    } else if single {
        // Exact in double precision: scale by a power of two.
        m as f64 * f64::from_bits(((scale + 1023) as u64) << 52)
    } else if m < 1 << 52 {
        // Subnormal: the mantissa is the bit pattern.
        f64::from_bits(m)
    } else {
        f64::from_bits(((scale + 52 + 1023) as u64) << 52 | (m & ((1 << 52) - 1)))
    };
    if negative { -value } else { value }
}

/// The value of `x` rounded to an integer in the direction `mode`: 0 to
/// nearest with ties to even, 1 up, 2 down, 3 towards zero, 4 to nearest
/// with ties away from zero.
fn round(x: f64, mode: u32) -> f64 {
    if x.is_nan() || x.is_infinite() || x.abs() >= 4503599627370496.0 {
        return x + 0.0;
    }
    let t = x as i64 as f64;
    let r = match mode {
        3 => t,
        1 => {
            if t < x {
                t + 1.0
            } else {
                t
            }
        }
        2 => {
            if t > x {
                t - 1.0
            } else {
                t
            }
        }
        _ => {
            let diff = (x - t).abs();
            let away = if x < 0.0 { t - 1.0 } else { t + 1.0 };
            if diff > 0.5 || (diff == 0.5 && (mode == 4 || t as i64 & 1 != 0)) {
                away
            } else {
                t
            }
        }
    };
    // The sign of zero is the sign of the operand.
    if r == 0.0 && x.is_sign_negative() {
        -0.0
    } else {
        r
    }
}

/// A double to a signed or unsigned integer of 32 or 64 bits, after
/// rounding in the direction `mode`. Out of range gives the nearest
/// integer there is, and NaN gives 0, as the machine does.
fn to_int(x: f64, mode: u32, unsigned: bool, wide: bool) -> u64 {
    let r = round(x, mode);
    match (unsigned, wide) {
        (false, true) => r as i64 as u64,
        (false, false) => r as i32 as u32 as u64,
        (true, true) => r as u64,
        (true, false) => r as u32 as u64,
    }
}

/// Scalar floating-point instructions. `None` for one this does not know.
fn scalar<H: Host>(cpu: &mut Cpu<H>, w: u32) -> Option<()> {
    let (rd, rn, rm) = (fld(w, 0, 5), fld(w, 5, 5), fld(w, 16, 5));
    // fmov between a general register and the upper half of a SIMD
    // register: how the two halves of a 128-bit number travel.
    if w & 0xFFFE_FC00 == 0x9EAE_0000 {
        return if fld(w, 16, 1) == 0 {
            let v = (cpu.v(rn)? >> 64) as u64;
            cpu.set_x(rd, R31::Zr, v)
        } else {
            let (x, old) = (cpu.x(rn, R31::Zr)?, cpu.v(rd)?);
            cpu.set_v(rd, (x as u128) << 64 | old as u64 as u128)
        };
    }
    // Single or double precision; half precision is not emulated.
    let double = match fld(w, 22, 2) {
        0 => false,
        1 => true,
        _ => return None,
    };
    // An operand, and a result, in the instruction's precision.
    let get = |cpu: &Cpu<H>, r: u32| -> Option<f64> {
        if double {
            cpu.d(r)
        } else {
            cpu.s(r).map(f64::from)
        }
    };
    let put = |cpu: &mut Cpu<H>, r: u32, v: f64| -> Option<()> {
        if double {
            cpu.set_d(r, v)
        } else {
            cpu.set_s(r, v as f32)
        }
    };
    // In single precision the arithmetic has to be done in single precision:
    // rounding twice is not the same as rounding once.
    let arith = |cpu: &Cpu<H>, op: u32, n: u32, m: u32| -> Option<f64> {
        if double {
            let (a, b) = (cpu.d(n)?, cpu.d(m)?);
            Some(match op {
                0 => a * b,
                1 => a / b,
                2 => a + b,
                3 => a - b,
                4 => max(a, b),
                5 => min(a, b),
                8 => -(a * b),
                _ => return None,
            })
        } else {
            let (a, b) = (cpu.s(n)?, cpu.s(m)?);
            Some(f64::from(match op {
                0 => a * b,
                1 => a / b,
                2 => a + b,
                3 => a - b,
                4 => max(a.into(), b.into()) as f32,
                5 => min(a.into(), b.into()) as f32,
                8 => -(a * b),
                _ => return None,
            }))
        }
    };

    // Conversions between floating point and integers, and moves between
    // the two kinds of register.
    if w & 0x5F20_FC00 == 0x1E20_0000 {
        let wide = w >> 31 == 1;
        let (rmode, opcode) = (fld(w, 19, 2), fld(w, 16, 3));
        return match (rmode, opcode) {
            // fcvt[nmpza][su]: to an integer
            (0, 0) | (0, 1) => {
                let v = to_int(get(cpu, rn)?, 0, opcode == 1, wide);
                cpu.set_x(rd, R31::Zr, v)
            }
            (1, 0) | (1, 1) => {
                let v = to_int(get(cpu, rn)?, 1, opcode == 1, wide);
                cpu.set_x(rd, R31::Zr, v)
            }
            (2, 0) | (2, 1) => {
                let v = to_int(get(cpu, rn)?, 2, opcode == 1, wide);
                cpu.set_x(rd, R31::Zr, v)
            }
            (3, 0) | (3, 1) => {
                let v = to_int(get(cpu, rn)?, 3, opcode == 1, wide);
                cpu.set_x(rd, R31::Zr, v)
            }
            (0, 4) | (0, 5) => {
                let v = to_int(get(cpu, rn)?, 4, opcode == 5, wide);
                cpu.set_x(rd, R31::Zr, v)
            }
            // scvtf, ucvtf: from an integer
            (0, 2) | (0, 3) => {
                let x = cpu.x(rn, R31::Zr)?;
                let signed = opcode == 2;
                if double {
                    let v = match (signed, wide) {
                        (true, true) => x as i64 as f64,
                        (true, false) => x as i32 as f64,
                        (false, true) => x as f64,
                        (false, false) => x as u32 as f64,
                    };
                    cpu.set_d(rd, v)
                } else {
                    let v = match (signed, wide) {
                        (true, true) => x as i64 as f32,
                        (true, false) => x as i32 as f32,
                        (false, true) => x as f32,
                        (false, false) => x as u32 as f32,
                    };
                    cpu.set_s(rd, v)
                }
            }
            // fmov between a general register and a floating-point one
            (0, 6) => {
                let v = cpu.v(rn)? as u64;
                cpu.set_x(rd, R31::Zr, if wide { v } else { v as u32 as u64 })
            }
            (0, 7) => {
                let x = cpu.x(rn, R31::Zr)?;
                cpu.set_v(rd, (if wide { x } else { x as u32 as u64 }) as u128)
            }
            _ => None,
        };
    }
    // One source: fmov, fabs, fneg, fsqrt, fcvt, frint*
    if w & 0x5F20_7C00 == 0x1E20_4000 {
        let opcode = fld(w, 15, 6);
        let a = get(cpu, rn)?;
        return match opcode {
            0 => {
                // A move keeps the bits, also those of a NaN.
                let bits = cpu.v(rn)? as u64;
                cpu.set_v(rd, (if double { bits } else { bits as u32 as u64 }) as u128)
            }
            1 | 2 => {
                let bits = cpu.v(rn)? as u64;
                let sign = if double { 1u64 << 63 } else { 1 << 31 };
                let bits = if opcode == 1 {
                    bits & !sign
                } else {
                    bits ^ sign
                };
                cpu.set_v(rd, (if double { bits } else { bits as u32 as u64 }) as u128)
            }
            3 => {
                if double {
                    put(cpu, rd, sqrt(a))
                } else {
                    // The double root of a single, rounded once more, is
                    // the correctly rounded single root.
                    put(cpu, rd, sqrt(a))
                }
            }
            // fcvt to the other precision
            4 => cpu.set_s(rd, a as f32),
            5 => cpu.set_d(rd, a),
            // frintn, frintp, frintm, frintz, frinta
            8 => put(cpu, rd, round(a, 0)),
            9 => put(cpu, rd, round(a, 1)),
            10 => put(cpu, rd, round(a, 2)),
            11 => put(cpu, rd, round(a, 3)),
            12 => put(cpu, rd, round(a, 4)),
            // frintx, frinti: as the machine is set to round, which is
            // to the nearest
            14 | 15 => put(cpu, rd, round(a, 0)),
            _ => None,
        };
    }
    // Two sources: fmul, fdiv, fadd, fsub, fmax, fmin, fnmul
    if w & 0x5F20_0C00 == 0x1E20_0800 {
        let v = arith(cpu, fld(w, 12, 4), rn, rm)?;
        return put(cpu, rd, v);
    }
    // Three sources: fmadd, fmsub, fnmadd, fnmsub. The product is not
    // rounded before the sum.
    if w & 0x5F00_0000 == 0x1F00_0000 {
        let ra = fld(w, 10, 5);
        let (n, m, a) = (get(cpu, rn)?, get(cpu, rm)?, get(cpu, ra)?);
        let v = match (fld(w, 21, 1), fld(w, 15, 1)) {
            (0, 0) => fma(n, m, a, !double),
            (0, 1) => fma(-n, m, a, !double),
            (1, 0) => fma(-n, m, -a, !double),
            _ => fma(n, m, -a, !double),
        };
        return put(cpu, rd, v);
    }
    // fcmp, fcmpe: with a register or with zero
    if w & 0x5F20_3C07 == 0x1E20_2000 {
        let a = get(cpu, rn)?;
        let b = if fld(w, 3, 1) == 1 {
            0.0
        } else {
            get(cpu, rm)?
        };
        return cpu.set_flags(compare(a, b));
    }
    // fccmp, fccmpe
    if w & 0x5F20_0C00 == 0x1E20_0400 {
        let nzcv = if holds(fld(w, 12, 4), cpu.flags()?) {
            compare(get(cpu, rn)?, get(cpu, rm)?)
        } else {
            fld(w, 0, 4)
        };
        return cpu.set_flags(nzcv);
    }
    // fcsel
    if w & 0x5F20_0C00 == 0x1E20_0C00 {
        let from = if holds(fld(w, 12, 4), cpu.flags()?) {
            rn
        } else {
            rm
        };
        let bits = cpu.v(from)? as u64;
        return cpu.set_v(rd, (if double { bits } else { bits as u32 as u64 }) as u128);
    }
    None
}

/// A SIMD register as its 16 bytes, lowest first.
type V = [u8; 16];

/// Lane `i` of `v`, for lanes of `size` bytes.
fn lane(v: &V, size: usize, i: usize) -> u64 {
    let mut b = [0u8; 8];
    b[..size].copy_from_slice(&v[i * size..(i + 1) * size]);
    u64::from_le_bytes(b)
}

fn set_lane(v: &mut V, size: usize, i: usize, x: u64) {
    v[i * size..(i + 1) * size].copy_from_slice(&x.to_le_bytes()[..size]);
}

/// All ones in a lane of `size` bytes.
fn ones(size: usize) -> u64 {
    if size == 8 {
        u64::MAX
    } else {
        (1 << (8 * size)) - 1
    }
}

/// The value of a lane of `size` bytes as a signed number.
fn signed(x: u64, size: usize) -> i64 {
    let shift = 64 - 8 * size as u32;
    ((x << shift) as i64) >> shift
}

impl<H: Host> Cpu<'_, H> {
    fn vec(&self, r: u32) -> Option<V> {
        Some(self.v(r)?.to_le_bytes())
    }

    /// Write the low `bytes` bytes of `v` (8 or 16); the rest of the
    /// register becomes zero.
    fn set_vec(&mut self, r: u32, mut v: V, bytes: usize) -> Option<()> {
        v[bytes..].fill(0);
        self.set_v(r, u128::from_le_bytes(v))
    }
}

/// Is the single or double with the bits `x` not a number?
fn is_nan(x: u64, double: bool) -> bool {
    if double {
        f64::from_bits(x).is_nan()
    } else {
        f32::from_bits(x as u32).is_nan()
    }
}

/// The bit that says of something that is not a number that it is a quiet
/// one.
fn quiet(double: bool) -> u64 {
    if double { 1 << 51 } else { 1 << 22 }
}

/// What the machine gives for two operands of which one is not a number:
/// the first signalling one, made quiet, or else the first quiet one.
/// `None` if both are numbers.
fn nan_of(a: u64, b: u64, double: bool) -> Option<u64> {
    let q = quiet(double);
    let (na, nb) = (is_nan(a, double), is_nan(b, double));
    if na && a & q == 0 {
        Some(a | q)
    } else if nb && b & q == 0 {
        Some(b | q)
    } else if na {
        Some(a)
    } else if nb {
        Some(b)
    } else {
        None
    }
}

/// A lane as a double. A single is one exactly.
fn wide(x: u64, double: bool) -> f64 {
    if double {
        f64::from_bits(x)
    } else {
        f64::from(f32::from_bits(x as u32))
    }
}

/// A double as a lane: as it is, or as the single nearest to it.
fn narrow(v: f64, double: bool) -> u64 {
    if double {
        v.to_bits()
    } else {
        (v as f32).to_bits() as u64
    }
}

/// The sign of a lane.
fn sign(double: bool) -> u64 {
    if double { 1 << 63 } else { 1 << 31 }
}

/// Floating-point operations on two lanes that hold singles or doubles.
#[derive(Clone, Copy, PartialEq)]
enum Float {
    Add,
    Sub,
    Mul,
    Div,
    Max,
    Min,
    MaxNumber,
    MinNumber,
    Difference,
    MulExtended,
    Equal,
    AtLeast,
    Greater,
    AbsoluteAtLeast,
    AbsoluteGreater,
}

/// One such operation on the lanes `a` and `b`.
fn float(op: Float, a: u64, b: u64, double: bool) -> u64 {
    // The arithmetic is the machine's own, in the lane's precision: so
    // are its rounding and what it makes of operands that are no numbers.
    let arith = |d: fn(f64, f64) -> f64, s: fn(f32, f32) -> f32| -> u64 {
        if double {
            d(f64::from_bits(a), f64::from_bits(b)).to_bits()
        } else {
            s(f32::from_bits(a as u32), f32::from_bits(b as u32)).to_bits() as u64
        }
    };
    let (x, y) = (wide(a, double), wide(b, double));
    let all = if double { u64::MAX } else { 0xFFFF_FFFF };
    let mask = |holds: bool| if holds { all } else { 0 };
    match op {
        Float::Add => arith(|x, y| x + y, |x, y| x + y),
        Float::Sub => arith(|x, y| x - y, |x, y| x - y),
        Float::Mul => arith(|x, y| x * y, |x, y| x * y),
        Float::Div => arith(|x, y| x / y, |x, y| x / y),
        Float::Difference => arith(|x, y| x - y, |x, y| x - y) & !sign(double),
        Float::MulExtended => {
            if (x == 0.0 && y.is_infinite()) || (x.is_infinite() && y == 0.0) {
                narrow(2.0, double) | ((a ^ b) & sign(double))
            } else {
                arith(|x, y| x * y, |x, y| x * y)
            }
        }
        Float::Max | Float::Min | Float::MaxNumber | Float::MinNumber => {
            let q = quiet(double);
            let number = matches!(op, Float::MaxNumber | Float::MinNumber);
            // A quiet one that is no number gives way to a number.
            if number && is_nan(a, double) && a & q != 0 && !is_nan(b, double) {
                b
            } else if number && is_nan(b, double) && b & q != 0 && !is_nan(a, double) {
                a
            } else if let Some(n) = nan_of(a, b, double) {
                n
            } else if matches!(op, Float::Max | Float::MaxNumber) {
                narrow(max(x, y), double)
            } else {
                narrow(min(x, y), double)
            }
        }
        Float::Equal => mask(x == y),
        Float::AtLeast => mask(x >= y),
        Float::Greater => mask(x > y),
        Float::AbsoluteAtLeast => mask(x.abs() >= y.abs()),
        Float::AbsoluteGreater => mask(x.abs() > y.abs()),
    }
}

/// `c + a * b` on lanes, with one rounding. Of operands that are no
/// numbers the machine takes the first signalling one, made quiet, and
/// else the first quiet one, in the order `c`, `a`, `b`; but zero times
/// infinity with a quiet `c` gives the machine's own one.
fn float_fused(a: u64, b: u64, c: u64, double: bool) -> u64 {
    let q = quiet(double);
    let nan = |x: u64| is_nan(x, double);
    let signals = |x: u64| nan(x) && x & q == 0;
    let (x, y) = (wide(a, double), wide(b, double));
    let no_product = (x == 0.0 && y.is_infinite()) || (x.is_infinite() && y == 0.0);
    if signals(c) {
        c | q
    } else if signals(a) {
        a | q
    } else if signals(b) {
        b | q
    } else if nan(c) {
        if no_product {
            if double { 0x7FF8 << 48 } else { 0x7FC0 << 16 }
        } else {
            c
        }
    } else if nan(a) {
        a
    } else if nan(b) {
        b
    } else {
        narrow(fma(x, y, wide(c, double), !double), double)
    }
}

/// SIMD instructions that work on singles and doubles in the lanes of
/// registers, and their forms for the lowest lane alone. `None` for one
/// this does not know.
fn float_vector<H: Host>(cpu: &mut Cpu<H>, w: u32) -> Option<()> {
    let (rd, rn, rm) = (fld(w, 0, 5), fld(w, 5, 5), fld(w, 16, 5));
    let bytes = if fld(w, 30, 1) == 1 { 16 } else { 8 };
    let u = fld(w, 29, 1) == 1;
    let scalar = fld(w, 28, 1) == 1;
    let double = fld(w, 22, 1) == 1;
    let size = if double { 8 } else { 4 };
    // How many lanes: one in the scalar forms, which have bit 30 set too.
    let lanes = if scalar { 1 } else { bytes / size };
    let done = |cpu: &mut Cpu<H>, r: [u8; 16]| -> Option<()> {
        if scalar {
            cpu.set_vec(rd, r, size)
        } else {
            cpu.set_vec(rd, r, bytes)
        }
    };
    // Three registers, lane by lane: 0 Q U 0 1110 a sz 1 Rm opcode 1 Rn Rd
    // with an opcode from 11000 on, and with bit 28 for the lowest lane
    // alone.
    if w & 0x8F20_C400 == 0x0E20_C400 && (!scalar || fld(w, 30, 1) == 1) {
        if !scalar && lanes == 1 {
            return None;
        }
        let (a, b, d) = (cpu.vec(rn)?, cpu.vec(rm)?, cpu.vec(rd)?);
        let second = fld(w, 23, 1) == 1;
        let opcode = fld(w, 11, 5);
        // Pairs of neighbours, of the first register and then of the
        // second: faddp, fmaxp, fminp, fmaxnmp, fminnmp.
        let pairs = match (u, second, opcode) {
            (true, false, 0b11010) => Some(Float::Add),
            (true, false, 0b11110) => Some(Float::Max),
            (true, true, 0b11110) => Some(Float::Min),
            (true, false, 0b11000) => Some(Float::MaxNumber),
            (true, true, 0b11000) => Some(Float::MinNumber),
            _ => None,
        };
        let mut r = [0u8; 16];
        if let Some(op) = pairs {
            if scalar {
                return None;
            }
            for i in 0..lanes {
                let from = if i < lanes / 2 { &a } else { &b };
                let j = 2 * (i % (lanes / 2));
                let v = float(op, lane(from, size, j), lane(from, size, j + 1), double);
                set_lane(&mut r, size, i, v);
            }
            return done(cpu, r);
        }
        let op = match (u, second, opcode) {
            (false, false, 0b11000) => Float::MaxNumber,
            (false, true, 0b11000) => Float::MinNumber,
            (false, false, 0b11010) => Float::Add,
            (false, true, 0b11010) => Float::Sub,
            (false, false, 0b11011) => Float::MulExtended,
            (false, false, 0b11100) => Float::Equal,
            (false, false, 0b11110) => Float::Max,
            (false, true, 0b11110) => Float::Min,
            (true, false, 0b11011) => Float::Mul,
            (true, false, 0b11100) => Float::AtLeast,
            (true, false, 0b11101) => Float::AbsoluteAtLeast,
            (true, false, 0b11111) => Float::Div,
            (true, true, 0b11010) => Float::Difference,
            (true, true, 0b11100) => Float::Greater,
            (true, true, 0b11101) => Float::AbsoluteGreater,
            // fmla, fmls: the product is not rounded before the sum.
            (false, _, 0b11001) => {
                if scalar {
                    return None;
                }
                for i in 0..lanes {
                    let (x, y) = (lane(&a, size, i), lane(&b, size, i));
                    let x = if second { x ^ sign(double) } else { x };
                    set_lane(
                        &mut r,
                        size,
                        i,
                        float_fused(x, y, lane(&d, size, i), double),
                    );
                }
                return done(cpu, r);
            }
            _ => return None,
        };
        // Of these the machine has for one lane alone only fmulx, the
        // comparisons and fabd.
        if scalar
            && !matches!(
                op,
                Float::MulExtended
                    | Float::Equal
                    | Float::AtLeast
                    | Float::Greater
                    | Float::AbsoluteAtLeast
                    | Float::AbsoluteGreater
                    | Float::Difference
            )
        {
            return None;
        }
        for i in 0..lanes {
            let v = float(op, lane(&a, size, i), lane(&b, size, i), double);
            set_lane(&mut r, size, i, v);
        }
        return done(cpu, r);
    }
    // One source, lane by lane: 0 Q U 0 1110 a sz 10000 opcode 10 Rn Rd,
    // and with bit 28 for the lowest lane alone.
    if w & 0x8F3E_0C00 == 0x0E20_0800 && (!scalar || fld(w, 30, 1) == 1) {
        let second = fld(w, 23, 1) == 1;
        let opcode = fld(w, 12, 5);
        let a = cpu.vec(rn)?;
        let mut r = [0u8; 16];
        // fcvtn, fcvtn2: doubles to singles, into the lower half of the
        // register or into the upper half, which leaves the lower one.
        // fcvtl, fcvtl2: singles of the lower or the upper half to doubles.
        if !u && !second && !scalar && matches!(opcode, 0b10110 | 0b10111) {
            if !double {
                return None;
            }
            let upper = bytes == 16;
            if opcode == 0b10110 {
                if upper {
                    r = cpu.vec(rd)?;
                    r[8..].fill(0);
                }
                for i in 0..2 {
                    let v = f64::from_bits(lane(&a, 8, i)) as f32;
                    set_lane(&mut r, 4, i + if upper { 2 } else { 0 }, v.to_bits() as u64);
                }
            } else {
                for i in 0..2 {
                    let x = lane(&a, 4, i + if upper { 2 } else { 0 }) as u32;
                    set_lane(&mut r, 8, i, f64::from(f32::from_bits(x)).to_bits());
                }
            }
            return cpu.set_v(rd, u128::from_le_bytes(r));
        }
        if !scalar && lanes == 1 {
            return None;
        }
        // To an integer in the lane: how to round, and whether the
        // integer has no sign. The forms that round towards zero are
        // done with the conversions above.
        let to_integer = match (second, opcode) {
            (false, 0b11010) => Some(0),
            (false, 0b11011) => Some(2),
            (false, 0b11100) => Some(4),
            (true, 0b11010) => Some(1),
            _ => None,
        };
        // To a whole number that stays a floating-point number: frintn,
        // frintm, frintp, frintz, frinta, and frintx and frinti, which
        // round as the machine is set to: to the nearest.
        let to_whole = match (u, second, opcode) {
            (false, false, 0b11000) => Some(0),
            (false, false, 0b11001) => Some(2),
            (false, true, 0b11000) => Some(1),
            (false, true, 0b11001) => Some(3),
            (true, false, 0b11000) => Some(4),
            (true, false, 0b11001) | (true, true, 0b11001) => Some(0),
            _ => None,
        };
        for i in 0..lanes {
            let x = lane(&a, size, i);
            let f = wide(x, double);
            let all = if double { u64::MAX } else { 0xFFFF_FFFF };
            let mask = |holds: bool| if holds { all } else { 0 };
            let v = if let Some(mode) = to_integer {
                to_int(f, mode, u, double)
            } else if let Some(mode) = to_whole {
                if scalar {
                    return None;
                }
                narrow(round(f, mode), double)
            } else {
                match (u, second, opcode) {
                    (false, true, 0b01100) => mask(f > 0.0),
                    (false, true, 0b01101) => mask(f == 0.0),
                    (false, true, 0b01110) => mask(f < 0.0),
                    (true, true, 0b01100) => mask(f >= 0.0),
                    (true, true, 0b01101) => mask(f <= 0.0),
                    // fabs, fneg, fsqrt: on whole registers only
                    (false, true, 0b01111) if !scalar => x & !sign(double),
                    (true, true, 0b01111) if !scalar => x ^ sign(double),
                    (true, true, 0b11111) if !scalar => {
                        if is_nan(x, double) {
                            x | quiet(double)
                        } else {
                            narrow(sqrt(f), double)
                        }
                    }
                    _ => return None,
                }
            };
            set_lane(&mut r, size, i, v);
        }
        return done(cpu, r);
    }
    // With one lane of the second source for all lanes of the first:
    // fmul, fmulx, fmla, fmls. 0 Q U 0 1111 1 sz L M Rm opcode H 0 Rn Rd,
    // and with bit 28 for the lowest lane alone.
    if w & 0x8F80_0400 == 0x0F80_0000 && (!scalar || fld(w, 30, 1) == 1) {
        let opcode = fld(w, 12, 4);
        let (l, h) = (fld(w, 21, 1), fld(w, 11, 1));
        let fused = match (u, opcode) {
            (false, 0b0001) => Some(false),
            (false, 0b0101) => Some(true),
            (false, 0b1001) | (true, 0b1001) => None,
            // Not one of these: for the rest of the emulator.
            _ => return None,
        };
        let index = if double {
            if l != 0 {
                return None;
            }
            h as usize
        } else {
            (h << 1 | l) as usize
        };
        if !scalar && lanes == 1 {
            return None;
        }
        let (a, b, d) = (cpu.vec(rn)?, cpu.vec(rm)?, cpu.vec(rd)?);
        let y = lane(&b, size, index);
        let mut r = [0u8; 16];
        for i in 0..lanes {
            let x = lane(&a, size, i);
            let v = match fused {
                Some(negated) => {
                    let x = if negated { x ^ sign(double) } else { x };
                    float_fused(x, y, lane(&d, size, i), double)
                }
                None if u => float(Float::MulExtended, x, y, double),
                None => float(Float::Mul, x, y, double),
            };
            set_lane(&mut r, size, i, v);
        }
        return done(cpu, r);
    }
    // The two lanes of a register into one number: faddp, fmaxp, fminp,
    // fmaxnmp, fminnmp. 01 1 11110 a sz 11000 opcode 10 Rn Rd
    if w & 0xFF3E_0C00 == 0x7E30_0800 {
        let op = match (fld(w, 23, 1) == 1, fld(w, 12, 5)) {
            (false, 0b01101) => Float::Add,
            (false, 0b01111) => Float::Max,
            (true, 0b01111) => Float::Min,
            (false, 0b01100) => Float::MaxNumber,
            (true, 0b01100) => Float::MinNumber,
            _ => return None,
        };
        let a = cpu.vec(rn)?;
        let mut r = [0u8; 16];
        set_lane(
            &mut r,
            size,
            0,
            float(op, lane(&a, size, 0), lane(&a, size, 1), double),
        );
        return cpu.set_vec(rd, r, size);
    }
    None
}

/// SIMD instructions on whole registers. `None` for one this does not know.
fn vector<H: Host>(cpu: &mut Cpu<H>, w: u32) -> Option<()> {
    if let Some(()) = float_vector(cpu, w) {
        return Some(());
    }
    let (rd, rn, rm) = (fld(w, 0, 5), fld(w, 5, 5), fld(w, 16, 5));
    // The register's width in bytes, and whether the instruction is the
    // unsigned one of a pair.
    let bytes = if fld(w, 30, 1) == 1 { 16 } else { 8 };
    let u = fld(w, 29, 1) == 1;

    // Integer multiplications with one lane of the second source for all
    // lanes of the first: mul, mla, mls, and the long ones smull, umull,
    // smlal, umlal, smlsl, umlsl (the upper half of the first source if
    // Q is 1). 0 Q U 01111 size L M Rm opcode H 0 Rn Rd, lanes of 16 or
    // 32 bits.
    if w & 0x9F00_0400 == 0x0F00_0000 && matches!(fld(w, 22, 2), 1 | 2) {
        let opcode = fld(w, 12, 4);
        // (long, accumulate: +1 adds, -1 subtracts, 0 neither)
        let what = match (u, opcode) {
            (false, 0b1000) => Some((false, 0)),
            (true, 0b0000) => Some((false, 1)),
            (true, 0b0100) => Some((false, -1)),
            (_, 0b1010) => Some((true, 0)),
            (_, 0b0010) => Some((true, 1)),
            (_, 0b0110) => Some((true, -1)),
            _ => None,
        };
        if let Some((long, acc)) = what {
            let half = fld(w, 22, 2) == 1;
            let size = if half { 2 } else { 4 };
            let (l, m, h) = (fld(w, 21, 1), fld(w, 20, 1), fld(w, 11, 1));
            let (index, rm) = if half {
                ((h << 2 | l << 1 | m) as usize, fld(w, 16, 4))
            } else {
                ((h << 1 | l) as usize, m << 4 | fld(w, 16, 4))
            };
            let (a, b, d) = (cpu.vec(rn)?, cpu.vec(rm)?, cpu.vec(rd)?);
            let bits = 8 * size as u32;
            // A lane as a number: signed for the signed long forms.
            let value = |x: u64| -> i128 {
                if long && !u {
                    ((x << (64 - bits)) as i64 >> (64 - bits)) as i128
                } else {
                    x as i128
                }
            };
            let y = value(lane(&b, size, index));
            let mut r = [0u8; 16];
            if long {
                // Four or two lanes of twice the size, from the lower or the
                // upper half of the first source.
                let (wide, first) = (2 * size, if bytes == 16 { 16 / size / 2 } else { 0 });
                for i in 0..8 / size {
                    let p = value(lane(&a, size, first + i)) * y;
                    let old = lane(&d, wide, i) as i128;
                    let v = match acc {
                        1 => old + p,
                        -1 => old - p,
                        _ => p,
                    };
                    set_lane(&mut r, wide, i, v as u64);
                }
                return cpu.set_vec(rd, r, 16);
            }
            for i in 0..bytes / size {
                let p = (lane(&a, size, i) as i128).wrapping_mul(y);
                let old = lane(&d, size, i) as i128;
                let v = match acc {
                    1 => old + p,
                    -1 => old - p,
                    _ => p,
                };
                set_lane(&mut r, size, i, v as u64);
            }
            return cpu.set_vec(rd, r, bytes);
        }
    }

    // fcvtzs, fcvtzu, scvtf, ucvtf with the integer in a vector register
    // too: lane by lane, or the lowest lane alone in the scalar forms.
    // Lanes of 32 or 64 bits.
    let to_integer = w & 0x8FBF_FC00 == 0x0EA1_B800;
    let to_float = w & 0x8FBF_FC00 == 0x0E21_D800;
    if to_integer || to_float {
        let scalar = fld(w, 28, 1) == 1;
        let size = if fld(w, 22, 1) == 1 { 8 } else { 4 };
        let lanes = if scalar { 1 } else { bytes / size };
        if !scalar && lanes == 1 {
            return None;
        }
        let a = cpu.vec(rn)?;
        let mut r = [0u8; 16];
        for i in 0..lanes {
            let x = lane(&a, size, i);
            let v = match (to_integer, size, u) {
                // Towards zero, and the nearest end of the range for a
                // number outside it; not a number gives 0.
                (true, 8, false) => f64::from_bits(x) as i64 as u64,
                (true, 8, true) => f64::from_bits(x) as u64,
                (true, _, false) => f32::from_bits(x as u32) as i32 as u32 as u64,
                (true, _, true) => f32::from_bits(x as u32) as u32 as u64,
                (false, 8, false) => (x as i64 as f64).to_bits(),
                (false, 8, true) => (x as f64).to_bits(),
                (false, _, false) => (x as u32 as i32 as f32).to_bits() as u64,
                (false, _, true) => (x as u32 as f32).to_bits() as u64,
            };
            set_lane(&mut r, size, i, v);
        }
        return cpu.set_v(rd, u128::from_le_bytes(r));
    }
    // Three registers, lane by lane: add, sub, cmeq, cmtst, cmhi, cmhs,
    // cmgt, cmge, addp, and the minimum and maximum of each pair.
    if w & 0x9F20_0400 == 0x0E20_0400 {
        let size = 1usize << fld(w, 22, 2);
        let lanes = bytes / size;
        let (a, b) = (cpu.vec(rn)?, cpu.vec(rm)?);
        let mut r = [0u8; 16];
        let opcode = fld(w, 11, 5);
        if opcode == 0b00011 && u {
            // bsl, bit, bif: bits of the first source or of another
            // register, as a third one says. Bit by bit, whatever the
            // lanes.
            let d = cpu.vec(rd)?;
            for i in 0..bytes {
                r[i] = match fld(w, 22, 2) {
                    1 => (d[i] & a[i]) | (!d[i] & b[i]),
                    2 => (d[i] & !b[i]) | (a[i] & b[i]),
                    3 => (d[i] & b[i]) | (a[i] & !b[i]),
                    _ => return None,
                };
            }
            return cpu.set_vec(rd, r, bytes);
        }
        if matches!(opcode, 0b10100 | 0b10101) || (opcode == 0b10111 && !u) {
            // addp, and the maximum and minimum of neighbours: of the
            // first register, then of the second.
            if size == 8 && opcode != 0b10111 {
                return None;
            }
            for i in 0..lanes {
                let from = if i < lanes / 2 { &a } else { &b };
                let j = 2 * (i % (lanes / 2));
                let (x, y) = (lane(from, size, j), lane(from, size, j + 1));
                let (sx, sy) = (signed(x, size), signed(y, size));
                let v = match (opcode, u) {
                    (0b10100, false) => sx.max(sy) as u64,
                    (0b10100, true) => x.max(y),
                    (0b10101, false) => sx.min(sy) as u64,
                    (0b10101, true) => x.min(y),
                    _ => x.wrapping_add(y),
                };
                set_lane(&mut r, size, i, v);
            }
            return cpu.set_vec(rd, r, bytes);
        }
        for i in 0..lanes {
            let (x, y) = (lane(&a, size, i), lane(&b, size, i));
            let (sx, sy) = (signed(x, size), signed(y, size));
            let all = |c: bool| if c { ones(size) } else { 0 };
            let v = match (opcode, u) {
                (0b10000, false) => x.wrapping_add(y),
                (0b10000, true) => x.wrapping_sub(y),
                (0b10001, false) => all(x & y != 0),
                (0b10001, true) => all(x == y),
                (0b00110, false) => all(sx > sy),
                (0b00110, true) => all(x > y),
                (0b00111, false) => all(sx >= sy),
                (0b00111, true) => all(x >= y),
                (0b01100, false) => sx.max(sy) as u64,
                (0b01100, true) => x.max(y),
                (0b01101, false) => sx.min(sy) as u64,
                (0b01101, true) => x.min(y),
                (0b10011, false) if size < 8 => x.wrapping_mul(y),
                // sshl, ushl: to the left by the low byte of the other
                // lane, or to the right if that is negative.
                (0b01000, _) => {
                    let by = y as u8 as i8 as i32;
                    let bits = 8 * size as i32;
                    if by >= bits {
                        0
                    } else if by >= 0 {
                        x << by
                    } else if u {
                        if -by >= bits { 0 } else { x >> -by }
                    } else {
                        (sx >> (-by).min(63)) as u64
                    }
                }
                _ => return None,
            };
            set_lane(&mut r, size, i, v);
        }
        return cpu.set_vec(rd, r, bytes);
    }
    // One 64-bit lane against zero, and abs and neg of it: cmgt, cmge,
    // cmeq, cmle, cmlt, abs, neg dd, dn
    if w & 0xDF3E_0C00 == 0x5E20_0800 && fld(w, 22, 2) == 3 {
        let x = cpu.v(rn)? as u64;
        let sx = x as i64;
        let all = |c: bool| if c { u64::MAX } else { 0 };
        let v = match (fld(w, 12, 5), u) {
            (0b01000, false) => all(sx > 0),
            (0b01000, true) => all(sx >= 0),
            (0b01001, false) => all(x == 0),
            (0b01001, true) => all(sx <= 0),
            (0b01010, false) => all(sx < 0),
            (0b01011, false) => sx.wrapping_abs() as u64,
            (0b01011, true) => sx.wrapping_neg() as u64,
            _ => return None,
        };
        return cpu.set_v(rd, v as u128);
    }
    // Two 64-bit lanes compared: cmgt, cmhi, cmge, cmhs, cmtst, cmeq dd,
    // dn, dm
    if w & 0xDF20_0400 == 0x5E20_0400
        && fld(w, 22, 2) == 3
        && matches!(fld(w, 11, 5), 0b00110 | 0b00111 | 0b10001)
    {
        let (x, y) = (cpu.v(rn)? as u64, cpu.v(rm)? as u64);
        let holds = match (fld(w, 11, 5), u) {
            (0b00110, false) => (x as i64) > (y as i64),
            (0b00110, true) => x > y,
            (0b00111, false) => (x as i64) >= (y as i64),
            (0b00111, true) => x >= y,
            (_, false) => x & y != 0,
            (_, true) => x == y,
        };
        return cpu.set_v(rd, if holds { u64::MAX as u128 } else { 0 });
    }
    // The same on one 64-bit lane: add, sub dd, dn, dm
    if w & 0xDF20_FC00 == 0x5E20_8400 && fld(w, 22, 2) == 3 {
        let (x, y) = (cpu.v(rn)? as u64, cpu.v(rm)? as u64);
        let v = if u {
            x.wrapping_sub(y)
        } else {
            x.wrapping_add(y)
        };
        return cpu.set_v(rd, v as u128);
    }
    // shll, shll2: each lane of the lower or the upper half, twice as
    // wide and shifted up by its own width
    if w & 0xBF3F_FC00 == 0x2E21_3800 {
        let size = 1usize << fld(w, 22, 2);
        if size == 8 {
            return None;
        }
        let a = cpu.vec(rn)?;
        let from = if bytes == 16 { 8 / size } else { 0 };
        let mut r = [0u8; 16];
        for i in 0..8 / size {
            set_lane(&mut r, 2 * size, i, lane(&a, size, from + i) << (8 * size));
        }
        return cpu.set_v(rd, u128::from_le_bytes(r));
    }
    // One source, lane by lane: cnt, not, rev16, rev32, rev64
    if w & 0x9F3E_0C00 == 0x0E20_0800 {
        let size = 1usize << fld(w, 22, 2);
        let a = cpu.vec(rn)?;
        let mut r = [0u8; 16];
        match (fld(w, 12, 5), u) {
            (0b00101, false) => {
                for i in 0..bytes {
                    r[i] = a[i].count_ones() as u8;
                }
            }
            (0b00101, true) => {
                for i in 0..bytes {
                    r[i] = !a[i];
                }
            }
            // Each lane against zero: cmgt, cmge, cmeq, cmle, cmlt. And
            // abs, neg, clz.
            (0b01000..=0b01011, _) | (0b00100, true) => {
                for i in 0..bytes / size {
                    let x = lane(&a, size, i);
                    let sx = signed(x, size);
                    let all = |c: bool| if c { ones(size) } else { 0 };
                    let v = match (fld(w, 12, 5), u) {
                        (0b01000, false) => all(sx > 0),
                        (0b01000, true) => all(sx >= 0),
                        (0b01001, false) => all(x == 0),
                        (0b01001, true) => all(sx <= 0),
                        (0b01010, false) => all(sx < 0),
                        (0b01011, false) => sx.wrapping_abs() as u64,
                        (0b01011, true) => sx.wrapping_neg() as u64,
                        (0b00100, true) => (x.leading_zeros() - (64 - 8 * size as u32)) as u64,
                        _ => return None,
                    };
                    set_lane(&mut r, size, i, v);
                }
            }
            // xtn, xtn2: each lane of twice the size without its upper
            // half, into the lower half of the register or the upper one.
            (0b10010, false) if size < 8 => {
                let upper = bytes == 16;
                if upper {
                    r[..8].copy_from_slice(&cpu.vec(rd)?[..8]);
                }
                for i in 0..8 / size {
                    let at = if upper { i + 8 / size } else { i };
                    set_lane(&mut r, size, at, lane(&a, 2 * size, i));
                }
                return cpu.set_v(rd, u128::from_le_bytes(r));
            }
            // Reverse the lanes inside each group of 2, 4 or 8 bytes.
            (0b00001, false) | (0b00000, true) | (0b00000, false) => {
                let group = match (fld(w, 12, 5), u) {
                    (0b00001, false) => 2,
                    (0b00000, true) => 4,
                    _ => 8,
                };
                if size >= group {
                    return None;
                }
                let per = group / size;
                for i in 0..bytes / size {
                    let j = i / per * per + (per - 1 - i % per);
                    set_lane(&mut r, size, i, lane(&a, size, j));
                }
            }
            _ => return None,
        }
        return cpu.set_vec(rd, r, bytes);
    }
    // All lanes into one number: uaddlv, saddlv, addv
    if w & 0x9F3E_0C00 == 0x0E30_0800 {
        let size = 1usize << fld(w, 22, 2);
        let a = cpu.vec(rn)?;
        let opcode = fld(w, 12, 5);
        if matches!(opcode, 0b01010 | 0b11010) {
            // umaxv, smaxv, uminv, sminv: the largest or the smallest lane
            let mut best = lane(&a, size, 0);
            for i in 1..bytes / size {
                let x = lane(&a, size, i);
                let (sx, sb) = (signed(x, size), signed(best, size));
                let better = match (opcode == 0b01010, u) {
                    (true, true) => x > best,
                    (true, false) => sx > sb,
                    (false, true) => x < best,
                    (false, false) => sx < sb,
                };
                if better {
                    best = x;
                }
            }
            return cpu.set_v(rd, best as u128);
        }
        let mut sum: u64 = 0;
        for i in 0..bytes / size {
            let x = lane(&a, size, i);
            sum = sum.wrapping_add(if opcode == 0b00011 && !u {
                signed(x, size) as u64
            } else {
                x
            });
        }
        let out = match opcode {
            0b00011 => 2 * size,
            0b11011 if !u => size,
            _ => return None,
        };
        return cpu.set_v(rd, (sum & ones(out)) as u128);
    }
    // scvtf, ucvtf, fcvtzs, fcvtzu with a number of fraction bits: an
    // integer taken as so many bits behind the point, lane by lane, or the
    // lowest lane alone with bit 28. Lanes of 32 or 64 bits.
    if w & 0x8F80_0400 == 0x0F00_0400 && matches!(fld(w, 11, 5), 0b11100 | 0b11111) {
        let scalar = fld(w, 28, 1) == 1;
        let (immh, to_float) = (fld(w, 19, 4), fld(w, 11, 5) == 0b11100);
        let size = match immh {
            8..=15 => 8,
            4..=7 => 4,
            _ => return None,
        };
        let fraction = 16 * size as i32 - fld(w, 16, 7) as i32;
        let lanes = if scalar { 1 } else { bytes / size };
        if scalar && fld(w, 30, 1) == 0 || !scalar && lanes == 1 {
            return None;
        }
        // Two to the power of the fraction bits, and one over it: both
        // are doubles exactly, and so is a product with either.
        let up = f64::from_bits(((1023 + fraction) as u64) << 52);
        let down = f64::from_bits(((1023 - fraction) as u64) << 52);
        let a = cpu.vec(rn)?;
        let mut r = [0u8; 16];
        for i in 0..lanes {
            let x = lane(&a, size, i);
            let v = match (to_float, size, u) {
                (true, 8, false) => (x as i64 as f64 * down).to_bits(),
                (true, 8, true) => (x as f64 * down).to_bits(),
                (true, _, false) => ((x as u32 as i32 as f32) * down as f32).to_bits() as u64,
                (true, _, true) => ((x as u32 as f32) * down as f32).to_bits() as u64,
                (false, 8, false) => (f64::from_bits(x) * up) as i64 as u64,
                (false, 8, true) => (f64::from_bits(x) * up) as u64,
                (false, _, false) => (f32::from_bits(x as u32) * up as f32) as i32 as u32 as u64,
                (false, _, true) => (f32::from_bits(x as u32) * up as f32) as u32 as u64,
            };
            set_lane(&mut r, size, i, v);
        }
        return if scalar {
            cpu.set_vec(rd, r, size)
        } else {
            cpu.set_vec(rd, r, bytes)
        };
    }
    // Shifts by a constant: shl, sli, sshr, ushr, sri. With bit 28, the
    // same for the lowest 64 bits alone.
    let alone = w & 0xDFC0_0400 == 0x5F40_0400;
    if (w & 0x9F80_0400 == 0x0F00_0400 && fld(w, 19, 4) != 0) || alone {
        let bytes = if alone { 8 } else { bytes };
        let immh = fld(w, 19, 4);
        let size = 1usize << (3 - immh.leading_zeros().saturating_sub(28));
        let bits = 8 * size as u32;
        let imm = fld(w, 16, 7);
        let (a, d) = (cpu.vec(rn)?, cpu.vec(rd)?);
        let mut r = [0u8; 16];
        let opcode = fld(w, 11, 5);
        let upper = bytes == 16;
        if opcode == 0b10000 && !u && size < 8 {
            // shrn, shrn2: each lane of twice the size, shifted right and
            // without its upper half, into the lower half of the register
            // or the upper one.
            let n = 2 * bits - imm;
            if upper {
                r[..8].copy_from_slice(&d[..8]);
            }
            for i in 0..8 / size {
                let at = if upper { i + 8 / size } else { i };
                set_lane(&mut r, size, at, lane(&a, 2 * size, i) >> n);
            }
            return cpu.set_v(rd, u128::from_le_bytes(r));
        }
        if opcode == 0b10100 && size < 8 {
            // sshll, ushll and their second forms: each lane of the lower
            // half or the upper one, at twice the size, shifted left.
            let n = imm - bits;
            for i in 0..8 / size {
                let x = lane(&a, size, if upper { i + 8 / size } else { i });
                let wide = if u { x } else { signed(x, size) as u64 };
                set_lane(&mut r, 2 * size, i, wide << n);
            }
            return cpu.set_v(rd, u128::from_le_bytes(r));
        }
        for i in 0..bytes / size {
            let (x, old) = (lane(&a, size, i), lane(&d, size, i));
            let v = match (opcode, u) {
                // To the left by `imm - bits`.
                (0b01010, _) => {
                    let n = imm - bits;
                    let shifted = (x << n) & ones(size);
                    if u {
                        shifted | (old & ((1 << n) - 1))
                    } else {
                        shifted
                    }
                }
                // To the right by `2 * bits - imm`, which is 1 to `bits`.
                (0b00000, _) | (0b01000, true) => {
                    let n = 2 * bits - imm;
                    let logical = if n == 64 { 0 } else { x >> n };
                    if opcode == 0b01000 {
                        // sri: the bits shifted in are those the
                        // destination had.
                        let kept = if n == 64 { 0 } else { ones(size) >> n };
                        logical | (old & !kept & ones(size))
                    } else if u {
                        logical
                    } else {
                        (signed(x, size) >> n.min(63)) as u64 & ones(size)
                    }
                }
                _ => return None,
            };
            set_lane(&mut r, size, i, v);
        }
        return cpu.set_vec(rd, r, bytes);
    }
    // tbl, tbx: bytes picked from a table of one to four registers
    if w & 0xBFE0_8C00 == 0x0E00_0000 {
        let len = fld(w, 13, 2) as usize + 1;
        let keep = fld(w, 12, 1) == 1;
        let mut table = [0u8; 64];
        for k in 0..len {
            table[16 * k..16 * k + 16].copy_from_slice(&cpu.vec((rn + k as u32) % 32)?);
        }
        let (index, old) = (cpu.vec(rm)?, cpu.vec(rd)?);
        let mut r = [0u8; 16];
        for i in 0..bytes {
            let j = index[i] as usize;
            r[i] = if j < 16 * len {
                table[j]
            } else if keep {
                old[i]
            } else {
                0
            };
        }
        return cpu.set_vec(rd, r, bytes);
    }
    // Three registers with lanes of two sizes: the long forms (addl, subl,
    // mull, mlal, mlsl, abdl, abal), the wide ones (addw, subw), and the
    // ones that keep the upper half of each result (addhn, subhn and
    // their rounding forms). The small lanes are those of the lower half
    // of a register, or of the upper half in the second forms.
    if w & 0x9F20_0C00 == 0x0E20_0000 && fld(w, 22, 2) < 3 {
        let size = 1usize << fld(w, 22, 2);
        let wide = 2 * size;
        let lanes = 8 / size;
        let opcode = fld(w, 12, 4);
        let upper = if bytes == 16 { lanes } else { 0 };
        let (a, b, d) = (cpu.vec(rn)?, cpu.vec(rm)?, cpu.vec(rd)?);
        // A small lane at the size of a large one.
        let widen = |x: u64| if u { x } else { signed(x, size) as u64 };
        let mut r = [0u8; 16];
        if matches!(opcode, 0b0100 | 0b0110) {
            // The upper halves go into the lower half of the register or
            // the upper one. `u` asks for rounding.
            if upper != 0 {
                r[..8].copy_from_slice(&d[..8]);
            }
            let round = if u { 1u64 << (8 * size - 1) } else { 0 };
            for i in 0..lanes {
                let (x, y) = (lane(&a, wide, i), lane(&b, wide, i));
                let v = if opcode == 0b0100 {
                    x.wrapping_add(y)
                } else {
                    x.wrapping_sub(y)
                };
                let v = (v.wrapping_add(round) & ones(wide)) >> (8 * size);
                set_lane(&mut r, size, i + upper, v);
            }
            return cpu.set_v(rd, u128::from_le_bytes(r));
        }
        for i in 0..lanes {
            let y = widen(lane(&b, size, i + upper));
            let v = match opcode {
                // The wide forms: a large lane and a small one.
                0b0001 => lane(&a, wide, i).wrapping_add(y),
                0b0011 => lane(&a, wide, i).wrapping_sub(y),
                _ => {
                    let x = widen(lane(&a, size, i + upper));
                    let old = lane(&d, wide, i);
                    let apart = if (x as i64) > (y as i64) {
                        x.wrapping_sub(y)
                    } else {
                        y.wrapping_sub(x)
                    };
                    match opcode {
                        0b0000 => x.wrapping_add(y),
                        0b0010 => x.wrapping_sub(y),
                        0b0101 => old.wrapping_add(apart),
                        0b0111 => apart,
                        0b1000 => old.wrapping_add(x.wrapping_mul(y)),
                        0b1010 => old.wrapping_sub(x.wrapping_mul(y)),
                        0b1100 => x.wrapping_mul(y),
                        _ => return None,
                    }
                }
            };
            set_lane(&mut r, wide, i, v);
        }
        return cpu.set_v(rd, u128::from_le_bytes(r));
    }
    // orr, bic vd, #imm: a constant, shifted, into or out of each lane of
    // 16 or 32 bits
    if w & 0x9FF8_0C00 == 0x0F00_0400 && fld(w, 12, 1) == 1 && fld(w, 12, 4) < 12 {
        let cmode = fld(w, 12, 4);
        let imm8 = (fld(w, 16, 3) << 5 | fld(w, 5, 5)) as u64;
        let (size, shift) = if cmode & 8 == 0 {
            (4, 8 * fld(w, 13, 2))
        } else {
            (2, 8 * fld(w, 13, 1))
        };
        let imm = imm8 << shift;
        let d = cpu.vec(rd)?;
        let mut r = [0u8; 16];
        for i in 0..bytes / size {
            let x = lane(&d, size, i);
            set_lane(&mut r, size, i, if u { x & !imm } else { x | imm });
        }
        return cpu.set_vec(rd, r, bytes);
    }
    // ext: bytes from the middle of two registers put end to end
    if w & 0xBFE0_8400 == 0x2E00_0000 {
        let at = fld(w, 11, 4) as usize;
        if at >= bytes {
            return None;
        }
        let (a, b) = (cpu.vec(rn)?, cpu.vec(rm)?);
        let mut r = [0u8; 16];
        for i in 0..bytes {
            r[i] = if at + i < bytes {
                a[at + i]
            } else {
                b[at + i - bytes]
            };
        }
        return cpu.set_vec(rd, r, bytes);
    }
    // uzp, trn, zip, first and second: lanes of two registers, mixed
    if w & 0xBF20_8C00 == 0x0E00_0800 && fld(w, 12, 2) != 0 {
        let size = 1usize << fld(w, 22, 2);
        let lanes = bytes / size;
        let (a, b) = (cpu.vec(rn)?, cpu.vec(rm)?);
        // Lane `j` of the two registers put end to end.
        let both = |j: usize| {
            if j < lanes {
                lane(&a, size, j)
            } else {
                lane(&b, size, j - lanes)
            }
        };
        let second = fld(w, 14, 1) as usize;
        let mut r = [0u8; 16];
        for i in 0..lanes {
            // The other register's lanes come behind this one's.
            let other = if i % 2 == 1 { lanes } else { 0 };
            let j = match fld(w, 12, 2) {
                // uzp: every other lane of the two put end to end.
                1 => 2 * i + second,
                // trn: every other lane of each, side by side.
                2 => (i & !1) + second + other,
                // zip: the lanes of one half of each, side by side.
                _ => i / 2 + second * lanes / 2 + other,
            };
            set_lane(&mut r, size, i, both(j));
        }
        return cpu.set_vec(rd, r, bytes);
    }
    // dup vd, vn.T[i], and its scalar form (mov): one lane in all lanes,
    // or alone
    if (w & 0xBFE0_FC00 == 0x0E00_0400 || w & 0xFFE0_FC00 == 0x5E00_0400) && fld(w, 16, 4) != 0 {
        let scale = fld(w, 16, 5).trailing_zeros();
        let size = 1usize << scale;
        let index = (fld(w, 16, 5) >> (scale + 1)) as usize;
        let x = lane(&cpu.vec(rn)?, size, index);
        if w & 0xFFE0_FC00 == 0x5E00_0400 {
            return cpu.set_v(rd, x as u128);
        }
        let mut r = [0u8; 16];
        for i in 0..bytes / size {
            set_lane(&mut r, size, i, x);
        }
        return cpu.set_vec(rd, r, bytes);
    }
    // ins vd.T[i], vn.T[j] (mov): one lane of a register into one of
    // another
    if w & 0xFFE0_8400 == 0x6E00_0400 && fld(w, 16, 4) != 0 {
        let scale = fld(w, 16, 5).trailing_zeros();
        let size = 1usize << scale;
        let to = (fld(w, 16, 5) >> (scale + 1)) as usize;
        let from = (fld(w, 11, 4) >> scale) as usize;
        let x = lane(&cpu.vec(rn)?, size, from);
        let mut r = cpu.vec(rd)?;
        set_lane(&mut r, size, to, x);
        return cpu.set_v(rd, u128::from_le_bytes(r));
    }
    // addp dd, vn.2d: the sum of the two halves
    if w & 0xFFFF_FC00 == 0x5EF1_B800 {
        let a = cpu.v(rn)?;
        return cpu.set_v(rd, (a as u64).wrapping_add((a >> 64) as u64) as u128);
    }
    None
}

/// SIMD loads and stores of whole registers, of one lane, and of one
/// element spread over all lanes. `None` for one this does not know, or
/// where the guest has no memory.
fn structure<H: Host>(cpu: &mut Cpu<H>, w: u32) -> Option<()> {
    let (rt, rn, rm) = (fld(w, 0, 5), fld(w, 5, 5), fld(w, 16, 5));
    let bytes = if fld(w, 30, 1) == 1 { 16 } else { 8 };
    let (post, is_load) = (fld(w, 23, 1) == 1, fld(w, 22, 1) == 1);
    if !post && rm != 0 && fld(w, 24, 1) == 0 {
        return None;
    }
    let base = cpu.x(rn, R31::Sp)?;
    let size = fld(w, 10, 2);
    let total: usize;
    if fld(w, 24, 1) == 0 {
        // ld1, st1 of one to four whole registers, and ld2 to ld4, st2 to
        // st4: two to four registers whose elements lie in turn in memory
        let (count, in_turn) = match fld(w, 12, 4) {
            0b0111 => (1, false),
            0b1010 => (2, false),
            0b0110 => (3, false),
            0b0010 => (4, false),
            0b1000 => (2, true),
            0b0100 => (3, true),
            0b0000 => (4, true),
            _ => return None,
        };
        if fld(w, 21, 1) != 0 {
            return None;
        }
        total = count as usize * bytes;
        // All of memory first, then the registers: where there is no
        // memory, no register has changed.
        let mut all = [0u8; 64];
        if is_load {
            cpu.load(base, &mut all[..total])?;
        }
        if in_turn {
            let esize = 1usize << size;
            if esize > bytes {
                return None;
            }
            let (count, per) = (count as usize, bytes / esize);
            let mut v = [[0u8; 16]; 4];
            if !is_load {
                for (k, reg) in v.iter_mut().enumerate().take(count) {
                    *reg = cpu.vec((rt + k as u32) % 32)?;
                }
            }
            for e in 0..per {
                for (k, reg) in v.iter_mut().enumerate().take(count) {
                    let (at, lane) = ((e * count + k) * esize, e * esize);
                    if is_load {
                        reg[lane..lane + esize].copy_from_slice(&all[at..at + esize]);
                    } else {
                        all[at..at + esize].copy_from_slice(&reg[lane..lane + esize]);
                    }
                }
            }
            if is_load {
                for (k, reg) in v.iter().enumerate().take(count) {
                    cpu.set_vec((rt + k as u32) % 32, *reg, bytes)?;
                }
            } else {
                cpu.store(base, &all[..total])?;
            }
        }
        for k in 0..if in_turn { 0 } else { count } {
            let (r, at) = ((rt + k) % 32, k as usize * bytes);
            if is_load {
                let mut v = [0u8; 16];
                v[..bytes].copy_from_slice(&all[at..at + bytes]);
                cpu.set_vec(r, v, bytes)?;
            } else {
                let v = cpu.vec(r)?;
                cpu.store(base.wrapping_add(at as u64), &v[..bytes])?;
            }
        }
    } else {
        let (replicate, opcode, s) = (fld(w, 21, 1), fld(w, 13, 3), fld(w, 12, 1));
        if opcode >= 0b110 {
            // ld1r to ld4r: one element for each register, in all lanes
            if !is_load || s != 0 {
                return None;
            }
            let count = 1 + 2 * (opcode - 0b110) + replicate;
            let esize = 1usize << size;
            total = count as usize * esize;
            let mut all = [0u8; 32];
            cpu.load(base, &mut all[..total])?;
            for k in 0..count as usize {
                let e = &all[k * esize..(k + 1) * esize];
                let mut v = [0u8; 16];
                for i in 0..bytes / esize {
                    v[i * esize..(i + 1) * esize].copy_from_slice(e);
                }
                cpu.set_vec((rt + k as u32) % 32, v, bytes)?;
            }
        } else {
            // ld1, st1 of one lane
            if replicate != 0 {
                return None;
            }
            let q = fld(w, 30, 1);
            let (esize, index) = match (opcode, size, s) {
                (0b000, _, _) => (1, q << 3 | s << 2 | size),
                (0b010, 0 | 2, _) => (2, q << 2 | s << 1 | size >> 1),
                (0b100, 0, _) => (4, q << 1 | s),
                (0b100, 1, 0) => (8, q),
                _ => return None,
            };
            let mut v = cpu.vec(rt)?;
            let at = index as usize * esize;
            if is_load {
                cpu.load(base, &mut v[at..at + esize])?;
                cpu.set_v(rt, u128::from_le_bytes(v))?;
            } else {
                let e = v;
                cpu.store(base, &e[at..at + esize])?;
            }
            total = esize;
        }
    }
    if post {
        let step = if rm == 31 {
            total as u64
        } else {
            cpu.x(rm, R31::Zr)?
        };
        cpu.set_x(rn, R31::Sp, base.wrapping_add(step))?;
    }
    Some(())
}

/// crc32b, crc32h, crc32w, crc32x and the four of crc32c: the checksum in
/// one general register, carried on over the lowest 1, 2, 4 or 8 bytes of
/// another. Bit by bit, lowest first, with the polynomial turned round.
fn checksum<H: Host>(cpu: &mut Cpu<H>, w: u32) -> Option<()> {
    let (rd, rn, rm) = (fld(w, 0, 5), fld(w, 5, 5), fld(w, 16, 5));
    let size = fld(w, 10, 2);
    if (fld(w, 31, 1) == 1) != (size == 3) {
        return None;
    }
    let polynomial: u32 = if fld(w, 12, 1) == 1 {
        0x82F6_3B78
    } else {
        0xEDB8_8320
    };
    let mut sum = cpu.x(rn, R31::Zr)? as u32;
    let data = cpu.x(rm, R31::Zr)?;
    for i in 0..1u32 << size {
        sum ^= (data >> (8 * i)) as u8 as u32;
        for _ in 0..8 {
            sum = if sum & 1 != 0 {
                sum >> 1 ^ polynomial
            } else {
                sum >> 1
            };
        }
    }
    cpu.set_x(rd, R31::Zr, sum as u64)
}

/// Is `w` one of the atomic instructions of ARMv8.1? `casp`; `cas`;
/// `ldadd`, `ldclr`, `ldeor`, `ldset`, the four of `ldsmax` and `swp`.
pub fn is_atomic(w: u32) -> bool {
    w & 0xBFA0_7C00 == 0x0820_7C00
        || w & 0x3FA0_7C00 == 0x08A0_7C00
        || (w & 0x3F20_0C00 == 0x3820_0000 && (fld(w, 15, 1) == 0 || fld(w, 12, 3) == 0))
}

/// The atomic instructions of ARMv8.1, in all sizes and orders. The
/// translator has the common ones itself; the rest come here: the pair
/// that is compared and swapped (`casp`), and the greater and the lesser
/// of two (`ldsmax`, `ldsmin`, `ldumax`, `ldumin`). The guest's threads
/// run one at a time and change turns only in the nucleus, so what is done
/// here in one go is atomic. No flags are touched.
fn atomic<H: Host>(cpu: &mut Cpu<H>, w: u32) -> Option<()> {
    let (rt, rn, rs) = (fld(w, 0, 5), fld(w, 5, 5), fld(w, 16, 5));
    let addr = cpu.x(rn, R31::Sp)?;
    let part = |bytes: &[u8]| {
        let mut all = [0u8; 8];
        all[..bytes.len()].copy_from_slice(bytes);
        u64::from_le_bytes(all)
    };
    // casp ws, w(s+1), wt, w(t+1), [xn]: if the two at [xn] are ws and
    // w(s+1), they become wt and w(t+1); ws and w(s+1) are what was there.
    if w & 0xBFA0_7C00 == 0x0820_7C00 {
        if rs % 2 == 1 || rt % 2 == 1 {
            return None;
        }
        let bytes = 4usize << fld(w, 30, 1);
        let mask = u64::MAX >> (64 - 8 * bytes);
        let mut was = [0u8; 16];
        cpu.load(addr, &mut was[..2 * bytes])?;
        let (low, high) = (part(&was[..bytes]), part(&was[bytes..2 * bytes]));
        if low == cpu.x(rs, R31::Zr)? & mask && high == cpu.x(rs + 1, R31::Zr)? & mask {
            let mut new = [0u8; 16];
            new[..bytes].copy_from_slice(&cpu.x(rt, R31::Zr)?.to_le_bytes()[..bytes]);
            new[bytes..2 * bytes].copy_from_slice(&cpu.x(rt + 1, R31::Zr)?.to_le_bytes()[..bytes]);
            cpu.store(addr, &new[..2 * bytes])?;
        }
        cpu.set_x(rs, R31::Zr, low)?;
        return cpu.set_x(rs + 1, R31::Zr, high);
    }
    let bytes = 1usize << fld(w, 30, 2);
    let mask = u64::MAX >> (64 - 8 * bytes);
    let mut was = [0u8; 8];
    cpu.load(addr, &mut was[..bytes])?;
    let was = part(&was[..bytes]);
    let with = cpu.x(rs, R31::Zr)? & mask;
    // cas ws, wt, [xn]: if [xn] is ws, it becomes wt; ws is what was
    // there.
    if w & 0x3FA0_7C00 == 0x08A0_7C00 {
        if was == with {
            cpu.store(addr, &cpu.x(rt, R31::Zr)?.to_le_bytes()[..bytes])?;
        }
        return cpu.set_x(rs, R31::Zr, was);
    }
    // The others: wt is what was at [xn], and [xn] is that with ws.
    let number = |x: u64| ((x << (64 - 8 * bytes)) as i64) >> (64 - 8 * bytes);
    let new = match (fld(w, 15, 1), fld(w, 12, 3)) {
        (0, 0) => was.wrapping_add(with),
        (0, 1) => was & !with,
        (0, 2) => was ^ with,
        (0, 3) => was | with,
        (0, 4) if number(was) >= number(with) => was,
        (0, 5) if number(was) <= number(with) => was,
        (0, 6) => was.max(with),
        (0, 7) => was.min(with),
        (0, 4 | 5) | (1, 0) => with,
        _ => return None,
    };
    cpu.store(addr, &(new & mask).to_le_bytes()[..bytes])?;
    cpu.set_x(rt, R31::Zr, was)
}

/// Is `w` one of the checksum instructions?
pub fn is_checksum(w: u32) -> bool {
    w & 0x7FE0_E000 == 0x1AC0_4000
}

/// Emulate the guest instruction `w` on the guest thread in the context
/// block.
pub fn emulate<H: Host>(gate: &mut Gate<H>, w: u32) -> Result<(), Trouble> {
    let mut cpu = Cpu { gate, fault: None };
    if is_checksum(w) {
        return checksum(&mut cpu, w).ok_or(Trouble::Unknown);
    }
    // Scalar floating point: 0 0 0 1 1 1 1 0 in bits 31 to 24, bit 30 free
    // for the conversions.
    let done = if is_atomic(w) {
        atomic(&mut cpu, w)
    } else if (w & 0x5F00_0000 == 0x1E00_0000 && fld(w, 21, 1) == 1)
        || w & 0x5F00_0000 == 0x1F00_0000
    {
        scalar(&mut cpu, w)
    } else if w & 0xBE00_0000 == 0x0C00_0000 {
        // SIMD loads and stores of structures.
        structure(&mut cpu, w)
    } else {
        vector(&mut cpu, w)
    };
    match (done, cpu.fault) {
        (Some(()), _) => Ok(()),
        (None, Some((addr, write))) => Err(Trouble::Fault { addr, write }),
        (None, None) => Err(Trouble::Unknown),
    }
}
