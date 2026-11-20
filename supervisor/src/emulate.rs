//! Emulates the guest's floating-point and SIMD instructions.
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

/// SIMD instructions on whole registers. `None` for one this does not know.
fn vector<H: Host>(cpu: &mut Cpu<H>, w: u32) -> Option<()> {
    let (rd, rn, rm) = (fld(w, 0, 5), fld(w, 5, 5), fld(w, 16, 5));
    // The register's width in bytes, and whether the instruction is the
    // unsigned one of a pair.
    let bytes = if fld(w, 30, 1) == 1 { 16 } else { 8 };
    let u = fld(w, 29, 1) == 1;

    // Three registers, lane by lane: add, sub, cmeq, cmtst, cmhi, cmhs,
    // cmgt, cmge, addp, and the minimum and maximum of each pair.
    if w & 0x9F20_0400 == 0x0E20_0400 {
        let size = 1usize << fld(w, 22, 2);
        let lanes = bytes / size;
        let (a, b) = (cpu.vec(rn)?, cpu.vec(rm)?);
        let mut r = [0u8; 16];
        let opcode = fld(w, 11, 5);
        if opcode == 0b10111 && !u {
            // addp: the sums of neighbours, of the first register then of
            // the second.
            for i in 0..lanes {
                let from = if i < lanes / 2 { &a } else { &b };
                let j = 2 * (i % (lanes / 2));
                let sum = lane(from, size, j).wrapping_add(lane(from, size, j + 1));
                set_lane(&mut r, size, i, sum);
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
                _ => return None,
            };
            set_lane(&mut r, size, i, v);
        }
        return cpu.set_vec(rd, r, bytes);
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
    // Shifts by a constant: shl, sli, sshr, ushr, sri
    if w & 0x9F80_0400 == 0x0F00_0400 && fld(w, 19, 4) != 0 {
        let immh = fld(w, 19, 4);
        let size = 1usize << (3 - immh.leading_zeros().saturating_sub(28));
        let bits = 8 * size as u32;
        let imm = fld(w, 16, 7);
        let (a, d) = (cpu.vec(rn)?, cpu.vec(rd)?);
        let mut r = [0u8; 16];
        let opcode = fld(w, 11, 5);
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
        // ld1, st1 of one to four whole registers
        let count = match fld(w, 12, 4) {
            0b0111 => 1,
            0b1010 => 2,
            0b0110 => 3,
            0b0010 => 4,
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
        for k in 0..count {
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

/// Emulate the guest instruction `w` on the guest thread in the context
/// block.
pub fn emulate<H: Host>(gate: &mut Gate<H>, w: u32) -> Result<(), Trouble> {
    let mut cpu = Cpu { gate, fault: None };
    // Scalar floating point: 0 0 0 1 1 1 1 0 in bits 31 to 24, bit 30 free
    // for the conversions.
    let done = if (w & 0x5F00_0000 == 0x1E00_0000 && fld(w, 21, 1) == 1)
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
