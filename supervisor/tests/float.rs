//! The emulated floating-point instructions against the machine's own.
//!
//! The host is arm64, so the machine's result is the right answer. The
//! guest's registers are in a context block that a host layer made of a
//! plain array provides.

use checker::account::Account;
use checker::gate::{Gate, Host, PAGE_SIZE};
use supervisor::emulate::emulate;
use translator::{CTX, CTX_FLAGS, slot, vslot};

const BASE: u64 = 1 << 36;
const CODE: u64 = 1 << 40;

/// A host layer with one page of guest memory at the context block.
struct Page(Vec<u64>, Account);

impl Host for Page {
    fn reserve_region(&mut self, _len: u64) -> Option<u64> {
        Some(BASE)
    }
    fn reserve_code(&mut self, _len: u64) -> Option<u64> {
        Some(CODE - PAGE_SIZE)
    }
    fn write_page(&mut self, _addr: u64, _words: &[u32; 45]) {}
    fn write_addr(&mut self, _addr: u64, _value: u64) {}
    fn write_code(&mut self, _addr: u64, _word: u32) {}
    fn read(&self, addr: u64) -> Option<u64> {
        let at = addr.checked_sub(BASE + CTX)?;
        (at % 8 == 0).then(|| self.0.get((at / 8) as usize).copied())?
    }
    fn write(&mut self, addr: u64, value: u64) -> bool {
        let Some(at) = addr.checked_sub(BASE + CTX) else {
            return false;
        };
        match self.0.get_mut((at / 8) as usize) {
            Some(w) if at % 8 == 0 => {
                *w = value;
                true
            }
            _ => false,
        }
    }
    fn output(&mut self, _fd: u32, _addr: u64, _len: u64) -> u64 {
        0
    }
    fn map(&mut self, _addr: u64, _len: u64) -> bool {
        false
    }
    fn unmap(&mut self, _addr: u64, _len: u64) -> bool {
        false
    }
    fn new_object(&mut self) -> Option<u64> {
        None
    }
    fn map_object(&mut self, _addr: u64, _len: u64, _o: u64, _off: u64, _w: bool) -> bool {
        false
    }
    fn image_size(&self) -> u64 {
        0
    }
    fn read_image(&mut self, _addr: u64, _len: u64, _offset: u64) -> u64 {
        0
    }
    fn clock(&self, _which: u32) -> u64 {
        0
    }
    fn input(&mut self, _addr: u64, _len: u64) -> u64 {
        0
    }
    fn wait(&mut self, _ns: u64, _what: u32) {}
    fn terminal(&self) -> u64 {
        0
    }
    fn signals(&mut self) -> u64 {
        0
    }
    fn random(&mut self, _addr: u64, _len: u64) -> bool {
        false
    }
    fn file(&mut self, _op: u32, _handle: u64, _addr: u64, _len: u64, _arg: u64) -> u64 {
        0
    }
    fn net(&mut self, _op: u32, _handle: u64, _addr: u64, _len: u64, _arg: u64) -> u64 {
        0
    }
    fn named(
        &mut self,
        _op: u32,
        _handle: u64,
        _name: &[u8],
        _other: &[u8],
        _addr: u64,
        _len: u64,
        _arg: u64,
    ) -> u64 {
        0
    }
    fn network(&self) -> bool {
        false
    }
    fn loopback(&self) -> bool {
        false
    }
    fn connect(&mut self, _address: [u8; 4], _port: u16, _kind: u64) -> u64 {
        0
    }
    fn account(&mut self) -> &mut Account {
        &mut self.1
    }
    fn over(&mut self) {}
}

fn gate() -> Gate<Page> {
    Gate::setup(Page(vec![0; 2048], Account::new(u64::MAX)), 0).unwrap()
}

struct XorShift(u64);

impl XorShift {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    /// A double that is often special: zero, infinite, NaN, subnormal, or
    /// close in size to the one before.
    fn double(&mut self) -> f64 {
        let bits = self.next();
        match self.next() % 16 {
            0 => 0.0,
            1 => -0.0,
            2 => f64::INFINITY,
            3 => f64::NEG_INFINITY,
            4 => f64::NAN,
            5 => f64::from_bits(bits & 0x800F_FFFF_FFFF_FFFF),
            6 => f64::from_bits(bits & 0x8000_0000_0000_00FF | 0x3FF0_0000_0000_0000),
            7 | 8 => f64::from_bits(bits & 0x800F_FFFF_FFFF_FFFF | (1000 + bits % 48) << 52),
            9 => (bits % 2000) as f64 - 1000.0,
            10 => ((bits % 2000) as f64 - 1000.0) / 2.0,
            _ => f64::from_bits(bits),
        }
    }

    fn single(&mut self) -> f32 {
        let bits = self.next() as u32;
        match self.next() % 16 {
            0 => 0.0,
            1 => -0.0,
            2 => f32::INFINITY,
            3 => f32::NAN,
            4 => f32::from_bits(bits & 0x807F_FFFF),
            5 | 6 => f32::from_bits(bits & 0x807F_FFFF | (120 + bits % 16) << 23),
            7 => (bits % 2000) as f32 - 1000.0,
            _ => f32::from_bits(bits),
        }
    }
}

fn same(a: f64, b: f64) -> bool {
    a.to_bits() == b.to_bits() || (a.is_nan() && b.is_nan())
}

fn same32(a: f32, b: f32) -> bool {
    a.to_bits() == b.to_bits() || (a.is_nan() && b.is_nan())
}

/// Run `w` with `d1`, `d2` and `d3` holding the three numbers; the result
/// is in `d0`.
fn run(g: &mut Gate<Page>, w: u32, v: [u64; 3]) -> u64 {
    for (i, x) in v.iter().enumerate() {
        assert!(g.write(vslot(1 + i as u32), *x));
        assert!(g.write(vslot(1 + i as u32) + 8, 0));
    }
    assert!(emulate(g, w).is_ok(), "{w:#010x} is not emulated");
    assert_eq!(
        g.read(vslot(0) + 8),
        Some(0),
        "the upper half is not cleared"
    );
    g.read(vslot(0)).unwrap()
}

#[test]
fn double_arithmetic_is_the_machines() {
    let mut g = gate();
    let mut rng = XorShift(0x9E37_79B9_7F4A_7C15);
    for _ in 0..200_000 {
        let (a, b, c) = (rng.double(), rng.double(), rng.double());
        let v = [a.to_bits(), b.to_bits(), c.to_bits()];
        let d = |g: &mut Gate<Page>, w| f64::from_bits(run(g, w, v));
        // fadd, fsub, fmul, fdiv d0, d1, d2
        assert!(same(d(&mut g, 0x1E62_2820), a + b), "{a:e} + {b:e}");
        assert!(same(d(&mut g, 0x1E62_3820), a - b), "{a:e} - {b:e}");
        assert!(same(d(&mut g, 0x1E62_0820), a * b), "{a:e} * {b:e}");
        assert!(same(d(&mut g, 0x1E62_1820), a / b), "{a:e} / {b:e}");
        // fsqrt d0, d1
        assert!(same(d(&mut g, 0x1E61_C020), a.sqrt()), "sqrt {a:e}");
        // fmadd d0, d1, d2, d3; fmsub; fnmadd; fnmsub
        let fused = [
            (0x1F42_0C20, a.mul_add(b, c)),
            (0x1F42_8C20, (-a).mul_add(b, c)),
            (0x1F62_0C20, (-a).mul_add(b, -c)),
            (0x1F62_8C20, a.mul_add(b, -c)),
        ];
        for (w, want) in fused {
            let got = d(&mut g, w);
            assert!(
                same(got, want),
                "{w:#x}: {a:e} * {b:e} + {c:e}: {got:e}, not {want:e}"
            );
        }
        // frintn, frintp, frintm, frintz, frinta d0, d1
        assert!(
            same(d(&mut g, 0x1E64_4020), a.round_ties_even()),
            "frintn {a:e}"
        );
        assert!(same(d(&mut g, 0x1E64_C020), a.ceil()), "frintp {a:e}");
        assert!(same(d(&mut g, 0x1E65_4020), a.floor()), "frintm {a:e}");
        assert!(same(d(&mut g, 0x1E65_C020), a.trunc()), "frintz {a:e}");
        assert!(same(d(&mut g, 0x1E66_4020), a.round()), "frinta {a:e}");
        // frintx, frinti d0, d1: as the machine is set to round
        assert!(
            same(d(&mut g, 0x1E67_4020), a.round_ties_even()),
            "frintx {a:e}"
        );
        assert!(
            same(d(&mut g, 0x1E67_C020), a.round_ties_even()),
            "frinti {a:e}"
        );
        // fcvt s0, d1
        let s = f32::from_bits(run(&mut g, 0x1E62_4020, v) as u32);
        assert!(same32(s, a as f32), "fcvt {a:e}");
    }
}

#[test]
fn single_arithmetic_is_the_machines() {
    let mut g = gate();
    let mut rng = XorShift(0x2545_F491_4F6C_DD1D);
    for _ in 0..200_000 {
        let (a, b, c) = (rng.single(), rng.single(), rng.single());
        let v = [a.to_bits() as u64, b.to_bits() as u64, c.to_bits() as u64];
        let s = |g: &mut Gate<Page>, w| f32::from_bits(run(g, w, v) as u32);
        // fadd, fsub, fmul, fdiv s0, s1, s2
        assert!(same32(s(&mut g, 0x1E22_2820), a + b), "{a:e} + {b:e}");
        assert!(same32(s(&mut g, 0x1E22_3820), a - b), "{a:e} - {b:e}");
        assert!(same32(s(&mut g, 0x1E22_0820), a * b), "{a:e} * {b:e}");
        assert!(same32(s(&mut g, 0x1E22_1820), a / b), "{a:e} / {b:e}");
        // fsqrt s0, s1
        assert!(same32(s(&mut g, 0x1E21_C020), a.sqrt()), "sqrt {a:e}");
        // fmadd s0, s1, s2, s3
        let (got, want) = (s(&mut g, 0x1F02_0C20), a.mul_add(b, c));
        assert!(
            same32(got, want),
            "{a:e} * {b:e} + {c:e}: {got:e}, not {want:e}"
        );
        // fcvt d0, s1
        let d = f64::from_bits(run(&mut g, 0x1E22_C020, v));
        assert!(same(d, a as f64), "fcvt {a:e}");
    }
}

#[test]
fn conversions_and_compares_are_the_machines() {
    let mut g = gate();
    let mut rng = XorShift(0x1234_5678_9ABC_DEF1);
    for _ in 0..200_000 {
        let (a, b) = (rng.double(), rng.double());
        let v = [a.to_bits(), b.to_bits(), 0];
        // fcvtzs x0, d1; fcvtzu x0, d1; fcvtzs w0, d1; fcvtzu w0, d1
        for (w, want) in [
            (0x9E78_0020u32, a as i64 as u64),
            (0x9E79_0020, a as u64),
            (0x1E78_0020, a as i32 as u32 as u64),
            (0x1E79_0020, a as u32 as u64),
        ] {
            run(&mut g, 0x1E60_4020, v);
            assert!(emulate(&mut g, w).is_ok());
            assert_eq!(g.read(slot(0)), Some(want), "{w:#x} of {a:e}");
        }
        // scvtf d0, x1; ucvtf d0, x1; scvtf s0, w1
        let x = rng.next() >> (rng.next() % 64);
        assert!(g.write(slot(1), x));
        assert!(emulate(&mut g, 0x9E62_0020).is_ok());
        assert_eq!(g.read(vslot(0)), Some((x as i64 as f64).to_bits()));
        assert!(emulate(&mut g, 0x9E63_0020).is_ok());
        assert_eq!(g.read(vslot(0)), Some((x as f64).to_bits()));
        assert!(emulate(&mut g, 0x1E22_0020).is_ok());
        assert_eq!(g.read(vslot(0)), Some((x as i32 as f32).to_bits() as u64));
        // fcmp d1, d2
        run(&mut g, 0x1E60_4020, v);
        assert!(emulate(&mut g, 0x1E62_2020).is_ok());
        let want = if a.is_nan() || b.is_nan() {
            0b0011
        } else if a == b {
            0b0110
        } else if a < b {
            0b1000
        } else {
            0b0010
        };
        assert_eq!(g.read(CTX_FLAGS), Some(want << 28), "fcmp {a:e}, {b:e}");
    }
}
