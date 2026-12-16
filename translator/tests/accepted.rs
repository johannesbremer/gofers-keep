//! Whatever the translator emits, the checker accepts. Not a security
//! property (the nucleus asks the checker anyway), but a translator that
//! emits refused code cannot run anything.

use checker::{layout, may_install};
use translator::{Entries, translate};

struct XorShift(u64);

impl XorShift {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

/// Encodings the translator handles: (bits that are fixed, their values).
const PATTERNS: [(u32, u32); 86] = [
    (0x9F20_0400, 0x0E20_0400), // vector, three registers of the same arrangement
    (0x9F3E_0C00, 0x0E20_0800), // vector, two registers
    (0x9F3E_0C00, 0x0E30_0800), // vector, across the lanes
    (0xBF20_8C00, 0x0E00_0800), // uzp, zip, trn
    (0xBFE0_8400, 0x2E00_0000), // ext
    (0xBFE0_8C00, 0x0E00_0000), // tbl, tbx
    (0x9FE0_8400, 0x0E00_0400), // dup, ins, umov, smov
    (0x9F80_0400, 0x0F00_0400), // vector immediates and shifts
    (0xBF20_FC00, 0x0E20_E000), // pmull
    (0x9F20_0C00, 0x0E20_0000), // vector, three registers of other sizes
    (0xFFFF_CC00, 0x4E28_4800), // aes
    (0xFFE0_8C00, 0x5E00_0000), // sha1, sha256 with three registers
    (0xFFFE_0C00, 0x5E28_0800), // sha1, sha256 with two registers
    (0xFF20_7C00, 0x1E20_4000), // floating point with one source
    (0xFF00_0000, 0x1F00_0000), // floating point with three sources
    (0xFF20_3C00, 0x1E20_2000), // fcmp
    (0xFF20_0C00, 0x1E20_0C00), // fcsel
    (0x7F20_0000, 0x1E00_0000), // conversions with a fixed point
    (0xFFC0_0000, 0x6940_0000), // ldpsw
    (0xFFDF_FFE0, 0xD51B_4200), // mrs, msr of the flags
    (0x5F20_0C00, 0x1E20_0800), // floating-point arithmetic with two sources
    (0x7F20_FC00, 0x1E20_0000), // conversions between floating point and integers
    (0xBE00_0000, 0x0C00_0000), // SIMD loads and stores of structures
    (0x9F80_0000, 0x9280_0000), // movn, movz, movk
    (0x9F80_0000, 0x9100_0000), // add, sub #imm
    (0x9F20_0000, 0x8B00_0000), // add, sub shifted register
    (0x9F00_0000, 0x8A00_0000), // logical shifted register
    (0x3F00_0000, 0x3900_0000), // ldr, str unsigned offset
    (0x1F80_0000, 0x1200_0000), // logical with an immediate
    (0x1F80_0000, 0x1300_0000), // bit-field moves
    (0x3FE0_0800, 0x1A80_0000), // conditional select
    (0x7F00_0000, 0x1B00_0000), // multiply
    (0x7E00_0000, 0x3600_0000), // tbz, tbnz
    (0x1FE0_0000, 0x0B20_0000), // add, sub extended register
    (0x1FE0_FC00, 0x1A00_0000), // adc, sbc
    (0x3FE0_0410, 0x3A40_0000), // ccmp, ccmn
    (0x7F80_0000, 0x1380_0000), // extr
    (0x7FFF_0000, 0x5AC0_0000), // rbit, rev, clz, cls
    (0x7FE0_0000, 0x1AC0_0000), // udiv, sdiv, shifts by a register
    (0x3F7F_7C00, 0x085F_7C00), // ldxr, ldaxr
    (0x3F60_7C00, 0x0800_7C00), // stxr, stlxr
    (0x3FA0_7C00, 0x08A0_7C00), // cas in all sizes and orders
    (0x3F20_FC00, 0x3820_0000), // ldadd
    (0x3F20_FC00, 0x3820_1000), // ldclr
    (0x3F20_FC00, 0x3820_2000), // ldeor
    (0x3F20_FC00, 0x3820_3000), // ldset
    (0x3F20_FC00, 0x3820_8000), // swp
    (0xBFA0_7C00, 0x0820_7C00), // casp
    (0x3F20_CC00, 0x3820_4000), // ldsmax, ldsmin, ldumax, ldumin
    (0xBFFF_0000, 0x887F_0000), // ldxp, ldaxp
    (0xBFE0_0000, 0x8820_0000), // stxp, stlxp
    (0xFFDF_FFE0, 0xD51B_D040), // mrs, msr tpidr_el0
    (0xFFFF_FFE0, 0xD53B_00E0), // mrs dczid_el0
    (0x3F00_0000, 0x1800_0000), // ldr from a word near the code
    (0x3F00_0000, 0x3D00_0000), // SIMD ldr, str with an unsigned offset
    (0x3F20_0000, 0x3C00_0000), // SIMD ldr, str with a signed offset
    (0x3F20_0C00, 0x3C20_0800), // SIMD ldr, str with a register offset
    (0x3E00_0000, 0x2C00_0000), // SIMD ldp, stp
    (0x3F00_0000, 0x1C00_0000), // SIMD ldr from a word near the code
    (0x9FF8_0C00, 0x0F00_0400), // movi, mvni
    (0x9F20_FC00, 0x0E20_1C00), // SIMD and, orr, eor
    (0xBFE0_FC00, 0x0E00_0C00), // dup
    (0xBFE0_FC00, 0x0E00_3C00), // umov
    (0xFFE0_FC00, 0x4E00_1C00), // ins from a general-purpose register
    (0xFF20_1FE0, 0x1E20_1000), // fmov #imm
    (0x7F3E_FC00, 0x1E26_0000), // fmov between general and floating point
    (0x3F20_0000, 0x3800_0000), // ldr, str with a signed offset, with and without write-back
    (0x3F20_0C00, 0x3820_0800), // ldr, str with a register offset
    (0x7E00_0000, 0x2800_0000), // ldp, stp
    (0x9F00_0000, 0x1000_0000), // adr
    (0x9F00_0000, 0x9000_0000), // adrp
    (0xFC00_0000, 0x1400_0000), // b
    (0xFC00_0000, 0x9400_0000), // bl
    (0xFF00_0010, 0x5400_0000), // b.cond
    (0xFE00_0000, 0xB400_0000), // cbz, cbnz
    (0x9F80_0000, 0x1280_0000), // movn, movz, movk, 32-bit
    (0x9F80_0000, 0x1100_0000), // add, sub #imm, 32-bit
    (0x9F20_0000, 0x0B00_0000), // add, sub shifted register, 32-bit
    (0x9F00_0000, 0x0A00_0000), // logical shifted register, 32-bit
    (0xFE00_0000, 0x3400_0000), // cbz, cbnz, 32-bit
    (0xFF9F_FC1F, 0xD61F_0000), // br, blr, ret
    (0xFFE0_001F, 0xD400_0001), // svc
    (0x7FE0_E000, 0x1AC0_4000), // crc32, crc32c
    (0xFFFF_FFE0, 0xD53B_0020), // mrs ctr_el0
    (0xFFFF_F0E0, 0xD50B_7020), // dc, ic for a line of a cache
    (0x0000_0000, 0x0000_0000), // anything
];

/// Register numbers that matter: plain, in memory, and 31.
const REGS: [u32; 12] = [0, 1, 16, 17, 18, 24, 25, 26, 27, 28, 30, 31];

fn word(rng: &mut XorShift, pattern: usize) -> u32 {
    let (mask, value) = PATTERNS[pattern];
    let mut w = (rng.next() as u32 & !mask) | value;
    // Bias the three register fields towards the interesting registers.
    for lo in [0, 5, 10, 16] {
        if rng.next() % 2 == 0 && (mask >> lo) & 0x1F == 0 {
            let r = REGS[(rng.next() % REGS.len() as u64) as usize];
            w = (w & !(0x1F << lo)) | (r << lo);
        }
    }
    w
}

#[test]
fn every_emitted_word_is_accepted() {
    let code = 1u64 << 40;
    let l = layout(1 << 36, 65536, code).unwrap();
    let entries = Entries {
        syscall: code,
        resolve: code + 4,
        unsupported: code + 8,
        emulate: code + 12,
        jump: code + 16,
    };
    let mut rng = XorShift(0x2545_f491_4f6c_dd1d);
    let mut emitted = 0;
    for n in 0..200_000 {
        let pattern = n % PATTERNS.len();
        let block: Vec<u32> = (0..1 + rng.next() % 4)
            .map(|_| word(&mut rng, pattern))
            .collect();
        let pc = 0x40_0000 + (rng.next() % 0x1000) * 4;
        let at = code + 64 + (rng.next() % 0x10_0000) * 4;
        let words = translate(
            &mut |g| block.get((g.wrapping_sub(pc) / 4) as usize).copied(),
            pc,
            at,
            &entries,
        );
        assert!(!words.is_empty());
        for (i, w) in words.iter().enumerate() {
            let a = at + 4 * i as u64;
            assert!(
                may_install(&l, a, *w),
                "guest block {block:08x?} at {pc:#x}: emitted word {i} = {w:#010x} is refused"
            );
        }
        emitted += words.len();
    }
    assert!(emitted > 1_000_000, "only {emitted} words emitted");
}

/// The stubs between translated code and the nucleus, which move the
/// guest's registers, stack pointer and flags to the context block and
/// back.
#[test]
fn the_stubs_are_accepted() {
    let code = 1u64 << 40;
    let l = layout(1 << 36, 65536, code).unwrap();
    let at = code + 64;
    let mut stubs: Vec<(&str, Vec<u32>)> = (0..4)
        .map(|kind| ("save", translator::save_stub(at, kind, code)))
        .collect();
    stubs.push(("restore", translator::restore_stub()));
    for (name, words) in stubs {
        assert!(
            words.len() > 20,
            "the {name} stub is too short to do its work"
        );
        for (i, w) in words.iter().enumerate() {
            assert!(
                may_install(&l, at + 4 * i as u64, *w),
                "{name} stub: word {i} = {w:#010x} is refused"
            );
        }
    }
}
