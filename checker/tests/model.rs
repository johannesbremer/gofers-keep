//! Differential test of the Rust checker against the Lean rules.
//!
//! Random instruction words at random addresses, under several layouts, go
//! through [`checker::accepts_word`] and through `checker_oracle`, which is
//! `Sfi.acceptsWord` compiled (`sfi/CheckerOracle.lean`). The answers must be
//! equal. The test builds the oracle with `lake build` first.

use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::Command;

use checker::{CODE_SIZE, Layout, accepts_word};

struct XorShift(u64);

impl XorShift {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// (name, mask, value) of each whitelist case, as in `decode`.
const PATTERNS: [(&str, u32, u32); 65] = [
    ("add uxtw", 0xFFE0E000, 0x8B204000),
    ("ldr/str imm", 0x3F000000, 0x39000000),
    ("ldr/str uxtw", 0x3F20FC00, 0x38204800),
    ("mov", 0xFFE0FFE0, 0xAA0003E0),
    ("logical", 0x9F000000, 0x8A000000),
    ("add/sub reg", 0x9F200000, 0x8B000000),
    ("add/sub imm", 0x9F800000, 0x91000000),
    ("move wide", 0x9F800000, 0x92800000),
    ("b", 0xFC000000, 0x14000000),
    ("bl", 0xFC000000, 0x94000000),
    ("b.cond", 0xFF000010, 0x54000000),
    ("cbz/cbnz", 0xFE000000, 0xB4000000),
    ("br", 0xFFFFFC1F, 0xD61F0000),
    ("blr", 0xFFFFFC1F, 0xD63F0000),
    ("ret", 0xFFFFFFFF, 0xD65F03C0),
    ("logical, 32-bit", 0x9F000000, 0x0A000000),
    ("add/sub reg, 32-bit", 0x9F200000, 0x0B000000),
    ("add/sub imm, 32-bit", 0x9F800000, 0x11000000),
    ("move wide, 32-bit", 0x9F800000, 0x12800000),
    ("cbz/cbnz, 32-bit", 0xFE000000, 0x34000000),
    ("logical imm", 0x1F800000, 0x12000000),
    ("bit field", 0x1F800000, 0x13000000),
    ("conditional select", 0x3FE00800, 0x1A800000),
    ("multiply", 0x7F000000, 0x1B000000),
    ("tbz/tbnz", 0x7E000000, 0x36000000),
    ("add/sub extended", 0x1FE00000, 0x0B200000),
    // The 64-bit add with any extend and no shift: what the guard is
    // with one extend, and is not with the others.
    ("add extended", 0xFFE01C00, 0x8B200000),
    ("add/sub with carry", 0x1FE0FC00, 0x1A000000),
    ("conditional compare", 0x3FE00410, 0x3A400000),
    ("extract", 0x7F800000, 0x13800000),
    ("one source", 0x7FFF0000, 0x5AC00000),
    ("two sources", 0x7FE00000, 0x1AC00000),
    ("flags into a register", 0xFFFFFFE0, 0xD53B4200),
    ("a register into the flags", 0xFFFFFFE0, 0xD51B4200),
    // The flags and the fifteen system registers next to them, read or
    // written: only the flags are accepted.
    ("system registers", 0xFFDFF0E0, 0xD51B4000),
    ("checksum", 0x7FE0E000, 0x1AC04000),
    ("fp one source", 0xFF207C00, 0x1E204000),
    ("fp two sources", 0xFF200C00, 0x1E200800),
    ("fp compare", 0xFF203C00, 0x1E202000),
    ("fp immediate", 0xFF201FE0, 0x1E201000),
    ("fp conditional compare", 0xFF200C00, 0x1E200400),
    ("fp conditional select", 0xFF200C00, 0x1E200C00),
    ("fp three sources", 0xFF000000, 0x1F000000),
    ("fp fixed point", 0x7F200000, 0x1E000000),
    ("aes", 0xFFFFCC00, 0x4E284800),
    ("fmov and conversions", 0x7F20FC00, 0x1E200000),
    ("vector immediate", 0x9F800400, 0x0F000400),
    ("tbl/tbx", 0xBFE08C00, 0x0E000000),
    ("addp scalar", 0xFFFFFC00, 0x5EF1B800),
    ("dup scalar", 0xFFE0FC00, 0x5E000400),
    ("dup/ins/umov/smov", 0x9FE08400, 0x0E000400),
    ("three same", 0x9F200400, 0x0E200400),
    ("two registers", 0x9F3E0C00, 0x0E200800),
    ("across lanes", 0x9F3E0C00, 0x0E300800),
    ("permute", 0xBF208C00, 0x0E000800),
    ("ext", 0xBFE08400, 0x2E000000),
    ("pmull", 0xBF20FC00, 0x0E20E000),
    ("three different", 0x9F200C00, 0x0E200000),
    ("sha two registers", 0xFFFE0C00, 0x5E280800),
    ("sha three registers", 0xFFE08C00, 0x5E000000),
    ("sha512su0", 0xFFFFFC00, 0xCEC08000),
    ("sha512 three registers", 0xFFE0F000, 0xCE608000),
    ("eor3/bcax", 0xFFC08000, 0xCE000000),
    ("xar", 0xFFE00000, 0xCE800000),
    ("anything", 0, 0),
];

/// Register numbers the rules treat specially, and two they do not.
const REGS: [u32; 10] = [0, 1, 18, 24, 25, 26, 27, 28, 30, 31];

/// Words from a real assembler (`sfi/Sfi/WordTest.lean` has the assembly).
const ASSEMBLED: [u32; 79] = [
    0x8b21439a, 0x8b294b78, 0xf9400b40, 0x39000f21, 0xb9500383, 0xf8634b82, 0x38234b82, 0xaa0203e1,
    0xaa1903fa, 0xaa030041, 0xd2800020, 0xf2a00040, 0x92800004, 0x91001020, 0xf1001020, 0xf1001c3f,
    0xeb02003f, 0x8b020020, 0x8a020020, 0x14000010, 0x97fffffc, 0x54000040, 0xb4000063, 0xb5ffffa3,
    0xd61f0300, 0xd63f0300, 0xd65f03c0, 0xd4000001, 0x910023e0, 0x9100001f, 0xf94007e0, 0xa9bf7bfd,
    0xb9800340, 0xd65f0020, 0x2a0103e0, 0x0b020020, 0x71001c3f, 0x52800808, 0x35000003, 0x0a060ca4,
    0x51000549, 0x72a00040, 0x0a06a0a4, 0x52c00020, 0x321c056b, 0x92401c20, 0xf240001f, 0xd343fd4a,
    0x93407c20, 0x1a9f17e0, 0x9a821020, 0x1b13814b, 0x9bc97c0a, 0x9b027c20, 0x92401c1f, 0x325c056b,
    0xf343fd4a, 0x9b420020, 0x36f80000, 0xb747ffe3, 0x8b21cc40, 0xeb23c31f, 0x9a060021, 0x7a401824,
    0xba42c021, 0x93c2f421, 0xdac010a5, 0x5ac00820, 0x1ac3098e, 0x1ac02120, 0x9ace2a30, 0xcb2063ff,
    0x8b21d440, 0x1ac24020, 0x5ac00c20, 0x9382f421, 0xd53b4210, 0xd51b4210, 0xd53bd040,
];

fn word(rng: &mut XorShift, pattern: usize) -> u32 {
    let (_, mask, value) = PATTERNS[pattern];
    let mut w = (rng.next() as u32 & !mask) | value;
    // Put special registers into the usual register fields, where the
    // pattern leaves them free.
    for lo in [0u32, 5, 16] {
        if rng.below(2) == 0 {
            let field = 0x1F << lo;
            if mask & field == 0 {
                w = (w & !field) | (REGS[rng.below(REGS.len() as u64) as usize] << lo);
            }
        }
    }
    // Small branch offsets and small load/store offsets, half of the time.
    if rng.below(2) == 0 {
        match pattern {
            1 => w &= !(0xFF0 << 10),
            8 | 9 => w &= !0x03FF_FF00,
            10 | 11 | 19 => w &= !(0x7FF00 << 5),
            24 => w &= !(0x3F00 << 5),
            _ => {}
        }
    }
    w
}

fn address(rng: &mut XorShift, l: &Layout) -> u64 {
    let end = l.code_base.wrapping_add(CODE_SIZE);
    match rng.below(8) {
        0 => l.code_base.wrapping_add(4 * rng.below(64)),
        1 => end.wrapping_sub(4 * (1 + rng.below(4))),
        2 => l.code_base.wrapping_add(rng.below(64)),
        3 => l.code_base.wrapping_sub(4 * rng.below(4)),
        4 => end.wrapping_add(4 * rng.below(4)),
        5 => u64::MAX - rng.below(16),
        6 => rng.next(),
        _ => l.code_base.wrapping_add(4 * rng.below(CODE_SIZE / 4)),
    }
}

/// Build the oracle and run it on a case file.
fn run_oracle(cases: &str) -> Vec<bool> {
    let sfi = std::env::var_os("SFI_LEAN_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../sfi"));
    let build = Command::new("lake")
        .args(["build", "checker_oracle"])
        .current_dir(&sfi)
        .output()
        .expect("cannot run `lake`; the link to the Lean rules needs Lean installed");
    assert!(
        build.status.success(),
        "the Lean rules do not build:\n{}{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("cases.txt");
    std::fs::write(&path, cases).unwrap();
    let out = Command::new(sfi.join(".lake/build/bin/checker_oracle"))
        .arg(&path)
        .output()
        .expect("cannot run the oracle");
    assert!(
        out.status.success(),
        "the oracle rejected the cases: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout)
        .unwrap()
        .lines()
        .map(|l| l == "1")
        .collect()
}

#[test]
fn checker_and_rules_agree_on_every_word() {
    // Layouts: an ordinary one, the smallest guard zone, a code cache that
    // ends at the top of the address space, and one that starts at zero.
    let layouts = [
        Layout {
            base: 1 << 36,
            guard: 65536,
            code_base: 1 << 40,
        },
        Layout {
            base: 1 << 36,
            guard: 8,
            code_base: 1 << 40,
        },
        Layout {
            base: 1 << 33,
            guard: 4096,
            code_base: 0u64.wrapping_sub(CODE_SIZE),
        },
        Layout {
            base: 1 << 40,
            guard: 1 << 32,
            code_base: 0,
        },
    ];
    let mut rng = XorShift(0x9e37_79b9_7f4a_7c15);
    let mut cases = String::new();
    // (layout, address, word, pattern, the checker's answer)
    let mut expected: Vec<(usize, u64, u32, usize, bool)> = Vec::new();
    let mut accepted = [0usize; PATTERNS.len()];
    let mut refused = [0usize; PATTERNS.len()];

    for (li, l) in layouts.iter().enumerate() {
        writeln!(cases, "layout {} {} {}", l.base, l.guard, l.code_base).unwrap();
        let mut case = |a: u64, w: u32, pattern: usize| {
            let ours = accepts_word(l, a, w);
            if ours {
                accepted[pattern] += 1;
            } else {
                refused[pattern] += 1;
            }
            writeln!(cases, "{a} {w}").unwrap();
            expected.push((li, a, w, pattern, ours));
        };
        for &w in &ASSEMBLED {
            case(l.code_base + 4096, w, PATTERNS.len() - 1);
        }
        for _ in 0..240_000 {
            let pattern = rng.below(PATTERNS.len() as u64) as usize;
            let w = word(&mut rng, pattern);
            let a = address(&mut rng, l);
            case(a, w, pattern);
        }
    }

    let model = run_oracle(&cases);
    assert_eq!(
        model.len(),
        expected.len(),
        "the oracle answered a different number of cases"
    );
    for (&(li, a, w, pattern, ours), &theirs) in expected.iter().zip(&model) {
        assert!(
            ours == theirs,
            "checker says {ours}, rules say {theirs}: word {w:#010x} ({}) at address {a:#x}, layout {li}",
            PATTERNS[pattern].0
        );
    }

    // The comparison means little if one side of each case is never reached.
    for (k, (name, _, _)) in PATTERNS.iter().enumerate() {
        println!(
            "{name:14} accepted {:6}  refused {:6}",
            accepted[k], refused[k]
        );
        if k + 1 < PATTERNS.len() {
            assert!(
                accepted[k] >= 100,
                "`{name}` was accepted only {} times",
                accepted[k]
            );
        }
        // `ret` is accepted wherever it stands.
        if *name != "ret" {
            assert!(
                refused[k] >= 100,
                "`{name}` was refused only {} times",
                refused[k]
            );
        }
    }
}
