//! Single instructions of the checker's whitelist, run on the CPU this
//! program is on.
//!
//! The proofs are about a model of the CPU: the Arm64 verification
//! engine's decoder and what it says each instruction does. That a real
//! CPU does the same is assumed. This crate tries the assumption on the
//! machine it runs on. It makes instruction words that the checker's
//! decoder reads ([`checker::decode`]), one kind after the other, runs
//! each by itself with registers and memory chosen at random, and writes
//! down what the machine did: a line for each word, which `cpu_oracle`
//! (`sfi-arm64/CpuOracle.lean`, the model as a program) reads and compares
//! with what the model says.
//!
//! The kinds of instruction are not listed here. They are read from the
//! checker's source: every `w & MASK == VALUE` of its decoder. A new entry
//! of the whitelist is tried without a change here.
//!
//! How a word is run: a piece of machine code (the frame, [`frame`]) loads
//! every register from a block of memory, runs the word, and stores every
//! register back. `x18` is the exception: the system may own it (on
//! Windows it points at what the system keeps of the thread), so it is
//! never loaded, and no word that would write it is run. Behind the word
//! and before it lie places to land, so that a branch shows where it went.
//! A load or a store gets a base register that points into 64 KiB of
//! memory with known bytes. A word that this CPU refuses (an instruction
//! it does not have) is noted and passed over.
//!
//! Nothing here is part of what runs a container, and nothing here is
//! trusted: a mistake here shows as a difference that is none, or hides
//! one.

pub mod os;

use checker::{Instr, Mode};
use std::fmt::Write;

/// How much memory a load or a store has to reach into.
pub const MEMORY: usize = 65536;

/// Mix the bits of `z`: the last step of SplitMix64.
pub fn mix(z: u64) -> u64 {
    let z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// Byte `i` of the memory with the seed `seed`. `CpuOracle.lean` has the
/// same function.
pub fn memory_byte(seed: u64, i: usize) -> u8 {
    mix(seed.wrapping_add((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))) as u8
}

/// Random numbers that are the same on every machine: SplitMix64.
pub struct Random(u64);

impl Random {
    pub fn new(seed: u64) -> Random {
        Random(seed)
    }

    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        mix(self.0)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    /// A value for a general-purpose register: any 64 bits, or one of the
    /// values at which arithmetic turns.
    fn register(&mut self) -> u64 {
        match self.below(16) {
            0 => 0,
            1 => u64::MAX,
            2 => self.below(65),
            3 => 1 << self.below(64),
            4 => self.next() & 0xFFFF_FFFF,
            5 => self.next() | 0x8000_0000_0000_0000,
            6 => (self.next() & 0xFFFF_FFFF) | 0x8000_0000,
            7 => 0x8000_0000_0000_0000,
            8 => 0x7FFF_FFFF_FFFF_FFFF,
            _ => self.next(),
        }
    }

    /// The bits of a double: any, or one that floating point treats in
    /// its own way.
    fn double(&mut self) -> u64 {
        let sign = self.below(2) << 63;
        sign | match self.below(12) {
            0 => 0,
            1 => 0x7FF0_0000_0000_0000,
            2 => 0x7FF8_0000_0000_0000 | (self.next() >> 13),
            3 => 0x7FF0_0000_0000_0001 | (self.next() >> 13 & !(1 << 51)),
            4 => self.next() >> 12,
            5 => 0x3FF0_0000_0000_0000,
            6 => 0x7FEF_FFFF_FFFF_FFFF,
            7 => (0x3FF + self.below(64)) << 52 | (self.next() >> 12),
            8 => (0x3FF - self.below(64)) << 52 | (self.next() >> 12),
            _ => self.next() >> 1,
        }
    }

    /// The bits of a single, likewise.
    fn single(&mut self) -> u64 {
        let sign = self.below(2) << 31;
        sign | match self.below(12) {
            0 => 0,
            1 => 0x7F80_0000,
            2 => 0x7FC0_0000 | (self.next() & 0x3F_FFFF),
            3 => 0x7F80_0001 | (self.next() & 0x3F_FFFF),
            4 => self.next() & 0x7F_FFFF,
            5 => 0x3F80_0000,
            6 => 0x7F7F_FFFF,
            7 => (0x7F + self.below(32)) << 23 | (self.next() & 0x7F_FFFF),
            8 => (0x7F - self.below(32)) << 23 | (self.next() & 0x7F_FFFF),
            _ => self.next() & 0x7FFF_FFFF,
        }
    }

    /// A value for a vector register: two doubles, four singles, or any
    /// 128 bits.
    fn vector(&mut self) -> u128 {
        match self.below(4) {
            0 => (self.double() as u128) << 64 | self.double() as u128,
            1 => {
                let high = self.single() << 32 | self.single();
                let low = self.single() << 32 | self.single();
                (high as u128) << 64 | low as u128
            }
            2 => self.double() as u128,
            _ => (self.next() as u128) << 64 | self.next() as u128,
        }
    }
}

/// The registers the frame loads before the word and stores after it. The
/// frame's machine code knows where each field lies.
#[repr(C, align(16))]
#[derive(Clone)]
pub struct Block {
    /// `x0` to `x30` before the word. `x18` is not loaded: the frame
    /// writes here what it holds.
    pub x: [u64; 31],
    /// The stack pointer at the word, written by the frame.
    pub sp: u64,
    /// The flags before the word, in bits 28 to 31.
    pub nzcv: u64,
    /// FPSR before the word.
    pub fpsr: u64,
    /// `v0` to `v31` before the word.
    pub v: [u128; 32],
    /// The same after the word.
    pub ox: [u64; 31],
    pub osp: u64,
    pub onzcv: u64,
    pub ofpsr: u64,
    pub ov: [u128; 32],
    /// Which landing place the word went on at.
    pub land: u64,
}

const X: u32 = 0;
const SP: u32 = 248;
const NZCV: u32 = 256;
const FPSR: u32 = 264;
const V: u32 = 272;
const OX: u32 = 784;
const OSP: u32 = 1032;
const ONZCV: u32 = 1040;
const OFPSR: u32 = 1048;
const OV: u32 = 1056;
const LAND: u32 = 1568;

// The frame's code is written for these offsets.
const _: () = {
    assert!(core::mem::offset_of!(Block, x) == X as usize);
    assert!(core::mem::offset_of!(Block, sp) == SP as usize);
    assert!(core::mem::offset_of!(Block, nzcv) == NZCV as usize);
    assert!(core::mem::offset_of!(Block, fpsr) == FPSR as usize);
    assert!(core::mem::offset_of!(Block, v) == V as usize);
    assert!(core::mem::offset_of!(Block, ox) == OX as usize);
    assert!(core::mem::offset_of!(Block, osp) == OSP as usize);
    assert!(core::mem::offset_of!(Block, onzcv) == ONZCV as usize);
    assert!(core::mem::offset_of!(Block, ofpsr) == OFPSR as usize);
    assert!(core::mem::offset_of!(Block, ov) == OV as usize);
    assert!(core::mem::offset_of!(Block, land) == LAND as usize);
};

impl Block {
    pub fn new() -> Box<Block> {
        Box::new(Block {
            x: [0; 31],
            sp: 0,
            nzcv: 0,
            fpsr: 0,
            v: [0; 32],
            ox: [0; 31],
            osp: 0,
            onzcv: 0,
            ofpsr: 0,
            ov: [0; 32],
            land: 0,
        })
    }
}

/// Where a word can go on, in words from the word itself: two places
/// before it, and three behind it, the first of which is where a word
/// that does not branch goes on.
pub const LANDINGS: [i64; 5] = [-2, -1, 1, 2, 3];

// Machine code for the frame. `n` and `t` are register numbers, 31 is
// `sp` where a base is meant.
fn str_x(t: u32, n: u32, offset: u32) -> u32 {
    0xF900_0000 | (offset / 8) << 10 | n << 5 | t
}
fn ldr_x(t: u32, n: u32, offset: u32) -> u32 {
    0xF940_0000 | (offset / 8) << 10 | n << 5 | t
}
fn str_q(t: u32, n: u32, offset: u32) -> u32 {
    0x3D80_0000 | (offset / 16) << 10 | n << 5 | t
}
fn ldr_q(t: u32, n: u32, offset: u32) -> u32 {
    0x3DC0_0000 | (offset / 16) << 10 | n << 5 | t
}
fn stp_x(a: u32, b: u32, offset: u32) -> u32 {
    0xA900_0000 | (offset / 8) << 15 | b << 10 | 31 << 5 | a
}
fn ldp_x(a: u32, b: u32, offset: u32) -> u32 {
    0xA940_0000 | (offset / 8) << 15 | b << 10 | 31 << 5 | a
}
fn stp_d(a: u32, b: u32, offset: u32) -> u32 {
    0x6D00_0000 | (offset / 8) << 15 | b << 10 | 31 << 5 | a
}
fn ldp_d(a: u32, b: u32, offset: u32) -> u32 {
    0x6D40_0000 | (offset / 8) << 15 | b << 10 | 31 << 5 | a
}
fn branch(from: usize, to: usize) -> u32 {
    0x1400_0000 | ((to as i64 - from as i64) as u32 & 0x03FF_FFFF)
}

/// `sub sp, sp, #176`: room for the registers a function has to keep, and
/// for the address of the block.
const FRAME: u32 = 176;
const SUB_SP_FRAME: u32 = 0xD100_03FF | FRAME << 10;
const ADD_SP_FRAME: u32 = 0x9100_03FF | FRAME << 10;
/// Where the address of the block is kept in the frame.
const KEPT: u32 = 160;
/// `mov x1, sp`
const MOV_X1_SP: u32 = 0x9100_03E1;
/// `str x0, [sp, #-16]!`
const PUSH_X0: u32 = 0xF81F_0FE0;
/// `add sp, sp, #16`
const POP: u32 = 0x9100_43FF;
const RET: u32 = 0xD65F_03C0;

/// The frame around one instruction word, as machine code, and the index
/// of the word in it. It is a function of one argument, the address of a
/// [`Block`], by the calling convention all three systems share.
pub fn frame() -> (Vec<u32>, usize) {
    let mut c = Vec::new();
    // Keep what a function has to keep, and the address of the block.
    c.push(SUB_SP_FRAME);
    for i in 0..6 {
        c.push(stp_x(19 + 2 * i, 20 + 2 * i, 16 * i));
    }
    for i in 0..4 {
        c.push(stp_d(8 + 2 * i, 9 + 2 * i, 96 + 16 * i));
    }
    c.push(str_x(0, 31, KEPT));
    // What the word finds in x18 and sp is the system's, and is noted.
    c.push(str_x(18, 0, X + 18 * 8));
    c.push(MOV_X1_SP);
    c.push(str_x(1, 0, SP));
    // FPCR is 0, the only value the model knows.
    c.push(0xD51B_441F); // msr fpcr, xzr
    c.push(ldr_x(1, 0, FPSR));
    c.push(0xD51B_4421); // msr fpsr, x1
    c.push(ldr_x(1, 0, NZCV));
    c.push(0xD51B_4201); // msr nzcv, x1
    for i in 0..32 {
        c.push(ldr_q(i, 0, V + 16 * i));
    }
    for i in (1..31).filter(|i| *i != 18) {
        c.push(ldr_x(i, 0, X + 8 * i));
    }
    c.push(ldr_x(0, 0, X));
    // Over the two landing places before the word, to the word.
    let word = c.len() + 3;
    c.push(branch(c.len(), word));
    let landings = c.len();
    let stubs = landings + 6;
    let common = stubs + 3 * LANDINGS.len();
    // The landing places, with the word between them.
    for k in 0..LANDINGS.len() {
        if c.len() == word {
            c.push(0xD503_201F); // nop, until a word is put here
        }
        c.push(branch(c.len(), stubs + 3 * k));
    }
    // Each landing place says which one it is, with x0 put aside.
    for k in 0..LANDINGS.len() {
        c.push(PUSH_X0);
        c.push(0xD280_0000 | (k as u32) << 5); // mov x0, #k
        c.push(branch(c.len(), common));
    }
    assert!(c.len() == common);
    // Store everything. The stack has x0 and room for the landing place.
    c.push(str_x(0, 31, 8));
    c.push(ldr_x(0, 31, 16 + KEPT));
    for i in 1..31 {
        c.push(str_x(i, 0, OX + 8 * i));
    }
    c.push(ldr_x(1, 31, 0));
    c.push(str_x(1, 0, OX));
    c.push(ldr_x(1, 31, 8));
    c.push(str_x(1, 0, LAND));
    c.push(POP);
    c.push(MOV_X1_SP);
    c.push(str_x(1, 0, OSP));
    c.push(0xD53B_4201); // mrs x1, nzcv
    c.push(str_x(1, 0, ONZCV));
    c.push(0xD53B_4421); // mrs x1, fpsr
    c.push(str_x(1, 0, OFPSR));
    for i in 0..32 {
        c.push(str_q(i, 0, OV + 16 * i));
    }
    // Back to the caller, with its registers.
    for i in 0..6 {
        c.push(ldp_x(19 + 2 * i, 20 + 2 * i, 16 * i));
    }
    for i in 0..4 {
        c.push(ldp_d(8 + 2 * i, 9 + 2 * i, 96 + 16 * i));
    }
    c.push(ADD_SP_FRAME);
    c.push(RET);
    (c, word)
}

/// Is `w` an instruction on the floating-point and vector registers? Then
/// the test gives them values; otherwise they are zero.
pub fn on_vectors(w: u32) -> bool {
    (w >> 25) & 7 == 7
}

/// The patterns of the checker's decoder: every `w & MASK == VALUE` and
/// `w == VALUE` in its source, as `(mask, value)`, each once.
pub fn patterns() -> Vec<(u32, u32)> {
    let source = include_str!("../../checker/src/lib.rs");
    let number = |s: &str| -> Option<(u32, usize)> {
        let s = s.strip_prefix("0x")?;
        let end = s
            .find(|c: char| !c.is_ascii_hexdigit() && c != '_')
            .unwrap_or(s.len());
        let digits: String = s[..end].chars().filter(|c| *c != '_').collect();
        Some((u32::from_str_radix(&digits, 16).ok()?, 2 + end))
    };
    let mut found = Vec::new();
    for (at, _) in source.match_indices("w & 0x") {
        let rest = &source[at + 4..];
        let Some((mask, used)) = number(rest) else {
            continue;
        };
        let Some(rest) = rest[used..].strip_prefix(" == ") else {
            continue;
        };
        if let Some((value, _)) = number(rest) {
            found.push((mask, value));
        }
    }
    for (at, _) in source.match_indices("w == 0x") {
        if let Some((value, _)) = number(&source[at + 5..]) {
            found.push((u32::MAX, value));
        }
    }
    found.sort();
    found.dedup();
    found
}

/// One word to run, and what it is run with.
pub struct Case {
    pub word: u32,
    /// Registers before the word. `x18` is filled in when it has run.
    pub x: [u64; 31],
    pub nzcv: u64,
    pub v: [u128; 32],
    /// Whether the word reaches into the memory.
    pub memory: bool,
}

/// Where the test's code and memory are, for making cases: a branch
/// through a register needs an address to go to, and a load or a store a
/// base.
pub struct Places {
    /// The address of the word.
    pub word: u64,
    /// The address of the memory.
    pub memory: u64,
}

/// A word of the pattern `(mask, value)` that the checker's decoder reads
/// and that can be run here, with registers for it. `None` if this try
/// found none: the pattern has words the decoder refuses, and words that
/// cannot be run (they would write `x18`, which may be the system's).
pub fn case(r: &mut Random, (mask, value): (u32, u32), places: &Places) -> Option<Case> {
    let mut word = value | (r.next() as u32 & !mask);
    let mut x = [0u64; 31];
    for v in x.iter_mut() {
        *v = r.register();
    }
    let mut memory = false;
    let landing = |r: &mut Random, taken: bool| -> i64 {
        // A branch that is taken goes anywhere but to the next word, so
        // that it shows whether it was taken.
        let all = if taken { [-2, -1, 2, 3].as_slice() } else { LANDINGS.as_slice() };
        all[r.below(all.len() as u64) as usize]
    };
    let address = |delta: i64| places.word.wrapping_add((4 * delta) as u64);
    match checker::decode(word)? {
        Instr::Alu { d, .. } | Instr::AddUxtw { d, .. } | Instr::Mov { d, .. } => {
            if d == 18 {
                return None;
            }
        }
        Instr::Ldr { t: 18, .. } => return None,
        Instr::Ldr { m, .. } | Instr::Str { m, .. } => {
            memory = true;
            match m {
                Mode::Imm { b, .. } => {
                    if b == 18 || b >= 31 {
                        return None;
                    }
                    // The offset is below 32768.
                    x[b as usize] = places.memory + r.below(4096);
                }
                Mode::Uxtw { b, n } => {
                    if b == 18 || b >= 31 || n == 18 || n >= 31 || b == n {
                        return None;
                    }
                    x[b as usize] = places.memory + r.below(4096);
                    // The upper half of the index does not count.
                    x[n as usize] = r.next() << 32 | r.below(0x1C00);
                }
            }
        }
        Instr::B { .. } | Instr::Bl { .. } => {
            let delta = landing(r, true);
            word = word & 0xFC00_0000 | (delta as u32 & 0x03FF_FFFF);
        }
        Instr::Bcond { .. } => {
            let delta = landing(r, true) as u32;
            word = if word & 0x7E00_0000 == 0x3600_0000 {
                // tbz, tbnz: 14 bits of offset
                word & !(0x3FFF << 5) | (delta & 0x3FFF) << 5
            } else {
                // b.cond, cbz, cbnz: 19 bits of offset
                word & !(0x7_FFFF << 5) | (delta & 0x7_FFFF) << 5
            };
        }
        Instr::Br { r: n } | Instr::Blr { r: n } => {
            if n == 18 || n >= 31 {
                return None;
            }
            x[n as usize] = address(landing(r, false));
        }
        Instr::Ret => x[30] = address(landing(r, false)),
    }
    // The word may have changed: the decoder has to read it still.
    checker::decode(word)?;
    let mut v = [0u128; 32];
    if on_vectors(word) {
        for q in v.iter_mut() {
            *q = r.vector();
        }
    }
    Some(Case {
        word,
        x,
        nzcv: r.below(16),
        v,
        memory,
    })
}

/// The machine: code and memory to run single words with.
pub struct Machine {
    code: os::Code,
    word: usize,
    block: Box<Block>,
    memory: Vec<u8>,
    seed: u64,
}

impl Machine {
    /// Set up the frame, and memory with bytes from `seed`.
    pub fn new(seed: u64) -> Machine {
        os::pass_over_refused_words();
        let (frame, word) = frame();
        let mut code = os::Code::new(frame.len().max(4096));
        assert!(frame.len() <= code.words());
        code.write(0, &frame);
        Machine {
            code,
            word,
            block: Block::new(),
            memory: (0..MEMORY).map(|i| memory_byte(seed, i)).collect(),
            seed,
        }
    }

    /// Where the word and the memory are.
    pub fn places(&self) -> Places {
        Places {
            word: self.code.addr() + 4 * self.word as u64,
            memory: self.memory.as_ptr() as u64,
        }
    }

    /// Run the word of `case` with its registers, and say what happened,
    /// as a line for `cpu_oracle`. `label` names the kind of instruction.
    pub fn run(&mut self, label: &str, case: &Case) -> String {
        self.code.write(self.word, &[case.word]);
        let b = &mut *self.block;
        b.x = case.x;
        b.nzcv = case.nzcv << 28;
        b.fpsr = 0;
        b.v = case.v;
        let call: extern "C" fn(*mut Block) =
            unsafe { core::mem::transmute(self.code.addr() as *const ()) };
        call(b);
        let refused = os::refused();
        let places = Places {
            word: self.code.addr() + 4 * self.word as u64,
            memory: self.memory.as_ptr() as u64,
        };
        let mut line = String::new();
        let _ = write!(
            line,
            "k={label} w={:08x} pc={:x} sp={:x} nzcv={:x} x=",
            case.word, places.word, b.sp, case.nzcv
        );
        for v in b.x {
            let _ = write!(line, "{v:016x}");
        }
        line.push_str(" v=");
        if on_vectors(case.word) {
            for q in b.v {
                let _ = write!(line, "{q:032x}");
            }
        } else {
            line.push('-');
        }
        if case.memory {
            let _ = write!(line, " mb={:x} ms={:x}", places.memory, self.seed);
        } else {
            line.push_str(" mb=0 ms=0");
        }
        if refused {
            line.push_str(" r=ill");
        } else {
            let land = places
                .word
                .wrapping_add((4 * LANDINGS[b.land as usize]) as u64);
            let _ = write!(
                line,
                " r=ok land={land:x} osp={:x} onzcv={:x} ofpsr={:x} ox=",
                b.osp,
                b.onzcv >> 28 & 0xF,
                b.ofpsr
            );
            let mut any = false;
            for i in 0..31 {
                if b.ox[i] != b.x[i] {
                    let _ = write!(line, "{}{i:x}:{:x}", if any { "," } else { "" }, b.ox[i]);
                    any = true;
                }
            }
            if !any {
                line.push('-');
            }
            line.push_str(" ov=");
            let mut any = false;
            for i in 0..32 {
                if b.ov[i] != b.v[i] {
                    let _ = write!(line, "{}{i:x}:{:x}", if any { "," } else { "" }, b.ov[i]);
                    any = true;
                }
            }
            if !any {
                line.push('-');
            }
        }
        // What the word changed in the memory, which is then as before.
        line.push_str(" om=");
        let mut any = false;
        for i in 0..MEMORY {
            let was = memory_byte(self.seed, i);
            if self.memory[i] != was {
                if !refused {
                    let _ = write!(
                        line,
                        "{}{i:x}:{:x}",
                        if any { "," } else { "" },
                        self.memory[i]
                    );
                    any = true;
                }
                self.memory[i] = was;
            }
        }
        if !any {
            line.push('-');
        }
        line
    }
}

/// Run `each` words of every pattern of the checker's decoder, with
/// random numbers from `seed`, and give the lines. Second: the patterns of
/// which no word could be made.
pub fn lines(seed: u64, each: usize) -> (Vec<String>, Vec<String>) {
    let mut machine = Machine::new(mix(seed));
    let mut r = Random::new(seed);
    let mut lines = Vec::new();
    let mut none = Vec::new();
    for (mask, value) in patterns() {
        let label = format!("{mask:08x}:{value:08x}");
        let mut made = 0;
        let mut tries = 0;
        while made < each && tries < 400 * each {
            tries += 1;
            if let Some(case) = case(&mut r, (mask, value), &machine.places()) {
                lines.push(machine.run(&label, &case));
                made += 1;
            }
        }
        if made == 0 {
            none.push(label);
        }
    }
    (lines, none)
}
