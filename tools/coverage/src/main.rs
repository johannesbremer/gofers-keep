//! Which instructions of a program the translator and the emulator do not
//! know.
//!
//!     coverage FILE.words [HOW-MANY]
//!
//! `FILE.words` is what `tools/image_code.py` writes: the instruction words
//! of the programs of a container image, with how often each occurs. Each
//! word is asked of the translator (`translator::fate`) and, if the
//! translator leaves it to the emulator, of the emulator. A program that
//! comes to a word that neither knows ends there, so the words that are
//! not known are what stands between an image and running it.
//!
//! The words are put together by kind: the word without its register
//! numbers. The kinds are listed by how often they occur. Words that are
//! data and not instructions are in the count too: an executable section
//! holds some, and nothing here can tell.

use checker::account::Account;
use checker::gate::{Gate, Host, PAGE_SIZE};
use std::collections::BTreeMap;
use supervisor::emulate::{Trouble, emulate};
use translator::{CTX, Fate};

const BASE: u64 = 1 << 36;
const CODE: u64 = 1 << 40;

/// A host layer with one page of guest memory at the context block, so
/// that the emulator has registers. No other memory: an instruction that
/// reads or writes memory faults, which is to know it.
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

/// Is `w` one of the instructions that the translator leaves to the
/// supervisor and that the supervisor serves before it asks the emulator?
/// Reading the timer, and saying that code was written
/// (`Supervisor::emulated`).
fn served_before(w: u32) -> bool {
    matches!(w & 0xFFFF_FFE0, 0xD53B_E020 | 0xD53B_E040 | 0xD50B_7520)
}

/// Is `w` in the part of the instructions where registers are at bits 0, 5
/// and 16: floating point and SIMD?
fn for_the_emulator(w: u32) -> bool {
    (w >> 25) & 7 == 7 || w & 0xBE00_0000 == 0x0C00_0000
}

/// The word without its register numbers, to put words of one kind
/// together. In floating point and SIMD the registers are at bits 0, 5 and
/// 16; elsewhere only the first two are taken out, since bits from 16 on
/// are often part of what the instruction is.
fn kind(w: u32) -> u32 {
    if for_the_emulator(w) {
        w & !0x001F_03FF
    } else {
        w & !0x0000_03FF
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let Some(path) = args.get(1) else {
        eprintln!("usage: coverage FILE.words [HOW-MANY]");
        std::process::exit(2);
    };
    let shown: usize = args.get(2).and_then(|n| n.parse().ok()).unwrap_or(40);
    let bytes = std::fs::read(path).unwrap_or_else(|e| {
        eprintln!("coverage: {path}: {e}");
        std::process::exit(2);
    });
    let mut gate = Gate::setup(Page(vec![0; 2048], Account::new(u64::MAX)), 0).unwrap();
    // For each kind: how often it occurs, in how many different words, and
    // the word of it that occurs most.
    let mut untranslated: BTreeMap<u32, (u64, u64, u32, u64)> = BTreeMap::new();
    let mut unemulated: BTreeMap<u32, (u64, u64, u32, u64)> = BTreeMap::new();
    let (mut all, mut different) = (0u64, 0u64);
    let (mut emulated, mut emulated_different) = (0u64, 0u64);
    for pair in bytes.chunks_exact(8) {
        let w = u32::from_le_bytes(pair[..4].try_into().unwrap());
        let count = u32::from_le_bytes(pair[4..].try_into().unwrap()) as u64;
        all += count;
        different += 1;
        let table = match translator::fate(w) {
            Fate::Translated => continue,
            Fate::Unknown => &mut untranslated,
            Fate::Emulated => {
                emulated += count;
                emulated_different += 1;
                if served_before(w) {
                    continue;
                }
                // The registers of the last word are left as they are:
                // what they hold does not decide whether a word is known.
                match emulate(&mut gate, w) {
                    Err(Trouble::Unknown) => &mut unemulated,
                    _ => continue,
                }
            }
        };
        let entry = table.entry(kind(w)).or_insert((0, 0, w, 0));
        entry.0 += count;
        entry.1 += 1;
        if count > entry.3 {
            (entry.2, entry.3) = (w, count);
        }
    }
    println!("{all} words, {different} of them different");
    println!(
        "{emulated} words ({:.1}%) are left to the emulator, {emulated_different} different",
        100.0 * emulated as f64 / all.max(1) as f64
    );
    for (what, table) in [
        ("the translator does not know", &untranslated),
        ("the emulator does not know", &unemulated),
    ] {
        let total: u64 = table.values().map(|e| e.0).sum();
        println!(
            "\n{what}: {total} words ({:.3}%) of {} kinds",
            100.0 * total as f64 / all.max(1) as f64,
            table.len()
        );
        let mut kinds: Vec<_> = table.iter().collect();
        kinds.sort_by_key(|(_, e)| std::cmp::Reverse(e.0));
        for (kind, (count, words, example, _)) in kinds.into_iter().take(shown) {
            println!(
                "  {count:>8} times, {words:>5} words  kind {kind:#010x}  for one {example:#010x}"
            );
        }
    }
}
