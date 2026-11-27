//! Puts a program into the tenant's region: its segments, a stack as Linux
//! starts a program with, and the page for the context block.
//!
//! Untrusted. The file is the tenant's, and everything here goes through
//! the gate: `map` for memory, `write` for its contents. A wrong loader
//! gives the guest a wrong start and nothing else.

use crate::elf;
use crate::memory::Memory;
use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec::Vec;
use checker::gate::{Gate, Host};
use translator::{CTX, CTX_END};

/// Guest address of the top of the initial stack, and its size.
const STACK_TOP: u64 = 0xF000_0000;
const STACK_SIZE: u64 = 1 << 20;

/// Guest address of two instructions that call `rt_sigreturn`: where a
/// signal handler returns to, unless the guest named a place of its own.
/// Linux has them in a page it maps into every program.
pub const SIGRETURN: u64 = CTX + 0x800;

/// A program in the tenant's region, ready to start.
pub struct Loaded {
    /// Guest address of the program's first instruction.
    pub entry: u64,
    /// Guest address of the initial stack pointer.
    pub stack: u64,
    /// Where the guest's memory can grow.
    pub memory: Memory,
}

/// Maps guest memory, each page once: a second `map` would empty it.
struct Pages {
    page: u64,
    mapped: BTreeSet<u64>,
}

impl Pages {
    /// Give the guest memory at guest addresses `g..g + len`.
    fn map<H: Host>(&mut self, gate: &mut Gate<H>, g: u64, len: u64) -> Option<()> {
        let end = g.checked_add(len)?.checked_next_multiple_of(self.page)?;
        for p in g / self.page..end / self.page {
            if self.mapped.insert(p) && !gate.map(p * self.page, self.page) {
                return None;
            }
        }
        Some(())
    }
}

/// Copy `bytes` to guest address `g`. The gate writes eight bytes at a
/// time, so the last few are written together with what is next to them.
pub(crate) fn put<H: Host>(gate: &mut Gate<H>, g: u64, bytes: &[u8]) -> Option<()> {
    let word = |b: &[u8]| b.try_into().ok().map(u64::from_le_bytes);
    let mut at = g;
    let mut chunks = bytes.chunks_exact(8);
    for c in &mut chunks {
        gate.write(at, word(c)?).then_some(())?;
        at = at.checked_add(8)?;
    }
    let rest = chunks.remainder();
    if rest.is_empty() {
        return Some(());
    }
    if bytes.len() >= 8 {
        // The last eight bytes again, of which the first few are written
        // already.
        let from = bytes.len() - 8;
        return gate
            .write(g.checked_add(from as u64)?, word(&bytes[from..])?)
            .then_some(());
    }
    // Fewer than eight bytes: with what follows them, or, at the end of
    // memory, with what comes before.
    let n = rest.len();
    if let Some(old) = gate.read(at) {
        let mut b = old.to_le_bytes();
        b[..n].copy_from_slice(rest);
        return gate.write(at, u64::from_le_bytes(b)).then_some(());
    }
    let start = at.checked_add(n as u64)?.checked_sub(8)?;
    let mut b = gate.read(start)?.to_le_bytes();
    b[8 - n..].copy_from_slice(rest);
    gate.write(start, u64::from_le_bytes(b)).then_some(())
}

/// Load the program `file`, to be started with the arguments `args` (the
/// first is the program's name) and the environment `env` (`NAME=VALUE`).
/// `page` is the host's page size, in which memory can be mapped.
/// `guest_page` is the page size the guest is told: a multiple of the
/// host's. The guest's own requests for memory come in pages of that size.
pub fn load<H: Host>(
    gate: &mut Gate<H>,
    file: &[u8],
    args: &[&str],
    env: &[&str],
    page: u64,
    guest_page: u64,
) -> Result<Loaded, String> {
    let no_memory = || String::from("no memory for the program in the tenant's region");
    let mut pages = Pages {
        page,
        mapped: BTreeSet::new(),
    };
    // The context block and the table of jumps, the program, the stack.
    pages.map(gate, CTX, CTX_END - CTX).ok_or_else(no_memory)?;
    // mov x8, #139; svc #0
    let sigreturn: [u32; 2] = [0xD280_1168, 0xD400_0001];
    for (i, w) in sigreturn.iter().enumerate() {
        put(gate, SIGRETURN + 4 * i as u64, &w.to_le_bytes()).ok_or_else(no_memory)?;
    }
    let image = elf::parse(file, CTX_END, STACK_TOP - STACK_SIZE)?;
    let mut end = CTX_END;
    for s in &image.segments {
        end = end.max(s.addr + s.mem_size);
        pages.map(gate, s.addr, s.mem_size).ok_or_else(no_memory)?;
        put(gate, s.addr, &s.data).ok_or_else(no_memory)?;
    }
    pages
        .map(gate, STACK_TOP - STACK_SIZE, STACK_SIZE)
        .ok_or_else(no_memory)?;
    let stack = initial_stack(gate, args, env, guest_page)
        .ok_or_else(|| String::from("the initial stack does not fit"))?;
    Ok(Loaded {
        entry: image.entry,
        stack,
        // The guest's memory grows between the program and the stack, with
        // a page that stays empty below the stack.
        memory: Memory::new(guest_page, end, STACK_TOP - STACK_SIZE - guest_page),
    })
}

/// What Linux puts on a new program's stack: argument count, argument and
/// environment pointers, and the auxiliary vector. Returns the guest stack
/// pointer.
fn initial_stack<H: Host>(
    gate: &mut Gate<H>,
    args: &[&str],
    env: &[&str],
    page: u64,
) -> Option<u64> {
    let mut top = STACK_TOP;
    // 16 bytes for AT_RANDOM. They are not random yet.
    top -= 16;
    let random = top;
    put(gate, random, &[0x5a; 16])?;
    // The strings, each with a zero byte behind it, and then the words
    // that point at them.
    let mut string = |gate: &mut Gate<H>, s: &str| -> Option<u64> {
        top = top.checked_sub(s.len() as u64 + 1)?;
        put(gate, top, s.as_bytes())?;
        put(gate, top + s.len() as u64, &[0])?;
        Some(top)
    };
    let mut words = Vec::new();
    words.push(args.len() as u64);
    for a in args {
        words.push(string(gate, a)?);
    }
    words.push(0);
    for e in env {
        words.push(string(gate, e)?);
    }
    words.push(0);
    // The auxiliary vector: AT_HWCAP, AT_PAGESZ, AT_RANDOM, AT_NULL.
    words.extend([16, crate::HWCAP, 6, page, 25, random, 0, 0]);
    let sp = top.checked_sub(8 * words.len() as u64)? / 16 * 16;
    if sp < STACK_TOP - STACK_SIZE {
        return None;
    }
    for (i, w) in words.iter().enumerate() {
        gate.write(sp + 8 * i as u64, *w).then_some(())?;
    }
    Some(sp)
}
