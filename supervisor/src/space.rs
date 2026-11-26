//! The translated code of one sandbox.
//!
//! Untrusted. Each sandbox has its own code cache, and so its own stubs,
//! its own table of translated blocks, and its own idea of which memory
//! code may be translated from.

use crate::Stop;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use checker::gate::{Gate, Host};
use checker::{DATA_SIZE, Layout};
use translator::{CTX_NEXT, Entries};

/// A block of translated code.
struct Span {
    /// Guest address of its first instruction.
    pc: u64,
    /// For each guest instruction, the index of the first word of its code.
    starts: Vec<u32>,
    /// How many words it has.
    len: u32,
}

/// Stretches of addresses that do not touch each other.
#[derive(Default)]
pub struct Ranges(BTreeMap<u64, u64>);

impl Ranges {
    /// Take `lo..hi` out.
    pub fn remove(&mut self, lo: u64, hi: u64) {
        // The stretches that reach into `lo..hi` begin before `hi`.
        let hit: Vec<(u64, u64)> = self
            .0
            .range(..hi)
            .filter(|(_, end)| **end > lo)
            .map(|(a, b)| (*a, *b))
            .collect();
        for (a, b) in hit {
            self.0.remove(&a);
            if a < lo {
                self.0.insert(a, lo);
            }
            if b > hi {
                self.0.insert(hi, b);
            }
        }
    }

    /// Put `lo..hi` in.
    pub fn add(&mut self, lo: u64, hi: u64) {
        if lo < hi {
            self.remove(lo, hi);
            self.0.insert(lo, hi);
        }
    }

    /// Is `a` in one of the stretches?
    pub fn contains(&self, a: u64) -> bool {
        self.0
            .range(..=a)
            .next_back()
            .is_some_and(|(_, end)| a < *end)
    }

    pub fn clear(&mut self) {
        self.0.clear();
    }
}

pub struct Space {
    code_base: u64,
    /// The stubs through which blocks leave for the nucleus.
    entries: Entries,
    /// The stub the nucleus comes back to.
    restore: u64,
    /// Next free address of the code cache, and the first one behind the
    /// stubs.
    next: u64,
    first: u64,
    /// Guest address of a block's first instruction to its address in the
    /// code cache.
    blocks: BTreeMap<u64, u64>,
    /// The blocks by their address in the code cache, to find the guest
    /// instruction that a piece of translated code belongs to.
    spans: BTreeMap<u64, Span>,
    /// The stub a thread is sent to after a fault in translated code, and
    /// the address behind it.
    fault_stub: (u64, u64),
    /// The memory code may be translated from, if that is not all of it:
    /// the address space of an application, where the kernel in the
    /// sandbox says which pages are code.
    pub executable: Option<Ranges>,
    /// Nobody uses the sandbox at present. It can be handed out again.
    pub free: bool,
}

impl Space {
    /// The translation state of a sandbox whose entry slot is the first
    /// word of the code cache. Installs the stubs through which translated
    /// code enters the nucleus and comes back.
    pub fn new<H: Host>(layout: &Layout, gate: &mut Gate<H>) -> Result<Space, Stop> {
        let slot = layout.code_base;
        let mut s = Space {
            code_base: layout.code_base,
            entries: Entries {
                syscall: 0,
                resolve: 0,
                unsupported: 0,
                emulate: 0,
            },
            restore: 0,
            next: slot + 4,
            first: 0,
            blocks: BTreeMap::new(),
            spans: BTreeMap::new(),
            fault_stub: (0, 0),
            executable: None,
            free: false,
        };
        let at = s.next;
        s.entries.syscall = s.place(gate, &translator::save_stub(at, 0, slot))?;
        let at = s.next;
        s.entries.resolve = s.place(gate, &translator::save_stub(at, 1, slot))?;
        let at = s.next;
        s.entries.unsupported = s.place(gate, &translator::save_stub(at, 2, slot))?;
        let at = s.next;
        s.entries.emulate = s.place(gate, &translator::save_stub(at, 3, slot))?;
        let at = s.next;
        s.place(gate, &translator::save_stub(at, 4, slot))?;
        s.fault_stub = (at, s.next);
        s.restore = s.place(gate, &translator::restore_stub())?;
        s.first = s.next;
        Ok(s)
    }

    /// Install `words` at the next free address of the code cache.
    fn place<H: Host>(&mut self, gate: &mut Gate<H>, words: &[u32]) -> Result<u64, Stop> {
        let at = self.next;
        for (i, w) in words.iter().enumerate() {
            if !gate.install(at + 4 * i as u64, *w) {
                return Err(Stop::Refused { at, word: *w });
            }
        }
        self.next = at + 4 * words.len() as u64;
        Ok(at)
    }

    /// The guest instruction word at guest address `g`, if there is memory
    /// that code may be translated from.
    pub fn code<H: Host>(&self, gate: &Gate<H>, g: u64) -> Option<u32> {
        if self.executable.as_ref().is_some_and(|x| !x.contains(g)) {
            return None;
        }
        read_u32(gate, g)
    }

    /// Is there a translation of the block at guest address `pc`?
    pub fn translated(&self, pc: u64) -> bool {
        self.blocks.contains_key(&pc)
    }

    /// The code-cache address of the block for guest address `pc`,
    /// translating and installing it first if there is none yet.
    fn block<H: Host>(&mut self, gate: &mut Gate<H>, pc: u64) -> Result<u64, Stop> {
        if pc >= DATA_SIZE || pc % 4 != 0 {
            return Err(Stop::BadJump { pc });
        }
        if let Some(a) = self.blocks.get(&pc) {
            return Ok(*a);
        }
        let (words, starts) = {
            let this = &*self;
            translator::translate_block(&mut |g| this.code(gate, g), pc, this.next, &this.entries)
        };
        let at = self.place(gate, &words)?;
        self.blocks.insert(pc, at);
        let len = words.len() as u32;
        self.spans.insert(at, Span { pc, starts, len });
        Ok(at)
    }

    /// Drop the translations of the guest code at `addr..addr + len`: the
    /// memory there is no longer what they were made from. No thread is in
    /// the middle of a block while the supervisor runs, so none is in use.
    /// Their words stay in the code cache, out of reach.
    pub fn forget(&mut self, addr: u64, len: u64) {
        let end = addr.saturating_add(len);
        let from = addr.saturating_sub(4 * translator::MAX_BLOCK as u64);
        let stale: Vec<u64> = self
            .blocks
            .range(from..end)
            .filter(|(pc, at)| {
                let count = self.spans.get(*at).map_or(1, |s| s.starts.len() as u64);
                **pc + 4 * count > addr
            })
            .map(|(pc, _)| *pc)
            .collect();
        for pc in stale {
            self.blocks.remove(&pc);
        }
    }

    /// Drop every translation, and use the code cache again from its
    /// start, behind the stubs: nothing of what was translated is in use.
    /// Only for a sandbox that no thread is in, nor has registers saved
    /// for: an address space that its kernel has given back. Otherwise a
    /// sandbox that is handed out again and again, once for each process
    /// of a container, would fill its code cache with what the processes
    /// before it ran.
    pub fn forget_all(&mut self) {
        self.blocks.clear();
        self.spans.clear();
        self.next = self.first;
    }

    /// The stub to send a thread to after a fault in translated code: its
    /// code-cache address, and the address behind it. It saves the thread
    /// as the fault left it and enters the nucleus.
    pub fn fault_stub(&self) -> (u64, u64) {
        self.fault_stub
    }

    /// The guest address of the instruction whose translated code has the
    /// code-cache address `at` in it.
    pub fn guest_pc(&self, at: u64) -> Option<u64> {
        let (start, span) = self.spans.range(..=at).next_back()?;
        let word = u32::try_from((at - start) / 4).ok()?;
        if word >= span.len {
            return None;
        }
        let i = span.starts.partition_point(|s| *s <= word).checked_sub(1)?;
        Some(span.pc + 4 * i as u64)
    }

    /// Have the restore stub continue in the block for guest address `pc`.
    /// Returns the code-cache address to enter the sandbox at.
    pub fn continue_at<H: Host>(&mut self, gate: &mut Gate<H>, pc: u64) -> Result<u64, Stop> {
        let at = self.block(gate, pc)?;
        if !gate.write(CTX_NEXT, (at - self.code_base) / 4) {
            return Err(Stop::Denied);
        }
        Ok(self.restore)
    }
}

/// The four bytes at guest address `g`.
pub fn read_u32<H: Host>(gate: &Gate<H>, g: u64) -> Option<u32> {
    // The gate reads eight bytes. For the last word of a stretch of
    // memory, take it as the upper half of the eight bytes before.
    match gate.read(g) {
        Some(v) => Some(v as u32),
        None => gate.read(g.checked_sub(4)?).map(|v| (v >> 32) as u32),
    }
}
