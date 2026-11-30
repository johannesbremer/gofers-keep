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
use translator::{CTX_FUEL, CTX_NEXT, Entries, JUMPS, JUMPS_SIZE, NO_JUMP, jump_slot};

/// A block of translated code.
struct Span {
    /// Guest address of its first instruction.
    pc: u64,
    /// For each guest instruction, the index of the first word of its code.
    starts: Vec<u32>,
    /// The guest's instruction words it was made from. One less than
    /// `starts` if there was no memory for the last.
    source: Vec<u32>,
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

    /// Is all of `lo..hi` in one of the stretches?
    pub fn covers(&self, lo: u64, hi: u64) -> bool {
        self.0
            .range(..=lo)
            .next_back()
            .is_some_and(|(_, end)| hi <= *end)
    }

    pub fn clear(&mut self) {
        self.0.clear();
    }
}

/// How many jumps that translated code counts a thread makes before it
/// comes back to the nucleus by itself: blocks jump to each other without
/// it, and count the jumps that do not go forward and the ones through a
/// register. Some tens of microseconds: an entry costs about as much as a
/// few hundred blocks, and the guest's timer goes on at entries only.
pub const FUEL: u64 = 1 << 12;

/// How many blocks a sandbox remembers that were asked for last. A power
/// of two.
const RECENT: usize = 1 << 16;

/// How far into the code cache blocks go. Their jumps to the stubs and to
/// each other are `b`, which reaches 128 MiB either way: when the cache
/// would grow past that, it is used again from its start. A JIT compiler
/// gets there, as its code is translated anew each time it changes. The
/// rest of the 1 MiB is room for the last block.
const REACH: u64 = (1 << 27) - (1 << 20);
/// No block: no guest address is this one.
const NONE: (u64, u64) = (u64::MAX, 0);

/// Where the block at guest address `pc` is remembered.
fn place_of(pc: u64) -> usize {
    (pc >> 2) as usize & (RECENT - 1)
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
    /// The exits of blocks that jump straight to the block for a guest
    /// address, by that address: where each is in the code cache, and the
    /// word that was there before, which enters the nucleus.
    linked: BTreeMap<u64, Vec<(u64, u32)>>,
    /// The exits of blocks to guest addresses that no block is there for
    /// yet, the same way: they enter the nucleus.
    unlinked: BTreeMap<u64, Vec<(u64, u32)>>,
    /// The table of jumps in the guest's memory has been written: every
    /// entry is for a block that is there, or for none.
    jumps: bool,
    /// The blocks that were asked for last, to find them without the
    /// search: a block's guest address and its address in the code cache,
    /// at a place that the guest address gives. Nothing is here that is
    /// not in `blocks`.
    recent: Vec<(u64, u64)>,
    /// The memory code may be translated from, if that is not all of it:
    /// the address space of an application, where the kernel in the
    /// sandbox says which pages are code.
    pub executable: Option<Ranges>,
    /// A jump through a register did not find this guest address in the
    /// table of jumps: it is put there when the thread goes on at it.
    jumped: Option<u64>,
    /// Nobody uses the sandbox at present. It can be handed out again.
    pub free: bool,
    /// How many blocks were translated, and how many were dropped one by
    /// one because the code they were made from changed.
    pub made: u64,
    pub dropped: u64,
    /// How many instructions of the guest's were translated, and into
    /// how many words.
    pub instructions: u64,
    pub words: u64,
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
                jump: 0,
            },
            restore: 0,
            next: slot + 4,
            first: 0,
            blocks: BTreeMap::new(),
            spans: BTreeMap::new(),
            linked: BTreeMap::new(),
            unlinked: BTreeMap::new(),
            jumps: false,
            recent: alloc::vec![NONE; RECENT],
            fault_stub: (0, 0),
            executable: None,
            jumped: None,
            free: false,
            made: 0,
            dropped: 0,
            instructions: 0,
            words: 0,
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
        let at = s.next;
        s.entries.jump = s.place(gate, &translator::save_stub(at, 5, slot))?;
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
        self.recent[place_of(pc)].0 == pc || self.blocks.contains_key(&pc)
    }

    /// The code-cache address of the block for guest address `pc`,
    /// translating and installing it first if there is none yet.
    fn block<H: Host>(&mut self, gate: &mut Gate<H>, pc: u64) -> Result<u64, Stop> {
        if pc >= DATA_SIZE || pc % 4 != 0 {
            return Err(Stop::BadJump { pc });
        }
        let recent = self.recent[place_of(pc)];
        if recent.0 == pc {
            return Ok(recent.1);
        }
        if let Some(a) = self.blocks.get(&pc) {
            self.recent[place_of(pc)] = (pc, *a);
            return Ok(*a);
        }
        if self.next - self.code_base > REACH {
            self.forget_all();
        }
        let mut source = Vec::with_capacity(translator::MAX_BLOCK);
        let block = {
            let this = &*self;
            let mut read = |g| {
                let w = this.code(gate, g);
                source.extend(w);
                w
            };
            translator::translate_block(&mut read, pc, this.next, &this.entries)
        };
        let at = self.place(gate, &block.words)?;
        self.made += 1;
        self.instructions += block.starts.len() as u64;
        self.words += block.words.len() as u64;
        self.blocks.insert(pc, at);
        self.recent[place_of(pc)] = (pc, at);
        let len = block.words.len() as u32;
        let starts = block.starts;
        let span = Span {
            pc,
            starts,
            source,
            len,
        };
        self.spans.insert(at, span);
        // The block's exits to addresses that are known: each jumps
        // straight to the block for its address if there is one, and
        // enters the nucleus until there is.
        for (index, to) in block.exits {
            let site = at + 4 * index as u64;
            let before = block.words[index as usize];
            self.unlinked.entry(to).or_default().push((site, before));
            if let Some(target) = self.blocks.get(&to).copied() {
                self.link(gate, to, target);
            }
        }
        // And the exits that waited for this block.
        self.link(gate, pc, at);
        Ok(at)
    }

    /// Make the exits that go on at guest address `pc` jump straight to
    /// the block for it, at `at`. The checker has its say on each jump, as
    /// on every word.
    fn link<H: Host>(&mut self, gate: &mut Gate<H>, pc: u64, at: u64) {
        let Some(exits) = self.unlinked.remove(&pc) else {
            return;
        };
        let linked = self.linked.entry(pc).or_default();
        for (site, before) in exits {
            if gate.install(site, translator::jump(site, at)) {
                linked.push((site, before));
            }
        }
    }

    /// The guest code at `addr..addr + len` may have changed, or may be
    /// code no longer. Drop the translations of what is no longer what
    /// they were made from; a block whose instructions are all as they
    /// were stays, with the jumps to it. A program that writes code says
    /// so for whole lines of the instruction cache, and a kernel in the
    /// sandbox maps whole pages anew, and most blocks there are as before.
    ///
    /// No thread is in the middle of a block while the supervisor runs,
    /// so none that is dropped is in use. Their words stay in the code
    /// cache, out of reach: the exits of other blocks that jumped
    /// straight to them enter the nucleus again.
    pub fn forget<H: Host>(&mut self, gate: &mut Gate<H>, addr: u64, len: u64) {
        let end = addr.saturating_add(len);
        let from = addr.saturating_sub(4 * translator::MAX_BLOCK as u64);
        let stale: Vec<u64> = self
            .blocks
            .range(from..end)
            .filter(|(pc, at)| {
                let Some(span) = self.spans.get(*at) else {
                    return true;
                };
                let count = span.starts.len();
                let behind = **pc + 4 * count as u64;
                if behind <= addr {
                    return false;
                }
                // Most blocks lie in one stretch of code, which need not
                // be asked about for each of their words.
                let code = self.executable.as_ref().is_none_or(|x| x.covers(**pc, behind));
                (0..count).any(|i| {
                    let g = **pc + 4 * i as u64;
                    let now = if code { read_u32(gate, g) } else { self.code(gate, g) };
                    now != span.source.get(i).copied()
                })
            })
            .map(|(pc, _)| *pc)
            .collect();
        for pc in stale {
            self.dropped += 1;
            self.blocks.remove(&pc);
            if self.recent[place_of(pc)].0 == pc {
                self.recent[place_of(pc)] = NONE;
            }
            for (site, before) in self.linked.remove(&pc).unwrap_or_default() {
                if gate.install(site, before) {
                    self.unlinked.entry(pc).or_default().push((site, before));
                }
            }
            // Nor does a jump through a register find it any more. If the
            // table cannot be written, it is written anew before it is
            // next used.
            if self.jumps && gate.read(jump_slot(pc)) == Some(pc) {
                self.jumps = self.no_jump(gate, jump_slot(pc));
            }
        }
    }

    /// Make the entry at `slot` of the table of jumps one for no block: a
    /// jump that finds it enters the nucleus. Says whether it could.
    fn no_jump<H: Host>(&self, gate: &mut Gate<H>, slot: u64) -> bool {
        gate.write(slot, NO_JUMP)
            && gate.write(slot + 8, (self.entries.resolve - self.code_base) / 4)
    }

    /// Drop every translation, and use the code cache again from its
    /// start, behind the stubs. While the supervisor runs, no thread is in
    /// translated code, and what is kept of a thread names guest addresses
    /// only: each goes on through `continue_at`, which translates its
    /// block anew. For an address space that its kernel has given back,
    /// so that a sandbox that is handed out again and again, once for
    /// each process of a container, does not fill its code cache with
    /// what the processes before it ran; and when the code cache has
    /// grown as far as its jumps reach.
    pub fn forget_all(&mut self) {
        self.blocks.clear();
        self.spans.clear();
        self.linked.clear();
        self.unlinked.clear();
        self.jumps = false;
        self.jumped = None;
        self.recent.fill(NONE);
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

    /// A jump through a register to guest address `pc` entered the
    /// nucleus.
    pub fn jumped(&mut self, pc: u64) {
        self.jumped = Some(pc);
    }

    /// Have the restore stub continue in the block for guest address `pc`.
    /// Returns the code-cache address to enter the sandbox at.
    pub fn continue_at<H: Host>(&mut self, gate: &mut Gate<H>, pc: u64) -> Result<u64, Stop> {
        let at = self.block(gate, pc)?;
        let index = (at - self.code_base) / 4;
        if !gate.write(CTX_NEXT, index) || !gate.write(CTX_FUEL, FUEL) {
            return Err(Stop::Denied);
        }
        // The table of jumps: empty at first. Fresh memory is an empty
        // table, but for the entry of the address 0.
        if !self.jumps {
            self.jumps = true;
            if !gate.map(JUMPS, JUMPS_SIZE) || !self.no_jump(gate, JUMPS) {
                return Err(Stop::Denied);
            }
        }
        // A jump through a register that did not find this address there
        // finds it the next time. Addresses that are reached in other
        // ways only would take the places of those.
        if self.jumped.take() == Some(pc) {
            let slot = jump_slot(pc);
            if !gate.write(slot, pc) || !gate.write(slot + 8, index) {
                return Err(Stop::Denied);
            }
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
