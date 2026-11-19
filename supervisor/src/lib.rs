//! The supervisor: decides what happens when sandboxed code enters the
//! nucleus. It finds or translates the block for the guest address to
//! continue at, and emulates the guest's system calls.
//!
//! The supervisor is untrusted. It has no `unsafe` and acts on the system
//! only through the [`Gate`] it is handed: `install` for the code cache,
//! `read`, `write`, `output`, `map` and `unmap` for the tenant's region.
//! Where sandboxed code goes on is its proposal; the gate's `resume`
//! decides. A bug here breaks the guest program and nothing else.
//!
//! The crate has no standard library (`no_std`), so the gate is not only
//! the one way it is meant to reach the system but the one way it can:
//! there are no files, no network, no clock and no threads to call. For
//! the same reason what it does depends on nothing but the calls made on
//! it and the gate's answers, so a run can be repeated exactly.
//!
//! The guest's registers are not handed to the supervisor. Translated code
//! saves them into the context block in the tenant's region before it
//! enters the nucleus, and the supervisor reads and writes them there.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod elf;
pub mod loader;
pub mod memory;

use alloc::collections::BTreeMap;
use checker::gate::{Gate, Host};
use checker::{DATA_SIZE, Layout};
pub use loader::{Loaded, load};
pub use memory::Memory;
use translator::{CTX_KIND, CTX_NEXT, CTX_PC, Entries, slot};

/// Why sandboxed code stopped.
#[derive(Debug, PartialEq)]
pub enum Stop {
    /// The program called `exit`.
    Exit(i32),
    /// A load, store or instruction of the sandbox faulted. `addr` is the
    /// address it touched, as a guest address if it lies in the region or
    /// its guard zone. Reported by the host layer, not by the supervisor.
    Fault {
        signal: i32,
        addr: u64,
        in_region: bool,
    },
    /// The program reached an instruction the translator does not know, or
    /// an address without memory.
    Unsupported { pc: u64, word: Option<u32> },
    /// The program jumped to something that is not a guest code address.
    BadJump { pc: u64 },
    /// The translator emitted a word the checker refuses, for code-cache
    /// address `at`. A bug of the translator; the word was not installed.
    Refused { at: u64, word: u32 },
    /// The gate did not let sandboxed code go on as the supervisor
    /// proposed. A bug of the supervisor.
    Denied,
}

pub struct Supervisor {
    code_base: u64,
    /// The stubs through which blocks leave for the nucleus.
    entries: Entries,
    /// The stub the nucleus comes back to.
    restore: u64,
    /// Next free address of the code cache.
    next: u64,
    /// Guest address of a block's first instruction to its address in the
    /// code cache.
    blocks: BTreeMap<u64, u64>,
    /// The guest's address space.
    memory: Memory,
}

impl Supervisor {
    /// A supervisor for a sandbox whose entry slot is the first word of
    /// the code cache. Installs the stubs through which translated code
    /// enters the nucleus and comes back. `memory` says where the guest's
    /// memory can grow.
    pub fn new<H: Host>(
        layout: &Layout,
        gate: &mut Gate<H>,
        memory: Memory,
    ) -> Result<Supervisor, Stop> {
        let slot = layout.code_base;
        let mut s = Supervisor {
            code_base: layout.code_base,
            entries: Entries {
                syscall: 0,
                resolve: 0,
                unsupported: 0,
            },
            restore: 0,
            next: slot + 4,
            blocks: BTreeMap::new(),
            memory,
        };
        let at = s.next;
        s.entries.syscall = s.place(gate, &translator::save_stub(at, 0, slot))?;
        let at = s.next;
        s.entries.resolve = s.place(gate, &translator::save_stub(at, 1, slot))?;
        let at = s.next;
        s.entries.unsupported = s.place(gate, &translator::save_stub(at, 2, slot))?;
        s.restore = s.place(gate, &translator::restore_stub())?;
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

    /// The guest instruction word at guest address `g`.
    fn read_u32<H: Host>(gate: &Gate<H>, g: u64) -> Option<u32> {
        // The gate reads eight bytes. For the last word of a stretch of
        // memory, take it as the upper half of the eight bytes before.
        match gate.read(g) {
            Some(v) => Some(v as u32),
            None => gate.read(g.checked_sub(4)?).map(|v| (v >> 32) as u32),
        }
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
        let words = translator::translate(
            &mut |g| Self::read_u32(gate, g),
            pc,
            self.next,
            &self.entries,
        );
        let at = self.place(gate, &words)?;
        self.blocks.insert(pc, at);
        Ok(at)
    }

    /// Have the restore stub continue in the block for guest address `pc`.
    /// Returns the code-cache address to enter the sandbox at.
    fn continue_at<H: Host>(&mut self, gate: &mut Gate<H>, pc: u64) -> Result<u64, Stop> {
        let at = self.block(gate, pc)?;
        if !gate.write(CTX_NEXT, (at - self.code_base) / 4) {
            return Err(Stop::Denied);
        }
        Ok(self.restore)
    }

    /// Where to enter the sandbox to start the program at guest address
    /// `entry`.
    pub fn start<H: Host>(&mut self, gate: &mut Gate<H>, entry: u64) -> Result<u64, Stop> {
        self.continue_at(gate, entry)
    }

    /// Emulate the guest's system call. Its registers are in the context
    /// block, and the result goes into the slot of `x0`.
    fn syscall<H: Host>(&mut self, gate: &mut Gate<H>) -> Result<(), Stop> {
        const EBADF: u64 = 9;
        const EFAULT: u64 = 14;
        const ENOSYS: u64 = 38;
        const ENOTTY: u64 = 25;
        let reg = |r: u32| gate.read(slot(r)).ok_or(Stop::Denied);
        let (nr, a0, a1, a2, a3) = (reg(8)?, reg(0)?, reg(1)?, reg(2)?, reg(3)?);
        let result = match nr {
            // writev(fd, iov, iovcnt): one write per piece, until one comes
            // up short
            66 => {
                if a0 != 1 && a0 != 2 {
                    EBADF.wrapping_neg()
                } else {
                    let mut total: u64 = 0;
                    let mut result = None;
                    for i in 0..a2.min(1024) {
                        let entry = a1.wrapping_add(16 * i);
                        let piece = gate.read(entry).zip(gate.read(entry.wrapping_add(8)));
                        let Some((base, len)) = piece else {
                            result = Some(EFAULT.wrapping_neg());
                            break;
                        };
                        let len = len.min(1 << 30);
                        match gate.output(a0 as u32, base, len) {
                            Some(n) if n <= len => {
                                total += n;
                                if n < len {
                                    break;
                                }
                            }
                            // An error from the host, or no memory there.
                            Some(e) => {
                                result = Some(e);
                                break;
                            }
                            None => {
                                result = Some(EFAULT.wrapping_neg());
                                break;
                            }
                        }
                    }
                    // Like Linux: what was written counts, if anything was.
                    match result {
                        Some(e) if total == 0 => e,
                        _ => total,
                    }
                }
            }
            // set_tid_address(tidptr): the thread's id. There is one thread.
            96 => 1,
            // ioctl: standard output is not a terminal, as far as the
            // guest can tell.
            29 => ENOTTY.wrapping_neg(),
            // write(fd, buf, count), to standard output and standard error
            64 => {
                if a0 != 1 && a0 != 2 {
                    EBADF.wrapping_neg()
                } else {
                    gate.output(a0 as u32, a1, a2.min(1 << 30))
                        .unwrap_or(EFAULT.wrapping_neg())
                }
            }
            // exit, exit_group
            93 | 94 => return Err(Stop::Exit(a0 as i32)),
            // Memory: brk, munmap, mmap, mprotect. madvise is advice, and
            // not taking it is allowed.
            214 => self.memory.brk(gate, a0),
            215 => self.memory.munmap(gate, a0, a1),
            222 => self.memory.mmap(gate, a0, a1, a2, a3),
            226 => self.memory.mprotect(gate, a0, a1, a2),
            233 => 0,
            _ => ENOSYS.wrapping_neg(),
        };
        if !gate.write(slot(0), result) {
            return Err(Stop::Denied);
        }
        Ok(())
    }

    /// Sandboxed code has entered the nucleus. Propose the code-cache
    /// address at which it goes on.
    pub fn entered<H: Host>(&mut self, gate: &mut Gate<H>) -> Result<u64, Stop> {
        // Why it entered and where it wants to continue. The sandbox wrote
        // both, so they can be anything.
        let kind = gate.read(CTX_KIND).ok_or(Stop::Denied)?;
        let pc = gate.read(CTX_PC).ok_or(Stop::Denied)?;
        match kind {
            0 => self.syscall(gate)?,
            1 => {}
            _ => {
                return Err(Stop::Unsupported {
                    pc,
                    word: Self::read_u32(gate, pc),
                });
            }
        }
        self.continue_at(gate, pc)
    }
}
