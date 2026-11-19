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
pub mod emulate;
pub mod loader;
pub mod memory;
pub mod signals;
pub mod threads;

use alloc::collections::BTreeMap;
use checker::gate::{Gate, Host};
use checker::{DATA_SIZE, Layout};
pub use loader::{Loaded, load};
pub use memory::Memory;
use threads::{Threads, Wait};
use translator::{CTX_KIND, CTX_NEXT, CTX_PC, CTX_SP, Entries, slot};

/// Why sandboxed code stopped.
#[derive(Debug, PartialEq)]
pub enum Stop {
    /// The program called `exit`.
    Exit(i32),
    /// A load, store or instruction of the sandbox faulted, and the guest
    /// has no handler for it. `addr` is the address it touched, as a guest
    /// address if it lies in the region or its guard zone.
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
    /// Every thread of the program waits, and none of them for a time.
    Deadlock,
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
    /// The blocks by their address in the code cache, to find the guest
    /// instruction that a piece of translated code belongs to.
    spans: BTreeMap<u64, Span>,
    /// The stub a thread is sent to after a fault in translated code, and
    /// the address behind it.
    fault_stub: (u64, u64),
    /// The fault the host layer reported, until the thread arrives from the
    /// fault stub.
    fault: Option<Fault>,
    /// The guest's address space.
    memory: Memory,
    /// The guest's system calls, if they are to be noted: number, the first
    /// four arguments, result.
    pub trace: Option<alloc::vec::Vec<(u64, [u64; 4], u64)>>,
    /// The guest's threads, and its time.
    threads: Threads,
    /// What the guest asked to be done on each signal: handler, flags,
    /// restorer, mask. Signals are not delivered yet.
    actions: alloc::vec::Vec<[u64; 4]>,
    /// The state of the generator behind `getrandom`. Not random.
    random: u64,
    /// The guest's open descriptors, apart from the three standard streams.
    files: BTreeMap<u64, File>,
}

/// A block of translated code.
struct Span {
    /// Guest address of its first instruction.
    pc: u64,
    /// For each guest instruction, the index of the first word of its code.
    starts: alloc::vec::Vec<u32>,
    /// How many words it has.
    len: u32,
}

/// A fault in translated code, as the host layer saw it.
#[derive(Clone, Copy, Debug)]
pub struct Fault {
    /// The host's signal.
    pub signal: i32,
    /// The address that was touched: a guest address if it lies in the
    /// region or its guard zone.
    pub addr: u64,
    pub in_region: bool,
    /// Code-cache address of the instruction that faulted.
    pub pc: u64,
}

/// What a descriptor of the guest stands for.
enum File {
    /// A poller (`epoll`): for each descriptor it watches, the value to
    /// report when there is something to read there.
    Poller(BTreeMap<u64, u64>),
    /// A counter (`eventfd`): a write adds to it, a read takes it all.
    Counter(u64),
}

impl Outcome {
    /// `v` in place of 0, for a call that worked.
    fn map(self, v: u64) -> Outcome {
        match self {
            Outcome::Value(0) => Outcome::Value(v),
            other => other,
        }
    }
}

/// What a system call leads to.
enum Outcome {
    /// It returns this.
    Value(u64),
    /// The thread waits; what the call returns is decided when it is woken.
    Wait(Wait),
    /// It returns 0, and another thread gets its turn.
    Yield,
    /// The thread is over.
    ExitThread(i32),
    /// The program is over.
    Exit(i32),
    /// The thread goes on at this guest address, with the registers that
    /// are in the context block: nothing is returned.
    Jump(u64),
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
                emulate: 0,
            },
            restore: 0,
            next: slot + 4,
            blocks: BTreeMap::new(),
            spans: BTreeMap::new(),
            fault_stub: (0, 0),
            fault: None,
            memory,
            trace: None,
            threads: Threads::new(),
            actions: alloc::vec![[0; 4]; 65],
            random: 0x9E37_79B9_7F4A_7C15,
            files: BTreeMap::new(),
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
        let (words, starts) = translator::translate_block(
            &mut |g| Self::read_u32(gate, g),
            pc,
            self.next,
            &self.entries,
        );
        let at = self.place(gate, &words)?;
        self.blocks.insert(pc, at);
        let len = words.len() as u32;
        self.spans.insert(at, Span { pc, starts, len });
        Ok(at)
    }

    /// The stub to send a thread to after a fault in translated code: its
    /// code-cache address, and the address behind it. It saves the thread
    /// as the fault left it and enters the nucleus.
    pub fn fault_stub(&self) -> (u64, u64) {
        self.fault_stub
    }

    /// The host layer reports a fault in translated code. The thread is on
    /// its way to the fault stub.
    pub fn faulted(&mut self, fault: Fault) {
        self.fault = Some(fault);
    }

    /// The guest address of the instruction whose translated code has the
    /// code-cache address `at` in it.
    fn guest_pc(&self, at: u64) -> Option<u64> {
        let (start, span) = self.spans.range(..=at).next_back()?;
        let word = u32::try_from((at - start) / 4).ok()?;
        if word >= span.len {
            return None;
        }
        let i = span.starts.partition_point(|s| *s <= word).checked_sub(1)?;
        Some(span.pc + 4 * i as u64)
    }

    /// A thread faulted in translated code and came here through the fault
    /// stub, so its registers are in the context block as the fault left
    /// them. If the guest has a handler for the signal Linux would send,
    /// the thread goes on in it; the result is where. Otherwise the fault
    /// ends the program.
    fn fault<H: Host>(&mut self, gate: &mut Gate<H>) -> Result<u64, Stop> {
        // Without a report from the host layer, the guest came here by
        // itself.
        let fault = self.fault.take().ok_or(Stop::Denied)?;
        let stop = Stop::Fault {
            signal: fault.signal,
            addr: fault.addr,
            in_region: fault.in_region,
        };
        let pc = match self.guest_pc(fault.pc) {
            Some(pc) if fault.in_region => pc,
            _ => return Err(stop),
        };
        // Linux's signal for it: SIGILL for a word that is no instruction
        // (signal 4 on the host too), SIGSEGV for memory that is not there.
        let (signal, code) = if fault.signal == 4 { (4, 1) } else { (11, 1) };
        let action = self.actions[signal as usize];
        let t = self.threads.current();
        // A fault that the thread blocks or has no handler for ends the
        // program, as on Linux.
        if action[0] <= 1 || t.sigmask & (1 << (signal - 1)) != 0 {
            return Err(stop);
        }
        let (mask, altstack) = (t.sigmask, t.altstack);
        let mut registers = threads::save(gate).ok_or(Stop::Denied)?;
        let delivered = signals::deliver(
            gate,
            &mut registers,
            pc,
            signal,
            signals::Cause::Fault {
                code,
                addr: fault.addr,
            },
            &action,
            mask,
            &altstack,
            loader::SIGRETURN,
        );
        let Some((handler, mask)) = delivered else {
            return Err(stop);
        };
        threads::load(gate, &registers).ok_or(Stop::Denied)?;
        self.threads.current().sigmask = mask;
        Ok(handler)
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
    /// `entry`, with its stack pointer at guest address `stack`.
    pub fn start<H: Host>(
        &mut self,
        gate: &mut Gate<H>,
        entry: u64,
        stack: u64,
    ) -> Result<u64, Stop> {
        // The restore stub takes the stack pointer from the context block.
        if !gate.write(CTX_SP, stack) {
            return Err(Stop::Denied);
        }
        self.continue_at(gate, entry)
    }

    /// Write the four bytes `v` at guest address `addr`.
    fn put32<H: Host>(gate: &mut Gate<H>, addr: u64, v: u32) -> bool {
        // The gate writes eight bytes: keep the four next to them.
        match gate.read(addr) {
            Some(old) => gate.write(addr, old & !0xFFFF_FFFF | v as u64),
            None => match addr.checked_sub(4).and_then(|a| Some((a, gate.read(a)?))) {
                Some((a, old)) => gate.write(a, old & 0xFFFF_FFFF | (v as u64) << 32),
                None => false,
            },
        }
    }

    /// The time span at guest address `addr`, a `timespec`, in nanoseconds.
    fn timespec<H: Host>(gate: &Gate<H>, addr: u64) -> Option<u64> {
        let (sec, nsec) = (gate.read(addr)?, gate.read(addr.checked_add(8)?)?);
        Some(sec.saturating_mul(1_000_000_000).saturating_add(nsec))
    }

    /// A new descriptor for `file`.
    fn open(&mut self, file: File) -> u64 {
        let fd = (3..)
            .find(|fd| !self.files.contains_key(fd))
            .unwrap_or(u64::MAX);
        self.files.insert(fd, file);
        fd
    }

    /// The first descriptor that the poller `poller` watches and that has
    /// something to read, with the value to report for it.
    fn ready(&self, poller: u64) -> Option<u64> {
        let Some(File::Poller(watched)) = self.files.get(&poller) else {
            return None;
        };
        watched
            .iter()
            .find(|(fd, _)| matches!(self.files.get(fd), Some(File::Counter(n)) if *n > 0))
            .map(|(_, data)| *data)
    }

    /// Write one report of a poller at guest address `events`: something
    /// to read, and the value `data`.
    fn report<H: Host>(gate: &mut Gate<H>, events: u64, data: u64) -> bool {
        gate.write(events, 1) && gate.write(events.wrapping_add(8), data)
    }

    /// Something has become readable: threads that wait on a poller which
    /// watches it get their report and go on.
    fn wake_pollers<H: Host>(&mut self, gate: &mut Gate<H>) {
        for (poller, events) in self.threads.polling() {
            if let Some(data) = self.ready(poller) {
                let result = if Self::report(gate, events, data) {
                    1
                } else {
                    14u64.wrapping_neg()
                };
                self.threads.wake_poll(poller, events, result);
            }
        }
    }

    /// Emulate the guest's system call. Its registers are in the context
    /// block, and the result goes into the slot of `x0`. `pc` is where the
    /// guest goes on afterwards, unless the call says otherwise: the result
    /// is where it does.
    fn syscall<H: Host>(&mut self, gate: &mut Gate<H>, pc: u64) -> Result<u64, Stop> {
        const ENOENT: u64 = 2;
        const ESRCH: u64 = 3;
        const EBADF: u64 = 9;
        const EAGAIN: u64 = 11;
        const EFAULT: u64 = 14;
        const EINVAL: u64 = 22;
        const ENOTTY: u64 = 25;
        const ENOSYS: u64 = 38;
        /// Seconds from 1970 to the moment the guest's clock starts at.
        const EPOCH: u64 = 1_700_000_000;
        let err = |e: u64| Outcome::Value(e.wrapping_neg());
        let ok_or_fault = |ok: bool| {
            if ok {
                Outcome::Value(0)
            } else {
                Outcome::Value(EFAULT.wrapping_neg())
            }
        };
        let reg = |r: u32| gate.read(slot(r)).ok_or(Stop::Denied);
        let (nr, a0, a1, a2, a3, a4) = (reg(8)?, reg(0)?, reg(1)?, reg(2)?, reg(3)?, reg(4)?);
        let now = self.threads.clock;
        let tid = self.threads.current().tid;
        let outcome = match nr {
            // writev(fd, iov, iovcnt): one write per piece, until one comes
            // up short
            66 => {
                if a0 != 1 && a0 != 2 {
                    err(EBADF)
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
                    Outcome::Value(match result {
                        Some(e) if total == 0 => e,
                        _ => total,
                    })
                }
            }
            // fcntl(fd, command): the three standard streams are open, and
            // nothing else is. Their flags: none, and open for both ways.
            25 => match (a0, a1) {
                (0..=2, 1) => Outcome::Value(0),
                (0..=2, 3) => Outcome::Value(2),
                (0..=2, _) => err(EINVAL),
                _ => err(EBADF),
            },
            // ioctl: standard output is not a terminal, as far as the
            // guest can tell.
            29 => err(ENOTTY),
            // eventfd2(initial, flags): a counter
            19 => Outcome::Value(self.open(File::Counter(a0))),
            // epoll_create1(flags): a poller
            20 => Outcome::Value(self.open(File::Poller(BTreeMap::new()))),
            // epoll_ctl(poller, operation, fd, event): watch `fd`, or stop
            21 => match (a1, gate.read(a3.wrapping_add(8))) {
                (1 | 3, None) => err(EFAULT),
                (1 | 3, Some(data)) => match self.files.get_mut(&a0) {
                    Some(File::Poller(watched)) => {
                        watched.insert(a2, data);
                        Outcome::Value(0)
                    }
                    _ => err(EBADF),
                },
                (2, _) => match self.files.get_mut(&a0) {
                    Some(File::Poller(watched)) => {
                        watched.remove(&a2);
                        Outcome::Value(0)
                    }
                    _ => err(EBADF),
                },
                _ => err(EINVAL),
            },
            // epoll_pwait(poller, events, max, timeout in ms, ...): report
            // what can be read, or wait for it
            22 => match (self.files.get(&a0), self.ready(a0)) {
                (Some(File::Poller(_)), Some(data)) => {
                    if a2 as i32 > 0 && Self::report(gate, a1, data) {
                        Outcome::Value(1)
                    } else {
                        err(EFAULT)
                    }
                }
                (Some(File::Poller(_)), None) if a3 as i32 == 0 => Outcome::Value(0),
                (Some(File::Poller(_)), None) => Outcome::Wait(Wait::Poll {
                    poller: a0,
                    events: a1,
                    until: (a3 as i32 > 0)
                        .then(|| now.saturating_add((a3 as u32 as u64) * 1_000_000)),
                }),
                _ => err(EBADF),
            },
            // openat: there are no files yet.
            56 => err(ENOENT),
            // close
            57 => match self.files.remove(&a0) {
                Some(_) => Outcome::Value(0),
                None => err(EBADF),
            },
            // read(fd, buf, count): a counter gives its eight bytes and
            // starts again at 0
            63 => match self.files.get_mut(&a0) {
                Some(File::Counter(0)) => err(EAGAIN),
                Some(File::Counter(n)) if a2 >= 8 => {
                    let value = core::mem::take(n);
                    ok_or_fault(gate.write(a1, value)).map(8)
                }
                Some(_) => err(EINVAL),
                None => err(EBADF),
            },
            // write(fd, buf, count), to standard output and standard
            // error, or eight bytes to add to a counter
            64 => {
                if let Some(File::Counter(n)) = self.files.get_mut(&a0) {
                    match gate.read(a1) {
                        Some(add) if a2 >= 8 => {
                            *n = n.saturating_add(add);
                            self.wake_pollers(gate);
                            Outcome::Value(8)
                        }
                        Some(_) => err(EINVAL),
                        None => err(EFAULT),
                    }
                } else if a0 != 1 && a0 != 2 {
                    err(EBADF)
                } else {
                    Outcome::Value(
                        gate.output(a0 as u32, a1, a2.min(1 << 30))
                            .unwrap_or(EFAULT.wrapping_neg()),
                    )
                }
            }
            // exit: of the thread. exit_group: of the program.
            93 => Outcome::ExitThread(a0 as i32),
            94 => Outcome::Exit(a0 as i32),
            // set_tid_address(tidptr)
            96 => {
                self.threads.current().clear_tid = a0;
                Outcome::Value(tid)
            }
            // futex(addr, op, value, timeout): wait while the word at
            // `addr` is `value`, or wake those who wait there
            98 => match a1 & 0x7F {
                0 => match Self::read_u32(gate, a0) {
                    None => err(EFAULT),
                    Some(v) if v != a2 as u32 => err(EAGAIN),
                    Some(_) if a3 == 0 => Outcome::Wait(Wait::Futex {
                        addr: a0,
                        until: None,
                    }),
                    Some(_) => match Self::timespec(gate, a3) {
                        Some(ns) => Outcome::Wait(Wait::Futex {
                            addr: a0,
                            until: Some(now.saturating_add(ns)),
                        }),
                        None => err(EFAULT),
                    },
                },
                1 => Outcome::Value(self.threads.wake(a0, a2)),
                _ => err(ENOSYS),
            },
            // nanosleep(request, remaining)
            101 => match Self::timespec(gate, a0) {
                Some(ns) => Outcome::Wait(Wait::Sleep {
                    until: now.saturating_add(ns),
                }),
                None => err(EFAULT),
            },
            // clock_gettime(clock, time): the guest's own time. Clock 0 is
            // the time of day.
            113 => {
                let ns = now + if a0 == 0 { EPOCH * 1_000_000_000 } else { 0 };
                ok_or_fault(
                    gate.write(a1, ns / 1_000_000_000)
                        && gate.write(a1.wrapping_add(8), ns % 1_000_000_000),
                )
            }
            // sched_getaffinity(pid, size, mask): one CPU
            123 => {
                if a1 < 8 {
                    err(EINVAL)
                } else if gate.write(a2, 1) {
                    Outcome::Value(8)
                } else {
                    err(EFAULT)
                }
            }
            // sched_yield
            124 => Outcome::Yield,
            // kill(pid, signal): to this program, which is process 1.
            // tkill(tid, signal), tgkill(pid, tid, signal): to one thread.
            // The signal is delivered when the thread next has its turn.
            129..=131 => {
                let (to, signal) = match nr {
                    129 => (None, a1),
                    130 => (Some(a0), a1),
                    _ => (Some(a1), a2),
                };
                if signal > 64 {
                    err(EINVAL)
                } else if self.threads.signal(to, signal) {
                    Outcome::Value(0)
                } else {
                    err(ESRCH)
                }
            }
            // rt_sigreturn: back from a signal handler, with the registers
            // in the frame on the stack
            139 => {
                let mut registers = threads::save(gate).ok_or(Stop::Denied)?;
                match signals::restore(gate, &mut registers) {
                    Some((to, mask)) => {
                        threads::load(gate, &registers).ok_or(Stop::Denied)?;
                        self.threads.current().sigmask = mask;
                        Outcome::Jump(to)
                    }
                    // No frame where the stack pointer is: as Linux does,
                    // the program ends with a fault.
                    None => Outcome::Exit(128 + 11),
                }
            }
            // sigaltstack(new, old): three words each
            132 => {
                let old = self.threads.current().altstack;
                let mut ok = true;
                if a1 != 0 {
                    for (i, w) in old.iter().enumerate() {
                        ok &= gate.write(a1.wrapping_add(8 * i as u64), *w);
                    }
                }
                if a0 != 0 {
                    for i in 0..3 {
                        match gate.read(a0.wrapping_add(8 * i as u64)) {
                            Some(w) if ok => self.threads.current().altstack[i] = w,
                            _ => ok = false,
                        }
                    }
                }
                ok_or_fault(ok)
            }
            // rt_sigaction(signal, new, old, size): four words each
            134 => {
                if a0 == 0 || a0 > 64 {
                    err(EINVAL)
                } else {
                    let old = self.actions[a0 as usize];
                    let mut ok = true;
                    if a2 != 0 {
                        for (i, w) in old.iter().enumerate() {
                            ok &= gate.write(a2.wrapping_add(8 * i as u64), *w);
                        }
                    }
                    if a1 != 0 {
                        for i in 0..4 {
                            match gate.read(a1.wrapping_add(8 * i as u64)) {
                                Some(w) if ok => self.actions[a0 as usize][i] = w,
                                _ => ok = false,
                            }
                        }
                    }
                    ok_or_fault(ok)
                }
            }
            // rt_sigprocmask(how, new, old, size)
            135 => {
                let old = self.threads.current().sigmask;
                let mut ok = a2 == 0 || gate.write(a2, old);
                if a1 != 0 {
                    match gate.read(a1) {
                        Some(set) if ok => {
                            self.threads.current().sigmask = match a0 {
                                0 => old | set,
                                1 => old & !set,
                                _ => set,
                            }
                        }
                        _ => ok = false,
                    }
                }
                ok_or_fault(ok)
            }
            // getpid, getppid, the user and group ids, gettid
            172 => Outcome::Value(1),
            173..=177 => Outcome::Value(0),
            178 => Outcome::Value(tid),
            // Memory: brk, munmap, mmap, mprotect. madvise is advice, and
            // not taking it is allowed.
            214 => Outcome::Value(self.memory.brk(gate, a0)),
            215 => Outcome::Value(self.memory.munmap(gate, a0, a1)),
            222 => Outcome::Value(self.memory.mmap(gate, a0, a1, a2, a3)),
            226 => Outcome::Value(self.memory.mprotect(gate, a0, a1, a2)),
            233 => Outcome::Value(0),
            // clone(flags, stack, parent_tid, tls, child_tid): a thread of
            // this program. The child has the parent's registers, and 0
            // where the parent has the child's id.
            220 => {
                const VM: u64 = 0x100;
                const THREAD: u64 = 0x1_0000;
                const SETTLS: u64 = 0x8_0000;
                const PARENT_SETTID: u64 = 0x10_0000;
                const CHILD_CLEARTID: u64 = 0x20_0000;
                const CHILD_SETTID: u64 = 0x100_0000;
                if a0 & (VM | THREAD) != VM | THREAD {
                    err(ENOSYS)
                } else {
                    let mut registers = threads::save(gate).ok_or(Stop::Denied)?;
                    registers[0] = 0;
                    if a1 != 0 {
                        registers[threads::SP] = a1;
                    }
                    if a0 & SETTLS != 0 {
                        registers[threads::TP] = a3;
                    }
                    let clear = if a0 & CHILD_CLEARTID != 0 { a4 } else { 0 };
                    let child = self.threads.spawn(registers, pc, clear);
                    if a0 & PARENT_SETTID != 0 {
                        Self::put32(gate, a2, child as u32);
                    }
                    if a0 & CHILD_SETTID != 0 {
                        Self::put32(gate, a4, child as u32);
                    }
                    Outcome::Value(child)
                }
            }
            // getrandom(buffer, length, flags). Not random yet: the same
            // bytes on every run.
            278 => {
                let len = a1.min(256);
                let mut bytes = alloc::vec::Vec::new();
                for _ in 0..len {
                    self.random ^= self.random << 13;
                    self.random ^= self.random >> 7;
                    self.random ^= self.random << 17;
                    bytes.push((self.random >> 32) as u8);
                }
                match loader::put(gate, a0, &bytes) {
                    Some(()) => Outcome::Value(len),
                    None => err(EFAULT),
                }
            }
            _ => err(ENOSYS),
        };
        let result = match outcome {
            Outcome::Value(v) => v,
            Outcome::Yield => {
                self.threads.yield_now();
                0
            }
            Outcome::Wait(wait) => {
                self.threads.block(wait);
                // What the call returns is written when the thread wakes.
                u64::MAX
            }
            Outcome::ExitThread(code) => {
                let clear = self.threads.current().clear_tid;
                if clear != 0 {
                    Self::put32(gate, clear, 0);
                    self.threads.wake(clear, 1);
                }
                if self.threads.exit_current() {
                    return Err(Stop::Exit(code));
                }
                0
            }
            Outcome::Exit(code) => return Err(Stop::Exit(code)),
            Outcome::Jump(_) => 0,
        };
        if let Some(trace) = &mut self.trace {
            trace.push((nr, [a0, a1, a2, a3], result));
        }
        match outcome {
            Outcome::Jump(to) => return Ok(to),
            Outcome::Wait(_) => {}
            _ => {
                if !gate.write(slot(0), result) {
                    return Err(Stop::Denied);
                }
            }
        }
        Ok(pc)
    }

    /// Deliver the signals that were sent to the current thread and that
    /// it does not block. Its registers are in the context block.
    fn deliver_signals<H: Host>(&mut self, gate: &mut Gate<H>) -> Result<(), Stop> {
        while let Some(signal) = self.threads.take_signal() {
            let action = self.actions[signal as usize];
            match action[0] {
                // No handler: most signals end the program, a few are
                // nothing to it (a child's end, urgent data, a change of
                // the window, a continue).
                0 if matches!(signal, 17 | 18 | 23 | 28) => {}
                0 => return Err(Stop::Exit(128 + signal as i32)),
                // To be ignored.
                1 => {}
                _ => {
                    let mut registers = threads::save(gate).ok_or(Stop::Denied)?;
                    let t = self.threads.current();
                    let delivered = signals::deliver(
                        gate,
                        &mut registers,
                        t.pc,
                        signal,
                        signals::Cause::Sent,
                        &action,
                        t.sigmask,
                        &t.altstack,
                        loader::SIGRETURN,
                    );
                    // A stack without room for the frame ends the program.
                    let Some((handler, mask)) = delivered else {
                        return Err(Stop::Exit(128 + 11));
                    };
                    threads::load(gate, &registers).ok_or(Stop::Denied)?;
                    let t = self.threads.current();
                    t.pc = handler;
                    t.sigmask = mask;
                }
            }
        }
        Ok(())
    }

    /// Sandboxed code has entered the nucleus. Propose the code-cache
    /// address at which it goes on.
    pub fn entered<H: Host>(&mut self, gate: &mut Gate<H>) -> Result<u64, Stop> {
        // Why it entered and where it wants to continue. The sandbox wrote
        // both, so they can be anything.
        let kind = gate.read(CTX_KIND).ok_or(Stop::Denied)?;
        let mut pc = gate.read(CTX_PC).ok_or(Stop::Denied)?;
        match kind {
            0 => pc = self.syscall(gate, pc)?,
            1 => {}
            // An instruction to emulate here, on the guest's registers in
            // the context block. The guest goes on behind it.
            3 => {
                let word = Self::read_u32(gate, pc);
                if word.and_then(|w| emulate::emulate(gate, w)).is_none() {
                    return Err(Stop::Unsupported { pc, word });
                }
                pc = pc.wrapping_add(4);
            }
            // A fault in translated code. The stub that brought the thread
            // here does not know where the guest was.
            4 => pc = self.fault(gate)?,
            _ => {
                return Err(Stop::Unsupported {
                    pc,
                    word: Self::read_u32(gate, pc),
                });
            }
        }
        // The thread that entered goes on at `pc` when it has its turn.
        // Which thread has the next turn is the scheduler's choice.
        self.threads.current().pc = pc;
        self.threads.schedule(gate)?;
        self.deliver_signals(gate)?;
        let pc = self.threads.current().pc;
        self.continue_at(gate, pc)
    }
}
