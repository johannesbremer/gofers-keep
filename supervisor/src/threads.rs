//! The guest's threads.
//!
//! Untrusted. All the guest's threads run on the one host thread of the
//! sandbox, one at a time. A guest thread runs until it enters the nucleus;
//! there the supervisor may put its registers aside and continue with
//! another thread. The stubs between translated code and the nucleus leave
//! the whole thread in the context block, so a switch is a copy of that
//! block out and another one in, through the gate.
//!
//! By default nothing here depends on the host's clock or scheduler. Time
//! is a count that moves with the guest's own steps, and jumps ahead when
//! every thread waits for it. The same program with the same input takes
//! the same turns every time.
//!
//! With real time (`real`), the count is the host's clock, and when every
//! thread waits, the host waits with them.

use crate::{Sandboxes, Stop};
use alloc::boxed::Box;
use alloc::vec::Vec;
use checker::gate::{Gate, Host, WAIT_INPUT, WAIT_NETWORK};
use translator::{CTX_EXCL, CTX_FLAGS, CTX_SP, CTX_TP, slot, vslot};

/// A thread's registers as words: `x0` to `x30`, the stack pointer, the
/// thread pointer, the flags, and `v0` to `v31` in two words each.
pub const WORDS: usize = 34 + 64;
/// Where the stack pointer and the thread pointer are among them.
pub const SP: usize = 31;
pub const TP: usize = 32;

pub type Registers = Box<[u64; WORDS]>;

/// Guest address of word `i` of the registers in the context block.
fn place(i: usize) -> u64 {
    match i {
        0..=30 => slot(i as u32),
        SP => CTX_SP,
        TP => CTX_TP,
        33 => CTX_FLAGS,
        _ => vslot(0) + 8 * (i as u64 - 34),
    }
}

/// The registers of the thread in the context block.
pub fn save<H: Host>(gate: &Gate<H>) -> Option<Registers> {
    let mut r = Box::new([0u64; WORDS]);
    for (i, w) in r.iter_mut().enumerate() {
        *w = gate.read(place(i))?;
    }
    Some(r)
}

pub fn load<H: Host>(gate: &mut Gate<H>, r: &Registers) -> Option<()> {
    for (i, w) in r.iter().enumerate() {
        gate.write(place(i), *w).then_some(())?;
    }
    Some(())
}

/// What a thread waits for.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Wait {
    /// A wake-up on the futex at this guest address, or the time `until`.
    Futex { addr: u64, until: Option<u64> },
    /// The time `until`.
    Sleep { until: u64 },
    /// Something to read on standard input, or its end. The thread then
    /// makes its call again.
    Input,
    /// One of the sockets that the thread's call asked about to be ready.
    /// The thread then makes its call again.
    Network,
    /// Something to read on a descriptor that the poller `poller` watches,
    /// or the time `until`. `events` is the guest address for what the
    /// poller reports.
    Poll {
        poller: u64,
        events: u64,
        until: Option<u64>,
    },
}

impl Wait {
    /// The time at which the wait ends by itself, if there is one.
    fn until(&self) -> Option<u64> {
        match *self {
            Wait::Futex { until, .. } | Wait::Poll { until, .. } => until,
            Wait::Sleep { until } => Some(until),
            Wait::Input | Wait::Network => None,
        }
    }
}

/// A thread that is in an application of the kernel in the sandbox.
pub struct Inside {
    /// The kernel's number for what it runs there.
    pub context: u64,
    /// Guest address, in the kernel's sandbox, of the block for the
    /// application's registers.
    pub state: u64,
    /// The thread's own registers, and where it goes on with them.
    pub home: Registers,
    pub home_pc: u64,
}

pub struct Thread {
    pub tid: u64,
    /// The sandbox the thread is in: 0, the program's own, or that of an
    /// application.
    pub space: usize,
    /// What the thread comes back to, while it is in an application.
    pub inside: Option<Inside>,
    /// Guest address at which the thread goes on.
    pub pc: u64,
    /// The thread's registers, while they are not in the context block.
    saved: Option<Registers>,
    wait: Option<Wait>,
    dead: bool,
    /// Where to write 0 and wake a waiter when the thread exits, if not 0.
    pub clear_tid: u64,
    /// The signals the thread has blocked.
    pub sigmask: u64,
    /// Its alternate signal stack: address, flags, size.
    pub altstack: [u64; 3],
    /// The signals that were sent to it and not delivered yet.
    pub pending: u64,
}

/// The scheduler counts in steps: an entry into the nucleus is one, and
/// so is every stretch of this many counted jumps that a thread made
/// before it entered (a few hundred blocks). A thread that computes
/// enters seldom, one that asks for much enters often; both come to about
/// the same time for a step.
const STEP: u64 = 64;
/// How far time moves with each step, in nanoseconds, if it is not the
/// host's time.
const TICK: u64 = 500;
/// After this many steps another thread gets its turn.
const SLICE: u32 = 2000;
/// How long a thread that waits for something from outside goes without
/// looking for it while other threads run, in nanoseconds. To look, the
/// thread takes its turn and asks the host; a container's kernel has such
/// a thread at all times, so this is what a busy container pays for
/// being reachable, and how long a connection waits at most to be seen.
const LOOK: u64 = 10_000_000;

/// With the host's time: after this many steps that did not need the
/// time, the host's clock is asked all the same. Most entries only find
/// the next block, and asking costs more than that.
const ASK: u32 = 64;

const EINTR: u64 = 4;
const ETIMEDOUT: u64 = 110;

pub struct Threads {
    threads: Vec<Thread>,
    current: usize,
    /// Nanoseconds since the program started.
    pub clock: u64,
    /// With real time: what the host's clock said when the program
    /// started. Without, the guest's time is its own.
    pub real: Option<u64>,
    /// Entries into the nucleus since the current thread got its turn.
    slice: u32,
    /// Steps since the host's clock was last asked.
    asked: u32,
    /// The steps of the entry that is being served.
    steps: u32,
    /// What the clock said when the threads that wait for something from
    /// outside last looked for it.
    looked: u64,
    next_tid: u64,
}

impl Threads {
    /// One thread, whose registers are in the context block.
    pub fn new() -> Threads {
        Threads {
            threads: alloc::vec![Thread {
                tid: 1,
                space: 0,
                inside: None,
                pc: 0,
                saved: None,
                wait: None,
                dead: false,
                clear_tid: 0,
                sigmask: 0,
                altstack: [0, 2, 0],
                pending: 0,
            }],
            current: 0,
            clock: 0,
            real: None,
            slice: 0,
            asked: 0,
            steps: 1,
            looked: 0,
            next_tid: 2,
        }
    }

    pub fn current(&mut self) -> &mut Thread {
        &mut self.threads[self.current]
    }

    /// A new thread with these registers, to go on at `pc`. It inherits
    /// the blocked signals of the current one. Returns its id.
    pub fn spawn(&mut self, registers: Registers, pc: u64, clear_tid: u64) -> u64 {
        let tid = self.next_tid;
        self.next_tid += 1;
        let sigmask = self.current().sigmask;
        self.threads.push(Thread {
            tid,
            space: 0,
            inside: None,
            pc,
            saved: Some(registers),
            wait: None,
            dead: false,
            clear_tid,
            sigmask,
            altstack: [0, 2, 0],
            pending: 0,
        });
        tid
    }

    /// Send `signal` to the thread `tid`, or to the program if `tid` is
    /// `None`: then to the first thread that does not block it, or to the
    /// first thread if all do. It is delivered when the thread next has
    /// its turn; a thread that waits, and does not block the signal, stops
    /// waiting, and its system call says that it was interrupted, or, if
    /// it waits to make its call again, it makes it again after the
    /// signal. Returns whether there is such a thread.
    pub fn signal(&mut self, tid: Option<u64>, signal: u64) -> bool {
        let valid = (1..=64).contains(&signal);
        let bit = if valid { 1 << (signal - 1) } else { 0 };
        let mine = |t: &Thread| !t.dead && tid.is_none_or(|id| t.tid == id);
        let open = self
            .threads
            .iter()
            .position(|t| mine(t) && t.sigmask & bit == 0);
        let Some(i) = open.or_else(|| self.threads.iter().position(mine)) else {
            return false;
        };
        if !valid {
            return signal == 0;
        }
        let t = &mut self.threads[i];
        t.pending |= bit;
        if let Some(wait) = t.wait
            && t.sigmask & bit == 0
        {
            t.wait = None;
            if !matches!(wait, Wait::Input | Wait::Network)
                && let Some(r) = &mut t.saved
            {
                r[0] = EINTR.wrapping_neg();
            }
        }
        true
    }

    /// Signals that came for the program from outside: bit `n - 1` for
    /// signal `n`.
    pub fn signals_from_outside(&mut self, mut came: u64) {
        while came != 0 {
            let signal = came.trailing_zeros() as u64 + 1;
            came &= came - 1;
            self.signal(None, signal);
        }
    }

    /// A signal that was sent to the current thread and that it does not
    /// block, if there is one. It is no longer pending.
    pub fn take_signal(&mut self) -> Option<u64> {
        let t = self.current();
        let ready = t.pending & !t.sigmask;
        if ready == 0 {
            return None;
        }
        let signal = ready.trailing_zeros() as u64 + 1;
        t.pending &= !(1 << (signal - 1));
        Some(signal)
    }

    /// The current thread waits. What its system call returns is decided
    /// when it is woken.
    pub fn block(&mut self, wait: Wait) {
        self.current().wait = Some(wait);
    }

    /// The current thread gives up its turn.
    pub fn yield_now(&mut self) {
        self.slice = self.slice.max(SLICE);
    }

    /// Wake up to `count` threads that wait on the futex at `addr`. Their
    /// system call returns 0. Returns how many there were.
    pub fn wake(&mut self, addr: u64, count: u64) -> u64 {
        let mut woken = 0;
        for t in &mut self.threads {
            if woken == count {
                break;
            }
            if matches!(t.wait, Some(Wait::Futex { addr: a, .. }) if a == addr) {
                t.wait = None;
                if let Some(r) = &mut t.saved {
                    r[0] = 0;
                }
                woken += 1;
            }
        }
        woken
    }

    /// The current thread is over. Returns whether it was the last one.
    pub fn exit_current(&mut self) -> bool {
        self.current().dead = true;
        self.threads.iter().all(|t| t.dead)
    }

    /// The pollers that threads wait on, with where each wants its report.
    pub fn polling(&self) -> Vec<(u64, u64)> {
        self.threads
            .iter()
            .filter_map(|t| match t.wait {
                Some(Wait::Poll { poller, events, .. }) => Some((poller, events)),
                _ => None,
            })
            .collect()
    }

    /// Wake the threads that wait on the poller `poller` and want their
    /// report at `events`. Their system call returns `result`.
    pub fn wake_poll(&mut self, poller: u64, events: u64, result: u64) {
        for t in &mut self.threads {
            if matches!(t.wait, Some(Wait::Poll { poller: p, events: e, .. }) if p == poller && e == events)
            {
                t.wait = None;
                if let Some(r) = &mut t.saved {
                    r[0] = result;
                }
            }
        }
    }

    /// One line for each thread, for whoever looks into a program that
    /// does not go on: its number, the sandbox it is in, where it goes on,
    /// its return address and stack pointer if it is not the one that
    /// runs, what it waits for, and its signals.
    pub fn describe(&self) -> Vec<alloc::string::String> {
        self.threads
            .iter()
            .enumerate()
            .map(|(i, t)| {
                let state = if t.dead {
                    alloc::string::String::from("over")
                } else if i == self.current {
                    alloc::string::String::from("has its turn")
                } else {
                    match &t.saved {
                        Some(r) => alloc::format!("lr {:#x} sp {:#x}", r[30], r[SP]),
                        None => alloc::string::String::from("no registers"),
                    }
                };
                alloc::format!(
                    "thread {} in sandbox {} at {:#x}, {}, waits for {:?}, pending {:#x}, blocked {:#x}{}",
                    t.tid,
                    t.space,
                    t.pc,
                    state,
                    t.wait,
                    t.pending,
                    t.sigmask,
                    if t.inside.is_some() { ", in an application" } else { "" },
                )
            })
            .collect()
    }

    /// The threads that wait for standard input or for their sockets make
    /// their calls again. Each waits again if there is still nothing.
    fn wake_input(&mut self) {
        self.looked = self.clock;
        for t in &mut self.threads {
            if matches!(t.wait, Some(Wait::Input | Wait::Network)) {
                t.wait = None;
            }
        }
    }

    /// The same, but not more often than every `LOOK` of the clock: while
    /// other threads run, those that wait for something from outside look
    /// for it now and then. When every thread waits, the host waits for
    /// it, and they look when it comes back.
    fn look(&mut self) {
        if self.clock.saturating_sub(self.looked) >= LOOK {
            self.wake_input();
        }
    }

    /// The threads that wait for their sockets make their calls again:
    /// another thread asked for that.
    pub fn wake_network(&mut self) {
        for t in &mut self.threads {
            if t.wait == Some(Wait::Network) {
                t.wait = None;
            }
        }
    }

    /// Have the clock say what the host's says now, with real time: for
    /// an entry into the nucleus that needs the time.
    pub fn refresh<H: Host, S: Sandboxes<H>>(&mut self, boxes: &mut S) {
        if self.real.is_some() {
            self.asked = 0;
            self.tick(boxes, 0);
        }
    }

    /// Move the clock: with real time to what the host's says, otherwise
    /// by `step`.
    fn tick<H: Host, S: Sandboxes<H>>(&mut self, boxes: &mut S, step: u64) {
        match (self.real, boxes.gate(0)) {
            (Some(start), Some(gate)) => {
                self.clock = self.clock.max(gate.clock(0).saturating_sub(start));
            }
            _ => self.clock += step,
        }
    }

    /// Wake the threads whose time has come.
    fn wake_due(&mut self) {
        for t in &mut self.threads {
            let (due, result) = match t.wait {
                Some(Wait::Futex { until: Some(u), .. }) => {
                    (u <= self.clock, ETIMEDOUT.wrapping_neg())
                }
                Some(w) => (w.until().is_some_and(|u| u <= self.clock), 0),
                None => (false, 0),
            };
            if due {
                t.wait = None;
                if let Some(r) = &mut t.saved {
                    r[0] = result;
                }
            }
        }
    }

    /// The thread that has entered the nucleus made `jumps` counted jumps
    /// since it was last there.
    pub fn ran(&mut self, jumps: u64) {
        self.steps = 1 + (jumps / STEP).min(1 << 16) as u32;
    }

    /// Decide which thread runs next, and have its registers in the
    /// context block. Called once for each entry into the nucleus, after
    /// the entry has been served.
    pub fn schedule<H: Host, S: Sandboxes<H>>(&mut self, boxes: &mut S) -> Result<(), Stop> {
        let steps = core::mem::replace(&mut self.steps, 1);
        self.asked += steps;
        if self.real.is_none() || self.asked >= ASK {
            self.asked = 0;
            self.tick(boxes, TICK * steps as u64);
        }
        self.slice += steps;
        let cur = self.current;
        let n = self.threads.len();
        let runnable = |t: &Thread| !t.dead && t.wait.is_none();
        if runnable(&self.threads[cur]) {
            let other = (1..n).any(|k| runnable(&self.threads[(cur + k) % n]));
            if self.slice < SLICE || !other {
                // Sleepers are looked at when the turn ends.
                if self.slice >= SLICE {
                    self.slice = 0;
                    self.wake_due();
                    self.look();
                }
                return Ok(());
            }
        }
        // The current thread leaves the context block, unless it is over.
        if !self.threads[cur].dead && self.threads[cur].saved.is_none() {
            let gate = boxes.gate(self.threads[cur].space).ok_or(Stop::Denied)?;
            self.threads[cur].saved = Some(save(gate).ok_or(Stop::Denied)?);
        }
        // A thread that waits for input looks again when the turn
        // changes, if it has not just looked.
        self.look();
        let next = loop {
            self.wake_due();
            if let Some(i) = (1..=n)
                .map(|k| (cur + k) % n)
                .find(|i| runnable(&self.threads[*i]))
            {
                break i;
            }
            // Everyone waits: let time pass until the first of them is due,
            // or until there is input for one that waits for that.
            let waiting = || self.threads.iter().filter(|t| !t.dead);
            let due = waiting()
                .filter_map(|t| t.wait.and_then(|w| w.until()))
                .min();
            let mut what = 0;
            if waiting().any(|t| t.wait == Some(Wait::Input)) {
                what |= WAIT_INPUT;
            }
            if waiting().any(|t| t.wait == Some(Wait::Network)) {
                what |= WAIT_NETWORK;
            }
            let input = what != 0;
            if due.is_none() && !input {
                return Err(Stop::Deadlock);
            }
            match (self.real, due) {
                // The guest's own time jumps to the moment. Input is
                // waited for only if nothing else is to come.
                (None, Some(t)) => self.clock = self.clock.max(t),
                _ => {
                    let ns = due.map_or(u64::MAX, |t| t.saturating_sub(self.clock));
                    let gate = boxes.gate(0).ok_or(Stop::Denied)?;
                    gate.wait(ns, what);
                    // A signal from outside ends the wait, and the wait of
                    // the thread that gets it.
                    let came = gate.signals();
                    self.signals_from_outside(came);
                    self.tick(boxes, 0);
                }
            }
            self.wake_input();
        };
        self.slice = 0;
        let registers = self.threads[next].saved.take().ok_or(Stop::Denied)?;
        let gate = boxes.gate(self.threads[next].space).ok_or(Stop::Denied)?;
        load(gate, &registers).ok_or(Stop::Denied)?;
        // Another thread may have had its turn since this one's last
        // exclusive load: the store that belongs to it must not go
        // through, and no pair that another thread left open is this
        // thread's.
        if next != cur && !gate.write(CTX_EXCL, 0) {
            return Err(Stop::Denied);
        }
        self.current = next;
        Ok(())
    }
}

impl Default for Threads {
    fn default() -> Threads {
        Threads::new()
    }
}
