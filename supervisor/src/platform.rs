//! What a kernel in the sandbox needs to run its applications.
//!
//! Untrusted. The program in the first sandbox can be a kernel of its own
//! (gVisor's Sentry is one). It does not run application code itself. It
//! asks, with the six calls here, for further sandboxes, for memory of its
//! memory objects to be mapped into them, and for a thread of its own to
//! go on in one of them, with registers it gives. That thread comes back
//! when the application makes a system call or faults, or when the kernel
//! asks for it. The kernel then finds the application's registers in the
//! block it passed, with the reason.
//!
//! An application's code is translated, checked and installed like any
//! other, into the code cache of its own sandbox. Nothing of an
//! application is served here: its system calls are the kernel's to
//! answer.
//!
//! The calls are system calls with numbers Linux does not use.

use crate::space::{Ranges, Space, read_u32};
use crate::threads::{self, Inside, Registers, SP, TP, WORDS};
use crate::{File, Sandboxes, Stop, Supervisor, emulate};
use alloc::boxed::Box;
use checker::DATA_SIZE;
use checker::gate::Host;
use translator::{CTX, CTX_END, CTX_EXCL, JUMPS, slot};

/// `space_new()`: a sandbox for an address space. Returns its number.
pub const SPACE_NEW: u64 = 0x4B00;
/// `space_free(space)`: the address space is not needed any more.
pub const SPACE_FREE: u64 = 0x4B01;
/// `space_map(space, addr, len, fd, offset, access)`: the `len` bytes at
/// `offset` of the memory object `fd` at address `addr` of the space.
/// `access` is made of [`READ`], [`WRITE`] and [`EXEC`].
pub const SPACE_MAP: u64 = 0x4B02;
/// `space_unmap(space, addr, len)`: no memory there any more.
pub const SPACE_UNMAP: u64 = 0x4B03;
/// `switch(space, context, state)`: go on in the space with the registers
/// in the block at `state`. Returns why the thread came back, one of
/// [`SYSCALL`], [`FAULT`], [`INTERRUPTED`] and [`ILLEGAL`], with the
/// registers as they then were in the block. `context` is a number of the
/// caller's choice, for [`INTERRUPT`].
pub const SWITCH: u64 = 0x4B04;
/// `interrupt(context)`: the thread that is in an application with this
/// context comes back, or the next one that asks to go into one.
pub const INTERRUPT: u64 = 0x4B05;

/// The application made a system call. Its program counter is behind the
/// call.
pub const SYSCALL: u64 = 0;
/// The application touched memory it does not have, or not in that way.
/// The block says where and how; the instruction has changed nothing, and
/// the program counter is at it.
pub const FAULT: u64 = 1;
/// The kernel asked for the thread, or the thread has a signal to take.
pub const INTERRUPTED: u64 = 2;
/// The application is at a word that is no instruction, or one that is not
/// translated.
pub const ILLEGAL: u64 = 3;

pub const READ: u64 = 1;
pub const WRITE: u64 = 2;
pub const EXEC: u64 = 4;

/// The block of registers, in words of eight bytes: `x0` to `x30`, then
/// the stack pointer, the program counter, the flags (as `nzcv` has them)
/// and the thread pointer; for a fault its address and the kind of access;
/// and from word 40 on `v0` to `v31`, two words each.
const STATE_SP: u64 = 31;
const STATE_PC: u64 = 32;
const STATE_FLAGS: u64 = 33;
const STATE_TP: u64 = 34;
const STATE_ADDR: u64 = 35;
const STATE_ACCESS: u64 = 36;
const STATE_V: u64 = 40;

/// Where the flags are among a thread's registers.
const FLAGS: usize = 33;
/// Where `v0` begins among them.
const V: usize = 34;

/// The lowest address a kernel can map in an application's space. Below
/// it is the context block of the sandbox.
pub const LOW: u64 = 0x10000;
/// Where what it can map ends. From there on is the sandbox's table of
/// jumps.
pub const HIGH: u64 = JUMPS;

/// How many sandboxes there can be.
const MAX_SPACES: usize = 64;

const EBADF: u64 = 9;
const ENOMEM: u64 = 12;
const EFAULT: u64 = 14;
const EINVAL: u64 = 22;
const ENOSYS: u64 = 38;

fn err(errno: u64) -> u64 {
    errno.wrapping_neg()
}

impl Supervisor {
    /// Is `nr` one of the calls here?
    pub(crate) fn is_platform(nr: u64) -> bool {
        (SPACE_NEW..=INTERRUPT).contains(&nr)
    }

    /// The sandbox of an application's address space with the number `id`.
    fn app(&self, id: u64) -> Option<usize> {
        let k = usize::try_from(id).ok()?;
        (k >= 1 && k < self.spaces.len() && !self.spaces[k].free).then_some(k)
    }

    /// The current thread, in the first sandbox, makes the call `nr`.
    /// Returns the guest address at which it goes on: behind the call at
    /// `pc`, or in the application.
    pub(crate) fn platform<H: Host, S: Sandboxes<H>>(
        &mut self,
        boxes: &mut S,
        nr: u64,
        pc: u64,
    ) -> Result<u64, Stop> {
        let mut a = [0u64; 6];
        {
            let gate = boxes.gate(0).ok_or(Stop::Denied)?;
            for (r, v) in a.iter_mut().enumerate() {
                *v = gate.read(slot(r as u32)).ok_or(Stop::Denied)?;
            }
        }
        let result = match nr {
            SPACE_NEW => match self.space_new(boxes)? {
                Some(result) => result,
                // The host sets up a sandbox first. Then the thread makes
                // its call again.
                None => return Ok(pc.wrapping_sub(4)),
            },
            SPACE_FREE => self.space_free(boxes, a[0]),
            SPACE_MAP => self.space_map(boxes, a[0], a[1], a[2], a[3], a[4], a[5]),
            SPACE_UNMAP => self.space_unmap(boxes, a[0], a[1], a[2]),
            SWITCH => match self.switch(boxes, a[0], a[1], a[2], pc)? {
                Some(refused) => refused,
                // The thread is in the application now.
                None => return Ok(self.threads.current().pc),
            },
            INTERRUPT => {
                self.interrupts.insert(a[0]);
                0
            }
            _ => err(ENOSYS),
        };
        if let Some(trace) = &mut self.trace {
            trace.push((nr, [a[0], a[1], a[2], a[3]], result));
        }
        let gate = boxes.gate(0).ok_or(Stop::Denied)?;
        if !gate.write(slot(0), result) {
            return Err(Stop::Denied);
        }
        Ok(pc)
    }

    /// The number of a sandbox for a new address space, or the error for
    /// the caller. `None` if the host has to set one up first.
    fn space_new<H: Host, S: Sandboxes<H>>(&mut self, boxes: &mut S) -> Result<Option<u64>, Stop> {
        // One that was given back, if there is one. It is empty.
        if let Some(k) = (1..self.spaces.len()).find(|k| self.spaces[*k].free) {
            self.spaces[k].free = false;
            return Ok(Some(k as u64));
        }
        if self.spaces.len() >= MAX_SPACES {
            return Ok(Some(err(ENOMEM)));
        }
        // The sandboxes and their translation states go by the same
        // number.
        let k = self.spaces.len();
        let Some(gate) = boxes.gate(k) else {
            return Ok(if boxes.want() {
                None
            } else {
                Some(err(ENOMEM))
            });
        };
        let layout = gate.layout();
        let mut space = Space::new(&layout, gate)?;
        // Code is translated only from what the kernel maps as code.
        space.executable = Some(Ranges::default());
        // Memory for the context block, which is the supervisor's: the
        // pages it lies on, up to 64 KiB. The addresses before them stay
        // without memory, so that a null pointer faults in an application
        // too. The table of jumps gets its memory when it is first used.
        if !gate.map(CTX, CTX_END - CTX) {
            return Err(Stop::Denied);
        }
        self.spaces.push(space);
        Ok(Some(k as u64))
    }

    fn space_free<H: Host, S: Sandboxes<H>>(&mut self, boxes: &mut S, id: u64) -> u64 {
        let Some(k) = self.app(id) else {
            return err(EINVAL);
        };
        let Some(gate) = boxes.gate(k) else {
            return err(EINVAL);
        };
        // Empty it now: no memory, no translations.
        gate.unmap(LOW, DATA_SIZE - LOW);
        let space = &mut self.spaces[k];
        space.forget_all();
        space.executable = Some(Ranges::default());
        space.free = true;
        0
    }

    #[allow(clippy::too_many_arguments)]
    fn space_map<H: Host, S: Sandboxes<H>>(
        &mut self,
        boxes: &mut S,
        id: u64,
        addr: u64,
        len: u64,
        fd: u64,
        offset: u64,
        access: u64,
    ) -> u64 {
        let Some(k) = self.app(id) else {
            return err(EINVAL);
        };
        let Some(end) = addr.checked_add(len).filter(|e| *e <= HIGH) else {
            return err(EINVAL);
        };
        if addr < LOW || access & (READ | WRITE | EXEC) == 0 {
            return err(EINVAL);
        }
        let Some(File::Memory { object, .. }) = self.files.get(&(fd & 0xFFFF_FFFF)) else {
            return err(EBADF);
        };
        let Some(gate) = boxes.gate(k) else {
            return err(EINVAL);
        };
        if !gate.map_object(addr, len, *object, offset, access & WRITE != 0) {
            return err(ENOMEM);
        }
        // What was translated from there is good only if the same code
        // is there as before.
        let space = &mut self.spaces[k];
        if let Some(x) = &mut space.executable {
            x.remove(addr, end);
            if access & EXEC != 0 {
                x.add(addr, end);
            }
        }
        space.forget(gate, addr, len);
        0
    }

    fn space_unmap<H: Host, S: Sandboxes<H>>(
        &mut self,
        boxes: &mut S,
        id: u64,
        addr: u64,
        len: u64,
    ) -> u64 {
        let Some(k) = self.app(id) else {
            return err(EINVAL);
        };
        let Some(end) = addr.checked_add(len).filter(|e| *e <= HIGH) else {
            return err(EINVAL);
        };
        let Some(gate) = boxes.gate(k) else {
            return err(EINVAL);
        };
        if addr < LOW || !gate.unmap(addr, len) {
            return err(EINVAL);
        }
        let space = &mut self.spaces[k];
        if let Some(x) = &mut space.executable {
            x.remove(addr, end);
        }
        space.forget(gate, addr, len);
        0
    }

    /// The current thread asks to go on in the space `id` with the
    /// registers in the block at `state`. If that is not to be, the result
    /// is what its call returns. Otherwise the thread is in the
    /// application: its own registers are put aside, and the application's
    /// are in the context block of that sandbox.
    fn switch<H: Host, S: Sandboxes<H>>(
        &mut self,
        boxes: &mut S,
        id: u64,
        context: u64,
        state: u64,
        pc: u64,
    ) -> Result<Option<u64>, Stop> {
        let Some(k) = self.app(id) else {
            return Ok(Some(err(EINVAL)));
        };
        if self.interrupts.remove(&context) {
            return Ok(Some(INTERRUPTED));
        }
        let gate = boxes.gate(0).ok_or(Stop::Denied)?;
        let word = |i: u64| gate.read(state.wrapping_add(8 * i));
        let mut app: Registers = Box::new([0; WORDS]);
        let read = |to: &mut u64, i: u64| word(i).map(|v| *to = v).is_some();
        let mut ok = true;
        for i in 0..31 {
            ok &= read(&mut app[i], i as u64);
        }
        let mut app_pc = 0;
        ok &= read(&mut app[SP], STATE_SP);
        ok &= read(&mut app_pc, STATE_PC);
        ok &= read(&mut app[FLAGS], STATE_FLAGS);
        ok &= read(&mut app[TP], STATE_TP);
        for i in 0..64 {
            ok &= read(&mut app[V + i], STATE_V + i as u64);
        }
        if !ok {
            return Ok(Some(err(EFAULT)));
        }
        let home = threads::save(gate).ok_or(Stop::Denied)?;
        let gate = boxes.gate(k).ok_or(Stop::Denied)?;
        if threads::load(gate, &app).is_none() || !gate.write(CTX_EXCL, 0) {
            return Err(Stop::Denied);
        }
        let t = self.threads.current();
        t.inside = Some(Inside {
            context,
            state,
            home,
            home_pc: pc,
        });
        t.space = k;
        t.pc = app_pc;
        Ok(None)
    }

    /// The current thread is in an application and comes back, for
    /// `reason`. The application's registers, with the program counter the
    /// thread has, go into the block the kernel passed, and the thread
    /// goes on behind its call, which returns the reason.
    pub(crate) fn leave_app<H: Host, S: Sandboxes<H>>(
        &mut self,
        boxes: &mut S,
        reason: u64,
        addr: u64,
        access: u64,
    ) -> Result<(), Stop> {
        let t = self.threads.current();
        let (k, app_pc) = (t.space, t.pc);
        let inside = t.inside.take().ok_or(Stop::Denied)?;
        if reason == ILLEGAL && self.untranslated.len() < 16 {
            let word = boxes.gate(k).and_then(|g| read_u32(g, app_pc));
            if !self.untranslated.contains(&(app_pc, word)) {
                self.untranslated.push((app_pc, word));
            }
        }
        let app = threads::save(boxes.gate(k).ok_or(Stop::Denied)?).ok_or(Stop::Denied)?;
        let gate = boxes.gate(0).ok_or(Stop::Denied)?;
        threads::load(gate, &inside.home).ok_or(Stop::Denied)?;
        let mut write = |i: u64, v: u64| gate.write(inside.state.wrapping_add(8 * i), v);
        let mut ok = true;
        for i in 0..31 {
            ok &= write(i as u64, app[i]);
        }
        ok &= write(STATE_SP, app[SP]);
        ok &= write(STATE_PC, app_pc);
        ok &= write(STATE_FLAGS, app[FLAGS]);
        ok &= write(STATE_TP, app[TP]);
        ok &= write(STATE_ADDR, addr);
        ok &= write(STATE_ACCESS, access);
        for i in 0..64 {
            ok &= write(STATE_V + i as u64, app[V + i]);
        }
        let result = if ok { reason } else { err(EFAULT) };
        if !gate.write(slot(0), result) {
            return Err(Stop::Denied);
        }
        // In the trace: the sandbox, where the application was, and for a
        // fault where and how it touched memory.
        if let Some(trace) = &mut self.trace {
            trace.push((SWITCH, [k as u64, app_pc, addr, access], result));
        }
        let t = self.threads.current();
        t.space = 0;
        t.pc = inside.home_pc;
        Ok(())
    }

    /// The current thread is in an application, in sandbox `k`, and has
    /// entered the nucleus for the reason `kind`, to go on at guest
    /// address `pc`. Afterwards it is still in the application, to go on
    /// at the program counter it has, or back in the kernel.
    pub(crate) fn entered_app<H: Host, S: Sandboxes<H>>(
        &mut self,
        boxes: &mut S,
        k: usize,
        kind: u64,
        pc: u64,
    ) -> Result<(), Stop> {
        self.threads.current().pc = pc;
        match kind {
            // A system call: the kernel's to answer.
            0 => self.leave_app(boxes, SYSCALL, 0, 0),
            1 => Ok(()),
            5 => {
                self.spaces[k].jumped(pc);
                Ok(())
            }
            // An instruction to emulate.
            3 => {
                let gate = boxes.gate(k).ok_or(Stop::Denied)?;
                let Some(w) = read_u32(gate, pc) else {
                    return self.leave_app(boxes, FAULT, pc, EXEC);
                };
                match self.emulated(gate, k, w) {
                    Ok(()) => {
                        self.threads.current().pc = pc.wrapping_add(4);
                        Ok(())
                    }
                    Err(emulate::Trouble::Unknown) => self.leave_app(boxes, ILLEGAL, 0, 0),
                    Err(emulate::Trouble::Fault { addr, write }) => {
                        self.leave_app(boxes, FAULT, addr, if write { WRITE } else { READ })
                    }
                }
            }
            // A fault in translated code.
            4 => {
                let fault = self.fault.take().ok_or(Stop::Denied)?;
                let at = self.spaces[k].guest_pc(fault.pc);
                let Some(at) = at.filter(|_| fault.in_region) else {
                    return Err(Stop::Fault {
                        signal: fault.signal,
                        addr: fault.addr,
                        in_region: fault.in_region,
                    });
                };
                self.threads.current().pc = at;
                if fault.signal == 4 {
                    return self.leave_app(boxes, ILLEGAL, 0, 0);
                }
                // A store asks for more than a load does.
                let gate = boxes.gate(k).ok_or(Stop::Denied)?;
                let write = read_u32(gate, at).is_some_and(translator::is_store);
                self.leave_app(boxes, FAULT, fault.addr, if write { WRITE } else { READ })
            }
            // An instruction that is not translated.
            _ => self.leave_app(boxes, ILLEGAL, 0, 0),
        }
    }
}
