//! `keep`: runs a static arm64 Linux program in the sandbox, on macOS on
//! Apple Silicon.
//!
//! The program's code never runs as it is. The translator rewrites it block
//! by block, the checker judges every word of the result, and only accepted
//! words are written into the code cache, the only memory the sandboxed
//! thread can execute. System calls leave the sandbox through the entry
//! slot and are served here.
//!
//! Who is trusted with what:
//!
//! * Proven (`checker`): the checker, the layout, and the gate. The gate
//!   sets up the memory, writes the nucleus's machine code (the entry
//!   code, the way out, the prologue and the start code) from its own
//!   constants, and is the one way to act on the sandbox afterwards.
//! * Trusted and not proven, in this crate: the host layer (`host`), which
//!   does what the gate asks with the host's system calls, and the three
//!   pieces below: the handler the entry code calls, the call of the
//!   prologue, and the fault handler, which sends a faulted thread to the
//!   way out or to an address the gate gave.
//! * Untrusted (`translator`, `supervisor`): the program and its ELF file,
//!   the loader, the translator, and the emulation of system calls. They
//!   have no `unsafe` and no standard library, and reach the system only
//!   through the gate.
//!
//! One thread, one tenant, no linking of blocks: a first run, not a fast
//! one.

#[cfg(not(all(target_os = "macos", target_arch = "aarch64")))]
compile_error!("keep runs on macOS on Apple Silicon only, so far");

pub mod host;

use checker::DATA_SIZE;
use checker::gate::{ENTER_OFFSET, EXIT_OFFSET, GUARD, Gate, PAGE_SIZE, Start};
use host::{HostLayer, PAGE};
use std::sync::atomic::{AtomicPtr, Ordering};
pub use supervisor::Stop;
use supervisor::{Fault, Supervisor};

/// The page size the guest is told. The host's is 16 KiB, which Linux on
/// arm64 does not have and gVisor does not accept; 64 KiB is a multiple of
/// it that both know.
const GUEST_PAGE: u64 = 65536;

/// One sandbox with one program in it.
pub struct Keep {
    gate: Gate<HostLayer>,
    supervisor: Supervisor,
    /// Guest address of the program's first instruction.
    entry: u64,
    /// Guest address of the initial stack pointer.
    stack: u64,
    stop: Option<Stop>,
    /// Where a thread that faulted in sandboxed code goes on, so that the
    /// guest can be told of the fault: the supervisor's fault stub, at an
    /// address the gate's `resume` gave. `None` if the gate gave none; a
    /// fault then ends the program.
    fault_entry: Option<u64>,
    /// The code-cache addresses of the fault stub. A fault in the stub
    /// itself ends the program.
    fault_stub: (u64, u64),
    /// A fault that is on its way to the supervisor.
    fault: Option<Fault>,
}

// For the handler and the fault handler: the sandbox that is running. One
// sandbox per process.
static RUNNING: AtomicPtr<Keep> = AtomicPtr::new(core::ptr::null_mut());

impl Keep {
    /// Set up a sandbox and load the program `file` into it, to be started
    /// with the arguments `args` (the first is the program's name) and the
    /// environment `env` (`NAME=VALUE`).
    pub fn load(file: &[u8], args: &[&str], env: &[&str]) -> Result<Keep, String> {
        // The gate reserves and checks the memory and writes the nucleus's
        // machine code. Everything after this line acts through the gate.
        let mut gate = Gate::setup(HostLayer::new(), handler as *const () as u64).ok_or(
            "the host has no memory for the sandbox, or put it where no layout is possible",
        )?;
        let layout = gate.layout();
        let program = supervisor::load(&mut gate, file, args, env, PAGE, GUEST_PAGE)?;
        let supervisor = Supervisor::new(&layout, &mut gate, program.memory)
            .map_err(|stop| format!("{stop:?}"))?;
        // The supervisor proposes where a faulted thread goes on, and the
        // gate decides, as for every other way into sandboxed code.
        let fault_stub = supervisor.fault_stub();
        let fault_entry = gate.resume(fault_stub.0);
        Ok(Keep {
            gate,
            supervisor,
            entry: program.entry,
            stack: program.stack,
            stop: None,
            fault_entry,
            fault_stub,
            fault: None,
        })
    }

    /// Address of the nucleus's page of machine code.
    pub fn page(&self) -> u64 {
        self.gate.layout().code_base - PAGE_SIZE
    }

    /// Note the guest's system calls from here on.
    pub fn trace(&mut self) {
        self.supervisor.trace = Some(Vec::new());
    }

    /// The system calls noted since `trace`: number, the first four
    /// arguments, result.
    pub fn traced(&self) -> &[(u64, [u64; 4], u64)] {
        self.supervisor.trace.as_deref().unwrap_or(&[])
    }

    /// The paths the program asked for since `trace` and did not find.
    pub fn missing(&self) -> &[String] {
        &self.supervisor.missing
    }

    /// The gate of this sandbox.
    pub fn gate(&mut self) -> &mut Gate<HostLayer> {
        &mut self.gate
    }

    /// Run the program until it stops.
    pub fn run(&mut self) -> Stop {
        let target = match self
            .supervisor
            .start(&mut self.gate, self.entry, self.stack)
        {
            Ok(a) => a,
            Err(stop) => return stop,
        };
        // The registers the sandbox relies on come from the gate.
        let Some(regs) = self.gate.start(self.stack, target) else {
            return Stop::Denied;
        };
        install_fault_handler();
        self.stop = None;
        RUNNING.store(self, Ordering::SeqCst);
        unsafe { enter(self.page() + ENTER_OFFSET, regs) };
        RUNNING.store(core::ptr::null_mut(), Ordering::SeqCst);
        self.stop
            .take()
            .expect("sandboxed code stopped without a reason")
    }

    /// For a fault at host address `addr`: the guest address, if it lies
    /// in the region or its guard zone.
    fn guest_addr(&self, addr: u64) -> Option<u64> {
        let off = addr.wrapping_sub(self.gate.layout().base);
        (off < DATA_SIZE + GUARD).then_some(off)
    }
}

/// Run sandboxed code: call the prologue at `prologue` on the nucleus's
/// page, as a function of the host's calling convention, with the gate's
/// start values as its five arguments. It saves the host's registers, puts
/// the arguments into `x24` to `x28` and `x30`, and jumps to the first. It
/// returns, through the way out, when the handler returns 0 or the fault
/// handler sends the thread there.
unsafe fn enter(prologue: u64, r: Start) {
    let f: extern "C" fn(u64, u64, u64, u64, u64) =
        unsafe { core::mem::transmute(prologue as usize) };
    f(r.rt, r.rs, r.ra, r.rc, r.rb)
}

/// Called by the entry code, on the nucleus's stack. The supervisor
/// proposes where the sandbox goes on, and the gate decides: the result is
/// an address from `Gate::resume`, or 0 to leave the sandbox.
extern "C" fn handler() -> u64 {
    let keep = unsafe { &mut *RUNNING.load(Ordering::SeqCst) };
    // A fault brought the thread here, through the fault stub: tell the
    // supervisor what the host saw.
    if let Some(fault) = keep.fault.take() {
        keep.supervisor.faulted(fault);
    }
    let stop = match keep.supervisor.entered(&mut keep.gate) {
        Ok(target) => match keep.gate.resume(target) {
            Some(addr) => return addr,
            None => Stop::Denied,
        },
        Err(stop) => stop,
    };
    keep.stop = Some(stop);
    0
}

/// A fault in sandboxed code. The handler runs on the nucleus's stack,
/// since `sp` never leaves it. Sandboxed code is recognised by the program
/// counter alone, and the proven `in_code` says whether it is one of the
/// code cache.
///
/// The thread goes on in one of two places, with all its registers as the
/// fault left them: in the supervisor's fault stub, at the address the
/// gate's `resume` gave, so that the supervisor can hand the fault to the
/// guest; or at the way out, which ends the sandbox. Nothing else is
/// changed here.
extern "C" fn on_fault(signal: i32, info: *mut libc::siginfo_t, uc: *mut libc::c_void) {
    unsafe {
        let uc = uc as *mut libc::ucontext_t;
        let ss = &mut (*(*uc).uc_mcontext).__ss;
        let keep = RUNNING.load(Ordering::SeqCst);
        if keep.is_null() || !checker::in_code(&(*keep).gate.layout(), ss.__pc) {
            // Not sandboxed code: a bug of the nucleus. Die the usual way.
            libc::signal(signal, libc::SIG_DFL);
            return;
        }
        let keep = &mut *keep;
        let pc = ss.__pc;
        let addr = (*info).si_addr as u64;
        let (addr, in_region) = match keep.guest_addr(addr) {
            Some(g) => (g, true),
            None => (addr, false),
        };
        let in_stub = pc >= keep.fault_stub.0 && pc < keep.fault_stub.1;
        match keep.fault_entry {
            // To the fault stub, unless the stub itself faulted or an
            // earlier fault has not arrived yet.
            Some(entry) if !in_stub && keep.fault.is_none() => {
                keep.fault = Some(Fault {
                    signal,
                    addr,
                    in_region,
                    pc,
                });
                ss.__pc = entry;
            }
            _ => {
                keep.stop = Some(Stop::Fault {
                    signal,
                    addr,
                    in_region,
                });
                ss.__pc = keep.page() + EXIT_OFFSET;
            }
        }
    }
}

fn install_fault_handler() {
    unsafe {
        let mut sa: libc::sigaction = core::mem::zeroed();
        sa.sa_sigaction =
            on_fault as extern "C" fn(i32, *mut libc::siginfo_t, *mut libc::c_void) as usize;
        sa.sa_flags = libc::SA_SIGINFO;
        libc::sigemptyset(&mut sa.sa_mask);
        for signal in [libc::SIGSEGV, libc::SIGBUS, libc::SIGILL] {
            libc::sigaction(signal, &sa, core::ptr::null_mut());
        }
    }
}
