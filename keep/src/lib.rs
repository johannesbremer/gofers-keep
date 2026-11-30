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
//! A program in the sandbox can be a kernel that runs applications of its
//! own. Each address space it asks for is one more sandbox of the same
//! kind, set up by the same gate code, and sandboxed code only ever gets
//! from one sandbox to another through the host: out by the way out, in by
//! the prologue.
//!
//! One thread, one tenant, no linking of blocks: a first run, not a fast
//! one.

#[cfg(not(all(target_os = "macos", target_arch = "aarch64")))]
compile_error!("keep runs on macOS on Apple Silicon only, so far");

pub mod control;
mod errors;
pub mod exec;
pub mod files;
pub mod heap;
pub mod host;
pub mod limits;
pub mod net;
pub mod outside;

use checker::DATA_SIZE;
use checker::gate::{ENTER_OFFSET, EXIT_OFFSET, GUARD, Gate, PAGE_SIZE, Start, apart};
use host::{HostLayer, PAGE};
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU64, Ordering};

/// What `keep` takes from the system's allocator is counted (`heap.rs`).
#[global_allocator]
static HEAP: heap::Counted = heap::Counted;
pub use supervisor::Stop;
use supervisor::{Fault, Go, Sandboxes, Supervisor};

/// The page size the guest is told. The host's is 16 KiB, which Linux on
/// arm64 does not have and gVisor does not accept; 64 KiB is a multiple of
/// it that both know.
const GUEST_PAGE: u64 = 65536;

/// The sandboxes of the tenant: the program's own, and one for each
/// address space that a kernel in the sandbox asked for.
struct Boxes {
    gates: Vec<Gate<HostLayer>>,
    /// The supervisor asked for one more. `run` sets it up before
    /// sandboxed code goes on.
    want: bool,
    /// There is no room for another one.
    full: bool,
}

impl Sandboxes<HostLayer> for Boxes {
    fn gate(&mut self, i: usize) -> Option<&mut Gate<HostLayer>> {
        self.gates.get_mut(i)
    }

    fn want(&mut self) -> bool {
        self.want = !self.full;
        self.want
    }
}

/// How many sandboxes a tenant can have. Each takes 20 GiB of this
/// process's address space, whatever is in it.
const MOST_SANDBOXES: usize = 64;

impl Boxes {
    /// Set up one more sandbox, as the first one: the gate reserves and
    /// checks the memory and writes the nucleus's machine code. Called
    /// only while no sandboxed code is under way.
    fn grow(&mut self) {
        if self.gates.len() >= MOST_SANDBOXES {
            self.full = true;
            return;
        }
        match Gate::setup(HostLayer::new(), handler_entry as *const () as u64) {
            // Only a sandbox that shares no memory with the others, which
            // the proven `apart` decides.
            Some(gate)
                if self
                    .gates
                    .iter()
                    .all(|g| apart(&g.layout(), &gate.layout())) =>
            {
                self.gates.push(gate)
            }
            _ => self.full = true,
        }
    }
}

/// A tenant: a program in its sandbox, and the sandboxes of the
/// applications it runs, if it is a kernel.
pub struct Keep {
    boxes: Boxes,
    supervisor: Supervisor,
    /// Guest address of the program's first instruction.
    entry: u64,
    /// Guest address of the initial stack pointer.
    stack: u64,
    stop: Option<Stop>,
    /// The sandbox whose code runs, or is about to.
    current: usize,
    /// Where sandboxed code is to go on, when that is in another sandbox
    /// than the current one: the handler left the current one for it.
    next: Option<Go>,
    /// Where a thread that faulted in sandboxed code of the current
    /// sandbox goes on, so that the guest can be told of the fault: the
    /// supervisor's fault stub, at an address the gate's `resume` gave.
    /// `None` if the gate gave none; a fault then ends the program.
    fault_entry: Option<u64>,
    /// The code-cache addresses of that fault stub. A fault in the stub
    /// itself ends the program.
    fault_stub: (u64, u64),
    /// A fault that is on its way to the supervisor.
    fault: Option<Fault>,
    /// Show the noted system calls as they are made, and do not keep them.
    live: bool,
}

// For the handler and the fault handler: the tenant that is running. One
// tenant per process.
static RUNNING: AtomicPtr<Keep> = AtomicPtr::new(core::ptr::null_mut());

// The host address of the SIMD and floating-point registers in the context
// block of the sandbox whose code runs (`translator::CTX_V`). While
// sandboxed code runs, the guest's SIMD and floating-point registers are
// the machine's; while the handler runs, and whenever no sandboxed code
// runs, they are there.
static VREGS: AtomicU64 = AtomicU64::new(0);

// Whether this process has its tenant already. The handlers find the
// tenant in `RUNNING`, and the host layer counts memory for the process:
// there is one.
static LOADED: AtomicBool = AtomicBool::new(false);

impl Keep {
    /// Set up a sandbox and load the program `file` into it, to be started
    /// with the arguments `args` (the first is the program's name) and the
    /// environment `env` (`NAME=VALUE`).
    pub fn load(file: &[u8], args: &[&str], env: &[&str]) -> Result<Keep, String> {
        if LOADED.swap(true, Ordering::SeqCst) {
            return Err("this process has its tenant already".into());
        }
        // The gate reserves and checks the memory and writes the nucleus's
        // machine code. Everything after this line acts through the gate.
        let mut gate = Gate::setup(HostLayer::new(), handler_entry as *const () as u64).ok_or(
            "the host has no memory for the sandbox, or put it where no layout is possible",
        )?;
        let layout = gate.layout();
        let program = supervisor::load(&mut gate, file, args, env, PAGE, GUEST_PAGE)?;
        let supervisor = Supervisor::new(&layout, &mut gate, program.memory)
            .map_err(|stop| format!("{stop:?}"))?;
        Ok(Keep {
            boxes: Boxes {
                gates: vec![gate],
                want: false,
                full: false,
            },
            supervisor,
            entry: program.entry,
            stack: program.stack,
            stop: None,
            current: 0,
            next: None,
            fault_entry: None,
            fault_stub: (0, 0),
            fault: None,
            live: false,
        })
    }

    /// Address of the nucleus's page of machine code of the current
    /// sandbox.
    pub fn page(&self) -> u64 {
        self.boxes.gates[self.current].layout().code_base - PAGE_SIZE
    }

    /// Give the guest the host's time and random numbers: its clock goes
    /// with the host's, a sleep lasts as long as it says, and `getrandom`
    /// gives the host's random bytes. Without this the guest's time and
    /// random bytes are its own, and a run can be repeated exactly.
    pub fn real_time(&mut self) {
        self.supervisor.real_time(&self.boxes.gates[0]);
    }

    /// Note the guest's system calls from here on.
    pub fn trace(&mut self) {
        self.supervisor.trace = Some(Vec::new());
    }

    /// Note the guest's system calls from here on, and show each on
    /// standard error when it has been made.
    pub fn trace_live(&mut self) {
        self.trace();
        self.live = true;
    }

    /// The system calls noted since `trace`: number, the first four
    /// arguments, result.
    pub fn traced(&self) -> &[(u64, [u64; 4], u64)] {
        self.supervisor.trace.as_deref().unwrap_or(&[])
    }

    /// The instructions of applications that are not translated, as far
    /// as applications came to them: address and word.
    /// Count how often each instruction word is emulated.
    pub fn count_emulated(&mut self) {
        self.supervisor.emulated_counts = Some(Default::default());
    }

    /// How often the nucleus was entered, and what for.
    pub fn counts(&self) -> supervisor::Counts {
        self.supervisor.counts
    }

    /// How many blocks were translated in all sandboxes, how many were
    /// dropped because their code changed, and how many instructions
    /// became how many words.
    pub fn blocks(&self) -> [u64; 4] {
        self.supervisor.blocks()
    }

    /// The instruction words that were emulated, the most frequent first,
    /// if they were counted.
    pub fn emulated(&self) -> Vec<(u32, u64)> {
        let mut v: Vec<(u32, u64)> = self
            .supervisor
            .emulated_counts
            .iter()
            .flat_map(|m| m.iter().map(|(&w, &n)| (w, n)))
            .collect();
        v.sort_by(|a, b| b.1.cmp(&a.1));
        v
    }

    pub fn untranslated(&self) -> &[(u64, Option<u32>)] {
        &self.supervisor.untranslated
    }

    /// The paths the program asked for since `trace` and did not find.
    pub fn missing(&self) -> &[String] {
        &self.supervisor.missing
    }

    /// The gate of the program's own sandbox.
    pub fn gate(&mut self) -> &mut Gate<HostLayer> {
        &mut self.boxes.gates[0]
    }

    /// Run the program until it stops.
    pub fn run(&mut self) -> Stop {
        let this: *mut Keep = self;
        // From here on the tenant is reached through this pointer alone.
        // While sandboxed code runs, the handler and the fault handler
        // reach it through `RUNNING`, and no reference to it is held
        // here across that.
        unsafe { Keep::run_at(this) }
    }

    /// `run`, for the tenant at `this`. No reference to the tenant lives
    /// across `enter`.
    unsafe fn run_at(this: *mut Keep) -> Stop {
        let mut go = {
            let keep = unsafe { &mut *this };
            let target =
                match keep
                    .supervisor
                    .start(&mut keep.boxes.gates[0], keep.entry, keep.stack)
                {
                    Ok(a) => a,
                    Err(stop) => return stop,
                };
            install_fault_handler();
            // Signals for `keep` are the tenant's to act on, from here on.
            outside::note_signals();
            keep.stop = None;
            Go { sandbox: 0, target }
        };
        RUNNING.store(this, Ordering::SeqCst);
        // Sandboxed code runs in one sandbox at a time. When the
        // supervisor wants it to go on in another one, the handler leaves
        // the sandbox, and the next round here enters the other.
        loop {
            let (prologue, regs) = {
                let keep = unsafe { &mut *this };
                // No sandboxed code is under way: the time to set up a
                // sandbox the supervisor asked for.
                if keep.boxes.want {
                    keep.boxes.want = false;
                    keep.boxes.grow();
                }
                let Some(gate) = keep.boxes.gates.get(go.sandbox) else {
                    keep.stop = Some(Stop::Denied);
                    break;
                };
                keep.current = go.sandbox;
                // The supervisor proposes where a faulted thread goes on,
                // and the gate decides, as for every other way into
                // sandboxed code.
                keep.fault_stub = keep.supervisor.fault_stub(go.sandbox).unwrap_or((0, 0));
                keep.fault_entry = gate.resume(keep.fault_stub.0);
                // The registers the sandbox relies on come from the gate.
                // The guest's own, its stack pointer among them, are in
                // its context block, and the code at the target loads
                // them.
                let Some(regs) = gate.start(0, go.target) else {
                    keep.stop = Some(Stop::Denied);
                    break;
                };
                VREGS.store(gate.layout().base + translator::CTX_V, Ordering::SeqCst);
                (keep.page() + ENTER_OFFSET, regs)
            };
            host::code_written();
            unsafe { enter(prologue, regs) };
            match unsafe { (*this).next.take() } {
                Some(next) => go = next,
                None => break,
            }
        }
        RUNNING.store(core::ptr::null_mut(), Ordering::SeqCst);
        unsafe { (*this).stop.take() }.unwrap_or(Stop::Denied)
    }

    /// For a fault at host address `addr`: the guest address, if it lies
    /// in the region of the current sandbox or its guard zone.
    fn guest_addr(&self, addr: u64) -> Option<u64> {
        let off = addr.wrapping_sub(self.boxes.gates[self.current].layout().base);
        (off < DATA_SIZE + GUARD).then_some(off)
    }
}

/// Run sandboxed code: call the prologue at `prologue` on the nucleus's
/// page, as a function of the host's calling convention, with the gate's
/// start values as its five arguments. It saves the host's registers, puts
/// the arguments into `x24` to `x28` and `x30`, and jumps to the first. It
/// returns, through the way out, when the handler returns 0 or the fault
/// handler sends the thread there.
///
/// The guest's SIMD and floating-point registers are loaded from the
/// context block first, and floating point is set to its defaults (FPCR 0:
/// rounding to nearest, no flushing to zero, no traps), which is what the
/// guest gets: it cannot change them. The prologue keeps `d8` to `d15` for
/// the host, which now hold the guest's values; the host's own are kept
/// here.
unsafe fn enter(prologue: u64, r: Start) {
    let v = VREGS.load(Ordering::SeqCst);
    unsafe {
        core::arch::asm!(
            "ldp q0, q1, [{v}, #0]",
            "ldp q2, q3, [{v}, #32]",
            "ldp q4, q5, [{v}, #64]",
            "ldp q6, q7, [{v}, #96]",
            "ldp q8, q9, [{v}, #128]",
            "ldp q10, q11, [{v}, #160]",
            "ldp q12, q13, [{v}, #192]",
            "ldp q14, q15, [{v}, #224]",
            "ldp q16, q17, [{v}, #256]",
            "ldp q18, q19, [{v}, #288]",
            "ldp q20, q21, [{v}, #320]",
            "ldp q22, q23, [{v}, #352]",
            "ldp q24, q25, [{v}, #384]",
            "ldp q26, q27, [{v}, #416]",
            "ldp q28, q29, [{v}, #448]",
            "ldp q30, q31, [{v}, #480]",
            "msr fpcr, xzr",
            "blr {f}",
            v = in(reg) v,
            f = in(reg) prologue,
            in("x0") r.rt,
            in("x1") r.rs,
            in("x2") r.ra,
            in("x3") r.rc,
            in("x4") r.rb,
            clobber_abi("C"),
            out("v8") _,
            out("v9") _,
            out("v10") _,
            out("v11") _,
            out("v12") _,
            out("v13") _,
            out("v14") _,
            out("v15") _,
        );
    }
}

/// What the entry code calls: the handler, with the guest's SIMD and
/// floating-point registers moved to the context block before it runs and
/// back after, since the handler and the supervisor use the machine's.
/// The supervisor reads and changes them there. x16 and x17 are free to
/// use at a call.
#[unsafe(naked)]
extern "C" fn handler_entry() -> u64 {
    core::arch::naked_asm!(
        "adrp x16, {vregs}@PAGE",
        "ldr x16, [x16, {vregs}@PAGEOFF]",
        "stp q0, q1, [x16, #0]",
        "stp q2, q3, [x16, #32]",
        "stp q4, q5, [x16, #64]",
        "stp q6, q7, [x16, #96]",
        "stp q8, q9, [x16, #128]",
        "stp q10, q11, [x16, #160]",
        "stp q12, q13, [x16, #192]",
        "stp q14, q15, [x16, #224]",
        "stp q16, q17, [x16, #256]",
        "stp q18, q19, [x16, #288]",
        "stp q20, q21, [x16, #320]",
        "stp q22, q23, [x16, #352]",
        "stp q24, q25, [x16, #384]",
        "stp q26, q27, [x16, #416]",
        "stp q28, q29, [x16, #448]",
        "stp q30, q31, [x16, #480]",
        "stp x29, x30, [sp, #-16]!",
        "mov x29, sp",
        "bl {handler}",
        "ldp x29, x30, [sp], #16",
        "adrp x16, {vregs}@PAGE",
        "ldr x16, [x16, {vregs}@PAGEOFF]",
        "ldp q0, q1, [x16, #0]",
        "ldp q2, q3, [x16, #32]",
        "ldp q4, q5, [x16, #64]",
        "ldp q6, q7, [x16, #96]",
        "ldp q8, q9, [x16, #128]",
        "ldp q10, q11, [x16, #160]",
        "ldp q12, q13, [x16, #192]",
        "ldp q14, q15, [x16, #224]",
        "ldp q16, q17, [x16, #256]",
        "ldp q18, q19, [x16, #288]",
        "ldp q20, q21, [x16, #320]",
        "ldp q22, q23, [x16, #352]",
        "ldp q24, q25, [x16, #384]",
        "ldp q26, q27, [x16, #416]",
        "ldp q28, q29, [x16, #448]",
        "ldp q30, q31, [x16, #480]",
        "ret",
        vregs = sym VREGS,
        handler = sym handler,
    )
}

/// Called by the entry code, on the nucleus's stack. The supervisor
/// proposes where sandboxed code goes on, and the gate decides: the result
/// is an address from `Gate::resume` of the current sandbox, or 0 to leave
/// it. It is left when the program is over, when sandboxed code is to go
/// on in another sandbox, which `run` then enters, and when the supervisor
/// asked for one more sandbox, which `run` then sets up.
extern "C" fn handler() -> u64 {
    let keep = unsafe { &mut *RUNNING.load(Ordering::SeqCst) };
    // A fault brought the thread here, through the fault stub: tell the
    // supervisor what the host saw.
    if let Some(fault) = keep.fault.take() {
        keep.supervisor.faulted(fault);
    }
    let entered = keep.supervisor.entered(&mut keep.boxes);
    if keep.live {
        for (nr, a, result) in keep.supervisor.trace.iter_mut().flat_map(|t| t.drain(..)) {
            eprintln!(
                "keep: syscall {nr}({:#x}, {:#x}, {:#x}, {:#x}) = {:#x}",
                a[0], a[1], a[2], a[3], result
            );
        }
    }
    let stop = match entered {
        Ok(go) if go.sandbox == keep.current && !keep.boxes.want => {
            match keep.boxes.gates[keep.current].resume(go.target) {
                Some(addr) => {
                    // The code written while the handler ran is seen
                    // before it runs.
                    host::code_written();
                    return addr;
                }
                None => Stop::Denied,
            }
        }
        Ok(go) => {
            keep.next = Some(go);
            host::code_written();
            return 0;
        }
        Err(stop) => stop,
    };
    keep.stop = Some(stop);
    host::code_written();
    0
}

/// A fault in sandboxed code. The handler runs on the nucleus's stack,
/// since `sp` never leaves it. Sandboxed code is recognised by the program
/// counter alone, and the proven `in_code` says whether it is one of the
/// code cache of the sandbox that was entered.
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
        if keep.is_null()
            || !checker::in_code(&(&(*keep).boxes.gates)[(*keep).current].layout(), ss.__pc)
        {
            // Not sandboxed code: a bug of the nucleus. Die the usual way,
            // with the terminal as it was.
            outside::give_back_terminal();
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
