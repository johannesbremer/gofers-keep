//! `keep`: runs a static arm64 Linux program in the sandbox, on macOS on
//! Apple Silicon.
//!
//! The program's code never runs as it is. The translator rewrites it block
//! by block, the checker judges every word of the result, and only accepted
//! words are written into the code cache, the only memory the sandboxed
//! thread can execute. System calls leave the sandbox through the entry
//! slots and are served here.
//!
//! Who is trusted with what:
//!
//! * Proven (`checker`): the checker, the layout, and the gate, through
//!   which everything below the line acts.
//! * Trusted and not proven, in this crate: the host layer (`host`), the
//!   entry code (`tramp`), and the few lines below that pass registers
//!   between the entry code and the gate, start the sandbox, and catch
//!   faults.
//! * Untrusted: the program and its ELF file (`elf`), the translator, and
//!   the supervisor, which finds blocks and emulates system calls. They
//!   have no `unsafe` and reach the system only through the gate.
//!
//! One thread, one tenant, no linking of blocks: a first run, not a fast
//! one.

#[cfg(not(all(target_os = "macos", target_arch = "aarch64")))]
compile_error!("keep runs on macOS on Apple Silicon only, so far");

pub mod elf;
pub mod host;
pub mod tramp;

use checker::CODE_SIZE;
use checker::DATA_SIZE;
use checker::gate::Gate;
use host::{GUARD, HostLayer, PAGE};
use std::sync::atomic::{AtomicPtr, AtomicU64, Ordering};
pub use supervisor::Stop;
use supervisor::{Memory, Supervisor};
use translator::CTX;

/// Guest address of the top of the initial stack, and its size.
const STACK_TOP: u64 = 0xF000_0000;
const STACK_SIZE: u64 = 1 << 20;

/// One sandbox with one program in it.
pub struct Keep {
    gate: Gate<HostLayer>,
    supervisor: Supervisor,
    /// Guest address of the program's first instruction.
    entry: u64,
    /// Guest address of the initial stack pointer.
    stack: u64,
    /// Address of the way out of the entry code.
    blob_exit: u64,
    stop: Option<Stop>,
}

// For the fault handler: where sandboxed code lies, and where to send a
// thread that faulted in it. One sandbox per process.
static CODE_LO: AtomicU64 = AtomicU64::new(0);
static CODE_HI: AtomicU64 = AtomicU64::new(0);
static BLOB_EXIT: AtomicU64 = AtomicU64::new(0);
// For the handler and the fault handler: the sandbox that is running.
static RUNNING: AtomicPtr<Keep> = AtomicPtr::new(core::ptr::null_mut());

impl Keep {
    /// Set up a sandbox and load the program `file` into it.
    pub fn load(file: &[u8], arg0: &str) -> Result<Keep, String> {
        let io = |what: &str, e: std::io::Error| format!("{what}: {e}");
        if !tramp::intact() {
            return Err("this binary's entry code is not as it was written".into());
        }
        let mut host = HostLayer::reserve(&tramp::blob(handler))
            .map_err(|e| io("reserving the region and the code cache", e))?;
        let layout = checker::layout(host.region.base, GUARD, host.cache.code_base)
            .ok_or("the host placed the region or the code cache where no layout is possible")?;
        // The context block, the program, the stack.
        host.commit(CTX, PAGE)
            .map_err(|e| io("committing guest memory", e))?;
        let image = elf::parse(file, CTX + PAGE, STACK_TOP - STACK_SIZE)?;
        let mut end = CTX + PAGE;
        for s in &image.segments {
            end = end.max(s.addr + s.mem_size);
            host.commit(s.addr, s.mem_size)
                .map_err(|e| io("committing guest memory", e))?;
            host.load(s.addr, &s.data)
                .ok_or("segment outside committed memory")?;
        }
        host.commit(STACK_TOP - STACK_SIZE, STACK_SIZE)
            .map_err(|e| io("committing guest memory", e))?;
        let stack = initial_stack(&mut host, arg0).ok_or("the initial stack does not fit")?;
        let blob_exit = host.cache.entry_code + tramp::blob_exit_offset();
        // From here on the host layer is behind the gate.
        let mut gate = Gate::new(layout, host);
        // The guest's memory grows between the program and the stack, with
        // a page that stays empty below the stack.
        let memory = Memory::new(PAGE, end, STACK_TOP - STACK_SIZE - PAGE);
        let supervisor =
            Supervisor::new(&layout, &mut gate, memory).map_err(|stop| format!("{stop:?}"))?;
        Ok(Keep {
            gate,
            supervisor,
            entry: image.entry,
            stack,
            blob_exit,
            stop: None,
        })
    }

    /// Run the program until it stops.
    pub fn run(&mut self) -> Stop {
        let target = match self.supervisor.start(&mut self.gate, self.entry) {
            Ok(a) => a,
            Err(stop) => return stop,
        };
        // The registers the sandbox relies on come from the gate.
        let Some(regs) = self.gate.start(self.stack, target) else {
            return Stop::Denied;
        };
        let layout = self.gate.layout();
        CODE_LO.store(layout.code_base, Ordering::SeqCst);
        CODE_HI.store(layout.code_base + CODE_SIZE, Ordering::SeqCst);
        BLOB_EXIT.store(self.blob_exit, Ordering::SeqCst);
        install_fault_handler();
        self.stop = None;
        RUNNING.store(self, Ordering::SeqCst);
        unsafe { tramp::keep_enter(regs.rt, regs.rs, regs.ra, regs.rc, regs.rb) };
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

/// What Linux puts on a new program's stack: argument count, argument and
/// environment pointers, and the auxiliary vector. Returns the guest stack
/// pointer.
fn initial_stack(host: &mut HostLayer, arg0: &str) -> Option<u64> {
    let mut top = STACK_TOP;
    // 16 bytes for AT_RANDOM. They are not random yet.
    top -= 16;
    let random = top;
    host.load(random, &[0x5a; 16])?;
    top -= arg0.len() as u64 + 1;
    let name = top;
    host.load(name, arg0.as_bytes())?;
    host.load(name + arg0.len() as u64, &[0])?;
    let words: [u64; 10] = [
        1,    // argc
        name, // argv[0]
        0,    // end of argv
        0,    // end of envp
        6,    // AT_PAGESZ
        PAGE, 25, // AT_RANDOM
        random, 0, // AT_NULL
        0,
    ];
    let sp = (top - 8 * words.len() as u64) / 16 * 16;
    for (i, w) in words.iter().enumerate() {
        host.load(sp + 8 * i as u64, &w.to_le_bytes())?;
    }
    Some(sp)
}

/// Called by the entry code, on the nucleus's stack. The supervisor
/// proposes where the sandbox goes on, and the gate decides: the result is
/// an address from `Gate::resume`, or 0 to leave the sandbox.
extern "C" fn handler() -> u64 {
    let keep = unsafe { &mut *RUNNING.load(Ordering::SeqCst) };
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

/// A fault in sandboxed code ends the sandbox: the thread continues at the
/// exit of the entry code, which returns from `keep_enter`. The handler
/// runs on the nucleus's stack, since `sp` never leaves it. Sandboxed code
/// is recognised by the program counter alone.
extern "C" fn on_fault(signal: i32, info: *mut libc::siginfo_t, uc: *mut libc::c_void) {
    unsafe {
        let uc = uc as *mut libc::ucontext_t;
        let ss = &mut (*(*uc).uc_mcontext).__ss;
        let pc = ss.__pc;
        if pc < CODE_LO.load(Ordering::SeqCst) || pc >= CODE_HI.load(Ordering::SeqCst) {
            // Not sandboxed code: a bug of the nucleus. Die the usual way.
            libc::signal(signal, libc::SIG_DFL);
            return;
        }
        let keep = &mut *RUNNING.load(Ordering::SeqCst);
        let addr = (*info).si_addr as u64;
        keep.stop = Some(match keep.guest_addr(addr) {
            Some(g) => Stop::Fault {
                signal,
                addr: g,
                in_region: true,
            },
            None => Stop::Fault {
                signal,
                addr,
                in_region: false,
            },
        });
        ss.__pc = BLOB_EXIT.load(Ordering::SeqCst);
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
