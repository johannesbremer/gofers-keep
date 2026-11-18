//! `keep`: runs a static arm64 Linux program in the sandbox, on macOS on
//! Apple Silicon.
//!
//! The program's code never runs as it is. The translator rewrites it block
//! by block, the checker judges every word of the result, and only accepted
//! words are written into the code cache, the only memory the sandboxed
//! thread can execute. System calls leave the sandbox through the entry
//! slots and are served here.
//!
//! What is trusted in this crate: the host layer (`host`), the entry code
//! (`tramp`), and the handler and system calls below. What is not: the
//! program, its ELF file (`elf`), and the translator.
//!
//! One thread, one tenant, no linking of blocks: a first run, not a fast
//! one.

#[cfg(not(all(target_os = "macos", target_arch = "aarch64")))]
compile_error!("keep runs on macOS on Apple Silicon only, so far");

pub mod elf;
pub mod host;
pub mod tramp;

use checker::{CODE_SIZE, DATA_SIZE, Layout};
use host::{Cache, GUARD, PAGE, Region};
use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering};
use tramp::Frame;
use translator::{CTX, CTX_PC, Entries};

/// Why sandboxed code stopped.
#[derive(Debug, PartialEq)]
pub enum Stop {
    /// The program called `exit`.
    Exit(i32),
    /// A load, store or instruction of the sandbox faulted. `addr` is the
    /// address it touched, as a guest address if it lies in the region or
    /// its guard zone.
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
    /// The translator emitted a word the checker refuses. A bug of the
    /// translator; nothing was installed.
    Refused { pc: u64, word: u32 },
}

/// Guest address of the top of the initial stack, and its size.
const STACK_TOP: u64 = 0xF000_0000;
const STACK_SIZE: u64 = 1 << 20;
/// First code-cache address for translated blocks, after the entry slots.
const FIRST_BLOCK: u64 = 64;

/// One sandbox with one program in it.
pub struct Keep {
    layout: Layout,
    region: Region,
    cache: Cache,
    entries: Entries,
    /// Next free address of the code cache.
    next: u64,
    /// Guest address of a block's first instruction to its address in the
    /// code cache.
    blocks: HashMap<u64, u64>,
    /// Committed guest memory, as page ranges.
    mapped: Vec<(u64, u64)>,
    entry: u64,
    stack: u64,
    stop: Option<Stop>,
}

// For the fault handler: where sandboxed code lies, and where to send a
// thread that faulted in it. One sandbox per process.
static CODE_LO: AtomicU64 = AtomicU64::new(0);
static CODE_HI: AtomicU64 = AtomicU64::new(0);
static BLOB_EXIT: AtomicU64 = AtomicU64::new(0);

impl Keep {
    /// Set up a sandbox and load the program `file` into it.
    pub fn load(file: &[u8], arg0: &str) -> Result<Keep, String> {
        let io = |what: &str, e: std::io::Error| format!("{what}: {e}");
        let region = Region::reserve().map_err(|e| io("reserving the region", e))?;
        let cache = Cache::reserve().map_err(|e| io("reserving the code cache", e))?;
        let layout = checker::layout(region.base, GUARD, cache.code_base)
            .ok_or("the host placed the region or the code cache where no layout is possible")?;
        cache.write_entries(tramp::blob(), tramp::ENTRIES);
        let entries = Entries {
            syscall: cache.code_base,
            resolve: cache.code_base + 4,
            unsupported: cache.code_base + 8,
        };
        let mut keep = Keep {
            layout,
            next: cache.code_base + FIRST_BLOCK,
            region,
            cache,
            entries,
            blocks: HashMap::new(),
            mapped: Vec::new(),
            entry: 0,
            stack: 0,
            stop: None,
        };
        // The context block, the program, the stack.
        keep.commit(CTX, PAGE)?;
        let image = elf::parse(file, CTX + PAGE, STACK_TOP - STACK_SIZE)?;
        for s in &image.segments {
            keep.commit(s.addr, s.mem_size)?;
            keep.write(s.addr, &s.data)
                .ok_or("segment outside committed memory")?;
        }
        keep.entry = image.entry;
        keep.commit(STACK_TOP - STACK_SIZE, STACK_SIZE)?;
        keep.stack = keep
            .initial_stack(arg0)
            .ok_or("the initial stack does not fit")?;
        Ok(keep)
    }

    fn commit(&mut self, g: u64, len: u64) -> Result<(), String> {
        let range = self
            .region
            .commit(g, len)
            .map_err(|e| format!("committing guest memory: {e}"))?;
        self.mapped.push(range);
        Ok(())
    }

    /// The host address of guest bytes `g..g + len`, if all of them are in
    /// one committed range.
    fn host_addr(&self, g: u64, len: u64) -> Option<u64> {
        let end = g.checked_add(len)?;
        self.mapped
            .iter()
            .any(|(lo, hi)| *lo <= g && end <= *hi)
            .then(|| self.region.base + g)
    }

    fn write(&mut self, g: u64, bytes: &[u8]) -> Option<()> {
        let p = self.host_addr(g, bytes.len() as u64)?;
        unsafe { core::ptr::copy_nonoverlapping(bytes.as_ptr(), p as *mut u8, bytes.len()) };
        Some(())
    }

    fn read_u32(&self, g: u64) -> Option<u32> {
        let p = self.host_addr(g, 4)?;
        Some(unsafe { core::ptr::read_unaligned(p as *const u32) })
    }

    fn read_u64(&self, g: u64) -> Option<u64> {
        let p = self.host_addr(g, 8)?;
        Some(unsafe { core::ptr::read_unaligned(p as *const u64) })
    }

    /// What Linux puts on a new program's stack: argument count, argument
    /// and environment pointers, and the auxiliary vector. Returns the
    /// guest stack pointer.
    fn initial_stack(&mut self, arg0: &str) -> Option<u64> {
        let mut top = STACK_TOP;
        // 16 bytes for AT_RANDOM. They are not random yet.
        top -= 16;
        let random = top;
        self.write(random, &[0x5a; 16])?;
        top -= arg0.len() as u64 + 1;
        let name = top;
        self.write(name, arg0.as_bytes())?;
        self.write(name + arg0.len() as u64, &[0])?;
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
            self.write(sp + 8 * i as u64, &w.to_le_bytes())?;
        }
        Some(sp)
    }

    /// The code-cache address of the block for guest address `pc`,
    /// translating it first if there is none yet.
    fn block(&mut self, pc: u64) -> Result<u64, Stop> {
        if pc >= DATA_SIZE || pc % 4 != 0 {
            return Err(Stop::BadJump { pc });
        }
        if let Some(a) = self.blocks.get(&pc) {
            return Ok(*a);
        }
        let at = self.next;
        let words = translator::translate(&mut |g| self.read_u32(g), pc, at, &self.entries);
        // What the translator returns is untrusted: every word passes the
        // checker on its way in.
        for (i, w) in words.iter().enumerate() {
            self.cache
                .install(&self.layout, at + 4 * i as u64, *w)
                .map_err(|r| Stop::Refused { pc, word: r.word })?;
        }
        self.next = at + 4 * words.len() as u64;
        self.blocks.insert(pc, at);
        Ok(at)
    }

    /// Serve the system call in `frame`. The result goes into the
    /// sandbox's `x0`.
    fn syscall(&mut self, frame: &mut Frame) -> Result<(), Stop> {
        const EBADF: u64 = 9;
        const EFAULT: u64 = 14;
        const ENOSYS: u64 = 38;
        let arg = frame.regs;
        let result = match arg[8] {
            // write(fd, buf, count), to standard output and standard error
            64 => {
                let count = arg[2].min(1 << 30);
                if arg[0] != 1 && arg[0] != 2 {
                    EBADF.wrapping_neg()
                } else if let Some(p) = self.host_addr(arg[1], count) {
                    let n = unsafe {
                        libc::write(arg[0] as i32, p as *const libc::c_void, count as usize)
                    };
                    if n < 0 {
                        (std::io::Error::last_os_error().raw_os_error().unwrap_or(5) as u64)
                            .wrapping_neg()
                    } else {
                        n as u64
                    }
                } else {
                    EFAULT.wrapping_neg()
                }
            }
            // exit, exit_group
            93 | 94 => return Err(Stop::Exit(arg[0] as i32)),
            _ => ENOSYS.wrapping_neg(),
        };
        frame.regs[0] = result;
        Ok(())
    }

    /// Sandboxed code has entered the nucleus through entry slot `id`.
    /// Returns the code-cache address to continue at.
    fn entered(&mut self, frame: &mut Frame, id: u64) -> Result<u64, Stop> {
        // The guest address to continue at. The sandbox wrote it, so it can
        // be anything.
        let pc = self
            .read_u64(CTX_PC)
            .expect("the context block is committed");
        match id {
            0 => self.syscall(frame)?,
            1 => {}
            _ => {
                return Err(Stop::Unsupported {
                    pc,
                    word: self.read_u32(pc),
                });
            }
        }
        self.block(pc)
    }

    /// Run the program until it stops.
    pub fn run(&mut self) -> Stop {
        let start = match self.block(self.entry) {
            Ok(a) => a,
            Err(stop) => return stop,
        };
        let base = self.region.base;
        let mut frame = Frame {
            regs: [0; 31],
            nzcv: 0,
            handler: handler as extern "C" fn(*mut Frame, u64) -> u64 as usize as u64,
            ctx: self as *mut Keep as u64,
            pad: [0; 4],
        };
        // The reserved registers, as the invariant of the proofs wants them
        // before the first instruction.
        frame.regs[24] = start;
        frame.regs[25] = base + self.stack;
        frame.regs[26] = base;
        frame.regs[27] = self.cache.code_base;
        frame.regs[28] = base;
        CODE_LO.store(self.cache.code_base, Ordering::SeqCst);
        CODE_HI.store(self.cache.code_base + CODE_SIZE, Ordering::SeqCst);
        BLOB_EXIT.store(
            self.cache.entry_code + tramp::blob_exit_offset(),
            Ordering::SeqCst,
        );
        install_fault_handler();
        self.stop = None;
        unsafe { tramp::keep_enter(&frame) };
        self.stop
            .take()
            .expect("sandboxed code stopped without a reason")
    }

    /// For a fault at host address `addr`: the guest address, if it lies
    /// in the region or its guard zone.
    fn guest_addr(&self, addr: u64) -> Option<u64> {
        let off = addr.wrapping_sub(self.region.base);
        (off < DATA_SIZE + GUARD).then_some(off)
    }
}

/// Called by the entry code, on the nucleus's stack, with the sandbox's
/// registers saved in `frame`.
extern "C" fn handler(frame: *mut Frame, id: u64) -> u64 {
    let frame = unsafe { &mut *frame };
    let keep = unsafe { &mut *(frame.ctx as *mut Keep) };
    match keep.entered(frame, id) {
        Ok(addr) => {
            frame.regs[24] = addr;
            1
        }
        Err(stop) => {
            keep.stop = Some(stop);
            0
        }
    }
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
        let frame = ss.__sp as *mut Frame;
        let keep = &mut *((*frame).ctx as *mut Keep);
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
