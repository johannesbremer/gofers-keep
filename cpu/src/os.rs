//! What the test needs of the operating system: memory that can be
//! written and executed, a way to make the CPU see new code, and a way to
//! go on after a word that this CPU refuses. One piece for macOS, one for
//! Linux, one for Windows; nothing else in this crate knows the system.

use core::sync::atomic::{AtomicBool, Ordering};

/// The CPU refused the word that was run last.
static REFUSED: AtomicBool = AtomicBool::new(false);

/// Did the CPU refuse a word since this was last asked?
pub fn refused() -> bool {
    REFUSED.swap(false, Ordering::SeqCst)
}

/// A piece of memory for machine code.
pub struct Code {
    at: *mut u32,
    words: usize,
}

impl Code {
    /// Where the code is.
    pub fn addr(&self) -> u64 {
        self.at as u64
    }

    /// How many words there is room for.
    pub fn words(&self) -> usize {
        self.words
    }
}

#[cfg(unix)]
mod unix {
    use super::{Code, REFUSED};
    use core::sync::atomic::Ordering;

    #[cfg(target_os = "macos")]
    const JIT: i32 = libc::MAP_JIT;
    #[cfg(not(target_os = "macos"))]
    const JIT: i32 = 0;

    #[cfg(target_os = "macos")]
    unsafe extern "C" {
        fn sys_icache_invalidate(start: *mut libc::c_void, len: usize);
    }

    impl Code {
        /// Memory for `words` instruction words.
        pub fn new(words: usize) -> Code {
            let at = unsafe {
                libc::mmap(
                    core::ptr::null_mut(),
                    words * 4,
                    libc::PROT_READ | libc::PROT_WRITE | libc::PROT_EXEC,
                    libc::MAP_PRIVATE | libc::MAP_ANON | JIT,
                    -1,
                    0,
                )
            };
            assert!(at != libc::MAP_FAILED, "no memory that can be written and executed");
            Code {
                at: at.cast(),
                words,
            }
        }

        /// Put `code` at word `index`, and make the CPU see it.
        pub fn write(&mut self, index: usize, code: &[u32]) {
            assert!(index + code.len() <= self.words);
            let to = unsafe { self.at.add(index) };
            // On macOS a thread writes such memory or executes it.
            #[cfg(target_os = "macos")]
            unsafe {
                libc::pthread_jit_write_protect_np(0)
            };
            unsafe { core::ptr::copy_nonoverlapping(code.as_ptr(), to, code.len()) };
            #[cfg(target_os = "macos")]
            unsafe {
                libc::pthread_jit_write_protect_np(1);
                sys_icache_invalidate(to.cast(), code.len() * 4);
            }
            #[cfg(not(target_os = "macos"))]
            unsafe {
                flush(to as usize, code.len() * 4)
            };
        }
    }

    /// Make the CPU see what was written to the `len` bytes at `start`:
    /// the cache maintenance that Linux lets a program do itself.
    #[cfg(not(target_os = "macos"))]
    unsafe fn flush(start: usize, len: usize) {
        use core::arch::asm;
        let ctr: u64;
        unsafe { asm!("mrs {}, ctr_el0", out(reg) ctr) };
        let dline = 4usize << ((ctr >> 16) & 0xF);
        let iline = 4usize << (ctr & 0xF);
        let end = start + len;
        let mut a = start & !(dline - 1);
        while a < end {
            unsafe { asm!("dc cvau, {}", in(reg) a) };
            a += dline;
        }
        unsafe { asm!("dsb ish") };
        let mut a = start & !(iline - 1);
        while a < end {
            unsafe { asm!("ic ivau, {}", in(reg) a) };
            a += iline;
        }
        unsafe { asm!("dsb ish", "isb") };
    }

    /// A word the CPU refuses: note it, and go on behind the word.
    extern "C" fn illegal(_: i32, _: *mut libc::siginfo_t, context: *mut libc::c_void) {
        REFUSED.store(true, Ordering::SeqCst);
        let context = context as *mut libc::ucontext_t;
        #[cfg(target_os = "macos")]
        unsafe {
            (*(*context).uc_mcontext).__ss.__pc += 4
        };
        #[cfg(not(target_os = "macos"))]
        unsafe {
            (*context).uc_mcontext.pc += 4
        };
    }

    /// From now on a word that the CPU refuses is noted and passed over.
    pub fn pass_over_refused_words() {
        let mut action: libc::sigaction = unsafe { core::mem::zeroed() };
        action.sa_sigaction = illegal as *const () as usize;
        action.sa_flags = libc::SA_SIGINFO;
        let done = unsafe { libc::sigaction(libc::SIGILL, &action, core::ptr::null_mut()) };
        assert!(done == 0, "no handler for words the CPU refuses");
    }
}

#[cfg(unix)]
pub use unix::pass_over_refused_words;

#[cfg(windows)]
mod windows {
    use super::{Code, REFUSED};
    use core::ffi::c_void;
    use core::sync::atomic::Ordering;

    const MEM_COMMIT_RESERVE: u32 = 0x3000;
    const PAGE_EXECUTE_READWRITE: u32 = 0x40;
    const ILLEGAL_INSTRUCTION: u32 = 0xC000_001D;
    /// Where the pc is in Windows's record of an arm64 thread (`CONTEXT`):
    /// behind two words of flags, x0 to x30, and the stack pointer.
    const CONTEXT_PC: usize = 8 + 31 * 8 + 8;

    #[repr(C)]
    struct Pointers {
        record: *mut u32,
        context: *mut u8,
    }

    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn VirtualAlloc(at: *mut c_void, len: usize, kind: u32, protect: u32) -> *mut c_void;
        fn GetCurrentProcess() -> *mut c_void;
        fn FlushInstructionCache(process: *mut c_void, at: *const c_void, len: usize) -> i32;
        fn AddVectoredExceptionHandler(
            first: u32,
            handler: unsafe extern "system" fn(*mut Pointers) -> i32,
        ) -> *mut c_void;
    }

    impl Code {
        /// Memory for `words` instruction words.
        pub fn new(words: usize) -> Code {
            let at = unsafe {
                VirtualAlloc(
                    core::ptr::null_mut(),
                    words * 4,
                    MEM_COMMIT_RESERVE,
                    PAGE_EXECUTE_READWRITE,
                )
            };
            assert!(!at.is_null(), "no memory that can be written and executed");
            Code {
                at: at.cast(),
                words,
            }
        }

        /// Put `code` at word `index`, and make the CPU see it.
        pub fn write(&mut self, index: usize, code: &[u32]) {
            assert!(index + code.len() <= self.words);
            let to = unsafe { self.at.add(index) };
            unsafe {
                core::ptr::copy_nonoverlapping(code.as_ptr(), to, code.len());
                FlushInstructionCache(GetCurrentProcess(), to.cast(), code.len() * 4);
            }
        }
    }

    /// A word the CPU refuses: note it, and go on behind the word.
    unsafe extern "system" fn illegal(info: *mut Pointers) -> i32 {
        unsafe {
            if *(*info).record != ILLEGAL_INSTRUCTION {
                // Not ours: let Windows look further.
                return 0;
            }
            REFUSED.store(true, Ordering::SeqCst);
            let pc = (*info).context.add(CONTEXT_PC) as *mut u64;
            *pc += 4;
        }
        // Go on with the record as it is now.
        -1
    }

    /// From now on a word that the CPU refuses is noted and passed over.
    pub fn pass_over_refused_words() {
        let handler = unsafe { AddVectoredExceptionHandler(1, illegal) };
        assert!(!handler.is_null(), "no handler for words the CPU refuses");
    }
}

#[cfg(windows)]
pub use windows::pass_over_refused_words;
