//! Linux on arm64: what it does in its own way. The rest is in `unix.rs`.

use super::unix::{clock, end, last_error};
use super::{Raw, Written};
use std::sync::Mutex;

/* Memory without a name */

/// A memory file is never run as a program: asked for since Linux 6.3,
/// which says so in its log if it is not.
const MFD_NOEXEC_SEAL: libc::c_uint = 8;

/// The descriptor of new shared memory of no size, which nothing else
/// leads to: a memory file, which has no name in any directory.
pub(super) fn nameless_memory() -> Option<Raw> {
    // A kernel that does not know the flag refuses it: then without.
    for flags in [libc::MFD_CLOEXEC | MFD_NOEXEC_SEAL, libc::MFD_CLOEXEC] {
        let fd = unsafe { libc::memfd_create(c"keep".as_ptr(), flags) };
        if fd >= 0 {
            return Some(fd);
        }
    }
    None
}

/* Address space */

/// Below this address Linux puts nothing by itself where its address
/// space has 48 bits: programs, their heaps, their stacks and what they
/// map are far above it.
const LOWEST: u64 = 1 << 40;

/// Sandboxes are put at multiples of this: a multiple of every page size
/// that Linux on arm64 has.
const STEP: u64 = 65536;

/// Where the next address space is asked for; 0 before the first.
static NEXT: Mutex<u64> = Mutex::new(0);

/// Address space for `len` bytes that ends below the address under which
/// the gate takes a layout (`checker::ADDR_LIMIT`): `map` is called with
/// addresses that are multiples of [`STEP`], one after the other, until
/// it gets what it asks for. It asks so that the system gives the address
/// or nothing (`MAP_FIXED_NOREPLACE`), and never takes away what is
/// there. Left alone, Linux gives addresses above that limit.
///
/// The first address is a random one in the lower half of what there is,
/// and each one after it lies behind the one before.
fn low(len: u64, map: impl Fn(u64) -> *mut libc::c_void) -> Option<u64> {
    let limit = checker::ADDR_LIMIT;
    let len = len.checked_next_multiple_of(STEP)?;
    if len > limit - LOWEST {
        return None;
    }
    let mut next = NEXT.lock().unwrap_or_else(|e| e.into_inner());
    if *next == 0 {
        let mut random = [0u8; 8];
        unsafe { self::random(random.as_mut_ptr() as u64, 8) };
        let steps = (limit / 2 - LOWEST) / STEP;
        *next = LOWEST + u64::from_le_bytes(random) % steps * STEP;
    }
    // Something may lie where the next one is asked for, but not often.
    for _ in 0..4096 {
        let at = if *next > limit - len { LOWEST } else { *next };
        *next = at + len;
        let got = map(at);
        if got as u64 == at {
            return Some(at);
        }
        if got != libc::MAP_FAILED {
            // A kernel that does not know the flag (before Linux 4.17)
            // gives another address. It is not wanted.
            unsafe { libc::munmap(got, len as usize) };
        } else if last_error() != libc::EEXIST {
            return None;
        }
    }
    None
}

/// Reserve `len` bytes of address space that nothing can read, write or
/// execute, below the address under which the gate takes a layout.
pub fn reserve(len: u64) -> Option<u64> {
    low(len, |at| unsafe {
        libc::mmap(
            at as *mut libc::c_void,
            len as usize,
            libc::PROT_NONE,
            libc::MAP_PRIVATE | libc::MAP_ANON | libc::MAP_NORESERVE | libc::MAP_FIXED_NOREPLACE,
            -1,
            0,
        )
    })
}

/* Code memory */

/// Code memory is at two ranges of addresses, which show the same bytes:
/// at one it runs and cannot be written, at the other it is written and
/// cannot run. Linux has no memory that a thread switches between the
/// two for itself alone, as macOS has.
#[derive(Clone, Copy)]
struct Views {
    /// Where the code runs: the address the rest of `keep` knows.
    run: u64,
    len: u64,
    /// Where the same bytes are written. Only this file knows it.
    write: u64,
}

impl Views {
    fn hold(&self, addr: u64, up_to: u64) -> bool {
        self.run <= addr && addr <= up_to && up_to <= self.run + self.len
    }
}

/// All code memory of this process.
static VIEWS: Mutex<Vec<Views>> = Mutex::new(Vec::new());

/// Reserve `len` bytes of memory for code: filled with zeros, executable,
/// and written only by [`write_code`]. Where it runs lies below the
/// address under which the gate takes a layout; where it is written lies
/// wherever the system puts it.
pub fn reserve_code(len: u64) -> Option<u64> {
    let fd = nameless_memory()?;
    let view = |at: u64, prot: i32, flags: i32| unsafe {
        libc::mmap(
            at as *mut libc::c_void,
            len as usize,
            prot,
            libc::MAP_SHARED | flags,
            fd,
            0,
        )
    };
    let views = (|| {
        if unsafe { libc::ftruncate(fd, len as i64) } != 0 {
            return None;
        }
        let run = low(len, |at| {
            view(
                at,
                libc::PROT_READ | libc::PROT_EXEC,
                libc::MAP_FIXED_NOREPLACE,
            )
        })?;
        let write = view(0, libc::PROT_READ | libc::PROT_WRITE, 0);
        if write == libc::MAP_FAILED {
            unsafe { libc::munmap(run as *mut libc::c_void, len as usize) };
            return None;
        }
        Some(Views {
            run,
            len,
            write: write as u64,
        })
    })();
    // The two ranges keep the memory. Nothing else leads to it from now
    // on.
    unsafe { libc::close(fd) };
    let views = views?;
    VIEWS.lock().unwrap_or_else(|e| e.into_inner()).push(views);
    Some(views.run)
}

/// Code that this thread wrote and that the CPU is not made to see yet,
/// and the code memory it wrote last.
struct Pending {
    written: Written,
    views: Views,
}

thread_local! {
    static PENDING: core::cell::RefCell<Pending> = const {
        core::cell::RefCell::new(Pending {
            written: Written::new(),
            views: Views { run: 0, len: 0, write: 0 },
        })
    };
}

/// Write bytes at `addr`, which the caller knows to be code memory of
/// this process: an address of a range that [`reserve_code`] gave. The
/// bytes are written where that memory can be written. The CPU does not
/// see them until [`code_written`], which has to come before code memory
/// runs again. Bytes that are not all in one such range are not written:
/// `keep` ends.
pub unsafe fn write_code(addr: u64, bytes: &[u8]) {
    let up_to = addr.wrapping_add(bytes.len() as u64);
    let full = PENDING.with_borrow_mut(|p| {
        if p.views.len == 0 || !p.views.hold(addr, up_to) {
            let all = VIEWS.lock().unwrap_or_else(|e| e.into_inner());
            match all.iter().find(|v| v.hold(addr, up_to)) {
                Some(views) => p.views = *views,
                None => end(1, b"keep: a write to memory that is not code memory\n"),
            }
        }
        let to = p.views.write + (addr - p.views.run);
        unsafe { core::ptr::copy_nonoverlapping(bytes.as_ptr(), to as *mut u8, bytes.len()) };
        p.written.note(addr, up_to)
    });
    if full {
        code_written();
    }
}

/// Make the CPU see the code that this thread wrote. Called before
/// sandboxed code runs again.
pub fn code_written() {
    PENDING.with_borrow_mut(|p| p.written.take(|lo, hi| unsafe { show(lo, hi) }));
}

/// Make the CPU see what was written to the bytes from `lo` up to `hi`,
/// addresses at which code runs: the cache maintenance that Linux lets a
/// program do itself. The data cache knows memory by where it is and not
/// by its address, so the bytes written through the other range are the
/// ones it writes back; the instruction cache forgets what it holds for
/// the addresses that run.
unsafe fn show(lo: u64, hi: u64) {
    use core::arch::asm;
    let ctr: u64;
    unsafe { asm!("mrs {}, ctr_el0", out(reg) ctr) };
    let data_line = 4u64 << ((ctr >> 16) & 0xF);
    let code_line = 4u64 << (ctr & 0xF);
    let mut a = lo & !(data_line - 1);
    while a < hi {
        unsafe { asm!("dc cvau, {}", in(reg) a) };
        a += data_line;
    }
    unsafe { asm!("dsb ish") };
    let mut a = lo & !(code_line - 1);
    while a < hi {
        unsafe { asm!("ic ivau, {}", in(reg) a) };
        a += code_line;
    }
    unsafe { asm!("dsb ish", "isb") };
}

/// The assembler's words for loading the 8 bytes of the static `$place`
/// into `x16`, in the object files of this system.
macro_rules! load_x16 {
    ($place:literal) => {
        concat!(
            "adrp x16, ",
            $place,
            "\n",
            "ldr x16, [x16, :lo12:",
            $place,
            "]"
        )
    };
}
pub(crate) use load_x16;

/* Time, random bytes */

/// The time this machine has been up and awake, in nanoseconds: a clock
/// that never goes back, and one that Linux reads without a call into the
/// kernel.
pub fn uptime() -> u64 {
    clock(libc::CLOCK_MONOTONIC)
}

/// Fill the `len` bytes at `addr` with random bytes of the system. If the
/// system gives none, `keep` ends.
pub unsafe fn random(addr: u64, len: u64) {
    let mut done = 0;
    while done < len {
        let at = (addr + done) as *mut libc::c_void;
        let n = unsafe { libc::getrandom(at, (len - done) as usize, 0) };
        if n > 0 {
            done += n as u64;
        } else if n == 0 || last_error() != libc::EINTR {
            end(1, b"keep: the system gives no random bytes\n");
        }
    }
}

/* Signals and faults */

/// Where this thread's error number is kept.
pub(super) fn error_place() -> *mut i32 {
    unsafe { libc::__errno_location() }
}

/// The address of the instruction at which the thread of `context` goes
/// on.
pub(super) unsafe fn pc(context: *mut libc::ucontext_t) -> u64 {
    unsafe { (*context).uc_mcontext.pc }
}

pub(super) unsafe fn set_pc(context: *mut libc::ucontext_t, pc: u64) {
    unsafe { (*context).uc_mcontext.pc = pc };
}

/// The address that the fault `info` is about.
pub(super) unsafe fn fault_address(info: *mut libc::siginfo_t) -> u64 {
    unsafe { (*info).si_addr() as u64 }
}

/* Descriptors and sockets */

/// A tenant's open files and sockets are open files of `keep`, and Linux
/// lets a program have few of them (1024, mostly) unless it asks: ask for
/// what it gives, up to about a million.
pub fn more_descriptors() {
    unsafe {
        let mut limit: libc::rlimit = core::mem::zeroed();
        if libc::getrlimit(libc::RLIMIT_NOFILE, &mut limit) == 0 {
            let most = limit.rlim_max.min(1 << 20);
            if limit.rlim_cur < most {
                limit.rlim_cur = most;
                libc::setrlimit(libc::RLIMIT_NOFILE, &limit);
            }
        }
    }
}

/// From now on the socket `raw` gives an error where the system would
/// send a signal for a connection that is gone. Linux has no such setting
/// for a socket: it is said with each [`SEND`].
pub(super) unsafe fn no_signal(_raw: Raw) -> bool {
    true
}

/// The flags for sending on a socket: an error, not a signal, for a
/// connection that is gone.
pub(super) const SEND: i32 = libc::MSG_NOSIGNAL;

/// An address of the Internet protocol, version 4, with nothing in it but
/// what the system wants in every one: nothing, on Linux.
pub(super) fn socket_name() -> libc::sockaddr_in {
    unsafe { core::mem::zeroed() }
}

/* Errors */

/// The system's error number `host` as Linux's number for it, which a
/// tenant knows: the number itself, here. What is no error number of
/// Linux is an error of input and output.
pub fn linux_error(host: i32) -> u64 {
    match host {
        1..=133 => host as u64,
        _ => 5,
    }
}

/// What the system says of a directory that is to be removed as a file
/// is: that it is a directory.
pub const REMOVING_A_DIRECTORY: i32 = libc::EISDIR;

/* Files */

/// Linux has no mark for what came from elsewhere, as macOS has
/// (`com.apple.quarantine`), and nothing that asks before such a file is
/// opened as a program: nothing is done. What a tenant puts into its
/// directory is to be handled as what it is, a file from elsewhere.
pub fn mark(_raw: Raw) {}

/// The process at the other end of the connected socket of this machine
/// alone `raw`.
pub fn peer_process(raw: i32) -> Option<i32> {
    let mut peer: libc::ucred = unsafe { core::mem::zeroed() };
    let mut size = core::mem::size_of::<libc::ucred>() as libc::socklen_t;
    let asked = unsafe {
        libc::getsockopt(
            raw,
            libc::SOL_SOCKET,
            libc::SO_PEERCRED,
            (&raw mut peer).cast(),
            &mut size,
        )
    };
    (asked == 0).then_some(peer.pid)
}
