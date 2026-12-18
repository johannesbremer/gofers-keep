//! macOS on Apple Silicon: what it does in its own way. The rest is in
//! `unix.rs`.

use super::unix::mmap;
use super::{Raw, Written};
use std::ffi::CString;

/* Address space, and code memory */

/// Reserve `len` bytes of address space that nothing can read, write or
/// execute, wherever the system puts them. macOS puts them below the
/// address under which the gate takes a layout (`checker::ADDR_LIMIT`).
pub fn reserve(len: u64) -> Option<u64> {
    mmap(0, len, libc::PROT_NONE, 0)
}

/// Reserve `len` bytes of memory for code: filled with zeros, executable,
/// and written only by [`write_code`].
pub fn reserve_code(len: u64) -> Option<u64> {
    mmap(
        0,
        len,
        libc::PROT_READ | libc::PROT_WRITE | libc::PROT_EXEC,
        libc::MAP_JIT,
    )
}

/// Code that this thread wrote and that the CPU is not made to see yet,
/// and whether the thread is switched to writing code memory (the switch
/// is the thread's own).
struct Pending {
    written: Written,
    writing: bool,
}

thread_local! {
    static PENDING: core::cell::RefCell<Pending> = const {
        core::cell::RefCell::new(Pending {
            written: Written::new(),
            writing: false,
        })
    };
}

/// Write bytes at `addr`, which the caller knows to be code memory of
/// this process. The memory is `MAP_JIT`: a thread can write it only
/// after switching itself to writing, and no accepted instruction does
/// that; while switched to writing it cannot run code there. The thread
/// stays switched, and the CPU does not see the bytes, until
/// [`code_written`], which has to come before code memory runs again.
pub unsafe fn write_code(addr: u64, bytes: &[u8]) {
    let full = PENDING.with_borrow_mut(|p| {
        if !p.writing {
            unsafe { libc::pthread_jit_write_protect_np(0) };
            p.writing = true;
        }
        unsafe { core::ptr::copy_nonoverlapping(bytes.as_ptr(), addr as *mut u8, bytes.len()) };
        p.written.note(addr, addr + bytes.len() as u64)
    });
    if full {
        code_written();
    }
}

/// Make the CPU see the code that this thread wrote, and switch the thread
/// back to running code. Called before sandboxed code runs again.
pub fn code_written() {
    PENDING.with_borrow_mut(|p| {
        if p.writing {
            unsafe { libc::pthread_jit_write_protect_np(1) };
            p.writing = false;
        }
        p.written.take(|lo, hi| unsafe {
            sys_icache_invalidate(lo as *mut libc::c_void, (hi - lo) as usize)
        });
    });
}

unsafe extern "C" {
    fn sys_icache_invalidate(start: *mut libc::c_void, len: usize);
    /// What the clock `clock` says, in nanoseconds. macOS's own.
    fn clock_gettime_nsec_np(clock: libc::clockid_t) -> u64;
}

/// The assembler's words for loading the 8 bytes of the static `$place`
/// into `x16`, in the object files of this system.
macro_rules! load_x16 {
    ($place:literal) => {
        concat!(
            "adrp x16, ",
            $place,
            "@PAGE\n",
            "ldr x16, [x16, ",
            $place,
            "@PAGEOFF]"
        )
    };
}
pub(crate) use load_x16;

/* Memory without a name */

/// The descriptor of new shared memory of no size, which nothing else
/// leads to: POSIX shared memory that has no name any more.
pub(super) fn nameless_memory() -> Option<Raw> {
    // Shared memory under a name nobody can guess, which is taken away
    // at once: nothing else can open it. A name that is taken (left
    // behind, or put in the way) is not used: another one is tried.
    for _ in 0..8 {
        let name = format!(
            "/keep-{:x}-{:08x}{:08x}",
            unsafe { libc::getpid() },
            unsafe { libc::arc4random() },
            unsafe { libc::arc4random() }
        );
        let name = CString::new(name).ok()?;
        let flags = libc::O_RDWR | libc::O_CREAT | libc::O_EXCL;
        let fd = unsafe { libc::shm_open(name.as_ptr(), flags, 0o600) };
        if fd >= 0 {
            unsafe { libc::shm_unlink(name.as_ptr()) };
            return Some(fd);
        }
    }
    None
}

/* Time, random bytes */

/// The time this machine has been up and awake, in nanoseconds: the
/// system's quickest clock, and one that never goes back.
pub fn uptime() -> u64 {
    unsafe { clock_gettime_nsec_np(libc::CLOCK_UPTIME_RAW) }
}

/// Fill the `len` bytes at `addr` with random bytes of the system.
pub unsafe fn random(addr: u64, len: u64) {
    unsafe { libc::arc4random_buf(addr as *mut libc::c_void, len as usize) };
}

/* Signals and faults */

/// Where this thread's error number is kept.
pub(super) fn error_place() -> *mut i32 {
    unsafe { libc::__error() }
}

/// The address of the instruction at which the thread of `context` goes
/// on.
pub(super) unsafe fn pc(context: *mut libc::ucontext_t) -> u64 {
    unsafe { (*(*context).uc_mcontext).__ss.__pc }
}

pub(super) unsafe fn set_pc(context: *mut libc::ucontext_t, pc: u64) {
    unsafe { (*(*context).uc_mcontext).__ss.__pc = pc };
}

/// The address that the fault `info` is about.
pub(super) unsafe fn fault_address(info: *mut libc::siginfo_t) -> u64 {
    unsafe { (*info).si_addr as u64 }
}

/* Descriptors and sockets */

/// A tenant's open files and sockets are open files of `keep`, and macOS
/// lets a program have few of them unless it asks: ask for what it gives.
pub fn more_descriptors() {
    unsafe {
        let mut limit: libc::rlimit = core::mem::zeroed();
        if libc::getrlimit(libc::RLIMIT_NOFILE, &mut limit) == 0 {
            // More than this macOS gives no program (`OPEN_MAX`).
            let most = limit.rlim_max.min(10240);
            if limit.rlim_cur < most {
                limit.rlim_cur = most;
                libc::setrlimit(libc::RLIMIT_NOFILE, &limit);
            }
        }
    }
}

/// From now on the socket `raw` gives an error where the system would
/// send a signal for a connection that is gone. Returns whether it did.
pub(super) unsafe fn no_signal(raw: Raw) -> bool {
    let one: libc::c_int = 1;
    unsafe {
        libc::setsockopt(
            raw,
            libc::SOL_SOCKET,
            libc::SO_NOSIGPIPE,
            (&one as *const libc::c_int).cast(),
            core::mem::size_of::<libc::c_int>() as libc::socklen_t,
        ) == 0
    }
}

/// The flags for sending on a socket that [`no_signal`] prepared.
pub(super) const SEND: i32 = 0;

/// An address of the Internet protocol, version 4, with nothing in it but
/// what the system wants in every one.
pub(super) fn socket_name() -> libc::sockaddr_in {
    let mut name: libc::sockaddr_in = unsafe { core::mem::zeroed() };
    name.sin_len = core::mem::size_of::<libc::sockaddr_in>() as u8;
    name
}

/* Errors */

/// The system's error number `host` as Linux's number for it, which a
/// tenant knows. The small numbers are the same on both; of the others,
/// those a file call or a socket call can give are named here, and the
/// rest are an error of input and output.
pub fn linux_error(host: i32) -> u64 {
    match host {
        libc::EAGAIN => 11,
        1..=34 => host as u64,
        libc::ENAMETOOLONG => 36,
        libc::ENOTEMPTY => 39,
        libc::ELOOP => 40,
        libc::EILSEQ => 84,
        libc::EMSGSIZE => 90,
        libc::ENOTSUP => 95,
        libc::EADDRNOTAVAIL => 99,
        libc::ENETDOWN => 100,
        libc::ENETUNREACH => 101,
        libc::ECONNABORTED => 103,
        libc::ECONNRESET => 104,
        libc::ENOBUFS => 105,
        libc::EISCONN => 106,
        libc::ENOTCONN => 107,
        libc::ETIMEDOUT => 110,
        libc::ECONNREFUSED => 111,
        libc::EHOSTUNREACH => 113,
        libc::EINPROGRESS => 115,
        libc::EDQUOT => 122,
        _ => 5,
    }
}

/// What the system says of a directory that is to be removed as a file
/// is: that it is not permitted.
pub const REMOVING_A_DIRECTORY: i32 = libc::EPERM;

/* Files */

/// Give the open file or directory `raw` macOS's mark for what came from
/// elsewhere (`com.apple.quarantine`), as a browser gives it to what it
/// downloads: macOS then asks before it opens such a file as a program.
/// What a tenant makes or writes in its directory gets it, since a tenant
/// puts there what it likes and the user may open it. Where the file
/// system keeps no such marks, there is none.
pub fn mark(raw: Raw) {
    // Flags, the time in seconds since 1970 in hexadecimal, and who.
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |t| t.as_secs());
    let says = format!("0081;{now:08x};keep;");
    unsafe {
        libc::fsetxattr(
            raw,
            c"com.apple.quarantine".as_ptr(),
            says.as_ptr().cast(),
            says.len(),
            0,
            0,
        )
    };
}

/// The process at the other end of the connected socket of this machine
/// alone `raw`.
pub fn peer_process(raw: i32) -> Option<i32> {
    let mut process: libc::pid_t = 0;
    let mut size = core::mem::size_of::<libc::pid_t>() as libc::socklen_t;
    let asked = unsafe {
        libc::getsockopt(
            raw,
            libc::SOL_LOCAL,
            libc::LOCAL_PEERPID,
            (&raw mut process).cast(),
            &mut size,
        )
    };
    (asked == 0).then_some(process)
}
