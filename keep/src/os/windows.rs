//! Windows on arm64.
//!
//! So far this is what a program by itself needs (`keep PROGRAM`): memory,
//! code memory, faults, the standard streams, the clocks and random bytes.
//! Of what a container needs beyond that, sockets and a share of a
//! processor are here too. What is at the end of the file refuses: files,
//! the terminal, signals.
//!
//! Memory. Windows gives memory in a way of its own. Address space is
//! reserved as a placeholder, which can be split into smaller ones, and a
//! placeholder can be replaced, as a whole only, by private memory or by a
//! view of a memory object; either can be given back, as a whole only,
//! and is a placeholder again. So every piece of 16 KiB of a region is by
//! itself one of the three, and a call that is about a range goes through
//! its pieces. Memory has to be committed before it is touched, and what is
//! committed is counted by the system whether it is touched or not: private
//! memory is committed when it is given, and the bytes of a memory object
//! when they are first given an address.

use super::{Access, How, Raw, Waited, Written};
use core::ffi::c_void;
use core::ptr::{null, null_mut};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use windows_sys::Win32::Foundation::{
    DUPLICATE_SAME_ACCESS, DuplicateHandle, HANDLE_FLAG_INHERIT, SetHandleInformation,
};
use windows_sys::Win32::Foundation::{
    ERROR_ACCESS_DENIED, ERROR_ALREADY_EXISTS, ERROR_BROKEN_PIPE, ERROR_CALL_NOT_IMPLEMENTED,
    ERROR_DIRECTORY, ERROR_FILE_NOT_FOUND, ERROR_INVALID_HANDLE, ERROR_NO_DATA,
    ERROR_NOT_ENOUGH_MEMORY, ERROR_OUTOFMEMORY, ERROR_PATH_NOT_FOUND, EXCEPTION_ACCESS_VIOLATION,
    EXCEPTION_ILLEGAL_INSTRUCTION, EXCEPTION_IN_PAGE_ERROR, FILETIME, GetLastError, HANDLE,
    INVALID_HANDLE_VALUE, SetLastError, WAIT_OBJECT_0,
};
use windows_sys::Win32::Networking::WinSock::{
    AF_INET, FIONBIO, INVALID_SOCKET, POLLERR, POLLHUP, POLLNVAL, POLLRDNORM, POLLWRNORM, SD_SEND,
    SO_ERROR, SOCK_DGRAM, SOCK_STREAM, SOCKADDR_IN, SOCKET, SOL_SOCKET, WSA_FLAG_NO_HANDLE_INHERIT,
    WSA_FLAG_OVERLAPPED, WSADATA, WSAEACCES, WSAEADDRINUSE, WSAEADDRNOTAVAIL, WSAEALREADY,
    WSAEBADF, WSAECONNABORTED, WSAECONNREFUSED, WSAECONNRESET, WSAEFAULT, WSAEHOSTUNREACH,
    WSAEINPROGRESS, WSAEINTR, WSAEINVAL, WSAEISCONN, WSAEMFILE, WSAEMSGSIZE, WSAENETDOWN,
    WSAENETUNREACH, WSAENOBUFS, WSAENOTCONN, WSAENOTSOCK, WSAESHUTDOWN, WSAETIMEDOUT,
    WSAEWOULDBLOCK, WSAGetLastError, WSAPOLLFD, WSAPoll, WSASocketW, WSAStartup,
    accept as winsock_accept, closesocket, connect as winsock_connect, getsockopt, ioctlsocket,
    recv, send as winsock_send, shutdown,
};
use windows_sys::Win32::Security::Cryptography::{
    BCRYPT_USE_SYSTEM_PREFERRED_RNG, BCryptGenRandom,
};
use windows_sys::Win32::Storage::FileSystem::{
    FILE_TYPE_CHAR, FILE_TYPE_PIPE, GetFileType, ReadFile, WriteFile,
};
use windows_sys::Win32::System::Console::{
    GetStdHandle, STD_ERROR_HANDLE, STD_INPUT_HANDLE, STD_OUTPUT_HANDLE,
};
use windows_sys::Win32::System::Diagnostics::Debug::{
    AddVectoredExceptionHandler, CONTEXT, EXCEPTION_POINTERS, FlushInstructionCache,
};
use windows_sys::Win32::System::Memory::{
    CreateFileMappingW, MEM_COMMIT, MEM_MAPPED, MEM_PRESERVE_PLACEHOLDER, MEM_RELEASE,
    MEM_REPLACE_PLACEHOLDER, MEM_RESERVE, MEM_RESERVE_PLACEHOLDER, MEMORY_BASIC_INFORMATION,
    MEMORY_MAPPED_VIEW_ADDRESS, MapViewOfFile3, PAGE_EXECUTE_READ, PAGE_NOACCESS, PAGE_READONLY,
    PAGE_READWRITE, SEC_RESERVE, UnmapViewOfFile2, VirtualAlloc, VirtualAlloc2, VirtualFree,
    VirtualProtect, VirtualQuery,
};
use windows_sys::Win32::System::Performance::{QueryPerformanceCounter, QueryPerformanceFrequency};
use windows_sys::Win32::System::Pipes::PeekNamedPipe;
use windows_sys::Win32::System::SystemInformation::GetSystemTimePreciseAsFileTime;
use windows_sys::Win32::System::Threading::{
    GetCurrentProcess, GetCurrentThread, GetProcessTimes, ResumeThread, SuspendThread,
    TerminateProcess, WaitForSingleObject,
};

/* Memory */

/// A region is made of pieces of this size, each of them by itself a
/// placeholder, private memory or a view of a memory object. It is the
/// size in which `keep` maps memory (`host::PAGE`), and a multiple of the
/// system's pages.
const PIECE: u64 = 16384;

/// The size of the system's pages.
const SYSTEM_PAGE: u64 = 4096;

fn process() -> HANDLE {
    unsafe { GetCurrentProcess() }
}

/// Reserve `len` bytes of address space that nothing can read, write or
/// execute, wherever the system puts them: a placeholder. Windows puts it
/// below the address under which the gate takes a layout
/// (`checker::ADDR_LIMIT`): it has no user-space addresses above.
pub fn reserve(len: u64) -> Option<u64> {
    if len % PIECE != 0 {
        return None;
    }
    let at = unsafe {
        VirtualAlloc2(
            process(),
            null(),
            len as usize,
            MEM_RESERVE | MEM_RESERVE_PLACEHOLDER,
            PAGE_NOACCESS,
            null_mut(),
            0,
        )
    };
    (!at.is_null()).then_some(at as u64)
}

/// The system refused a call for memory at `at`, where it sees `is`: say
/// so on standard error, with its error. What follows is that a sandbox
/// is refused or ended, and why should not be left to guess.
fn refused(what: &str, at: u64, is: &MEMORY_BASIC_INFORMATION) -> bool {
    let error = last_error();
    eprintln!(
        "keep: the system refused to {what} at {at:#x} (error {error}): there is state {:#x} \
         of type {:#x}, {:#x} bytes from {:#x} of what starts at {:#x}",
        is.State, is.Type, is.RegionSize, is.BaseAddress as u64, is.AllocationBase as u64
    );
    false
}

/// What the system sees at `at`.
fn seen(at: u64) -> MEMORY_BASIC_INFORMATION {
    let mut is: MEMORY_BASIC_INFORMATION = unsafe { core::mem::zeroed() };
    let size = core::mem::size_of::<MEMORY_BASIC_INFORMATION>();
    unsafe { VirtualQuery(at as *const c_void, &mut is, size) };
    is
}

/// Make the `len` bytes at `addr` placeholders again, whatever they are:
/// a range of whole pieces of address space that [`reserve`] gave. Every
/// piece that is private memory or a view is given back by itself. Returns
/// whether it did.
fn clear(addr: u64, len: u64) -> bool {
    let end = addr + len;
    let mut at = addr;
    while at < end {
        let is = seen(at);
        let whole = is.AllocationBase as u64 == at;
        if is.Type == MEM_MAPPED {
            // A view of a memory object: this piece and no more.
            let view = MEMORY_MAPPED_VIEW_ADDRESS {
                Value: at as *mut c_void,
            };
            if !whole || unsafe { UnmapViewOfFile2(process(), view, MEM_PRESERVE_PLACEHOLDER) } == 0
            {
                return refused("take a view away", at, &is);
            }
            at += PIECE;
        } else if is.State == MEM_COMMIT {
            // Private memory: this piece and no more. The system wants
            // to be told its size, where it otherwise wants 0.
            let back = MEM_RELEASE | MEM_PRESERVE_PLACEHOLDER;
            if !whole || unsafe { VirtualFree(at as *mut c_void, PIECE as usize, back) } == 0 {
                return refused("take private memory away", at, &is);
            }
            at += PIECE;
        } else if is.State == MEM_RESERVE {
            // A placeholder, of whatever size: on behind it.
            at = is.BaseAddress as u64 + is.RegionSize as u64;
        } else {
            // Not address space that was reserved.
            return refused("find reserved address space", at, &is);
        }
    }
    true
}

/// Make the piece at `at` a placeholder of its own, if it is part of a
/// larger one. Of a placeholder that is the piece already the system
/// says that it cannot be split, which is fine.
fn split(at: u64) {
    let split = MEM_RELEASE | MEM_PRESERVE_PLACEHOLDER;
    unsafe { VirtualFree(at as *mut c_void, PIECE as usize, split) };
}

/// Put fresh memory, filled with zeros and never executable, over the
/// `len` bytes at `addr`, which the caller knows to be whole pieces of
/// address space that [`reserve`] gave; with [`Access::None`], take what
/// is there away and leave the address space reserved. Returns whether it
/// did. If not, what is at the range is not known.
pub fn map_fresh(addr: u64, len: u64, access: Access) -> bool {
    if addr % PIECE != 0 || len % PIECE != 0 || !clear(addr, len) {
        return false;
    }
    let protection = match access {
        Access::None => return true,
        Access::Read => PAGE_READONLY,
        Access::ReadWrite => PAGE_READWRITE,
    };
    for at in (addr..addr + len).step_by(PIECE as usize) {
        split(at);
        let got = unsafe {
            VirtualAlloc2(
                process(),
                at as *const c_void,
                PIECE as usize,
                MEM_RESERVE | MEM_COMMIT | MEM_REPLACE_PLACEHOLDER,
                protection,
                null_mut(),
                0,
            )
        };
        if got.is_null() {
            return refused("put private memory", at, &seen(at));
        }
    }
    true
}

/// Memory without an address and without a name: a section that only its
/// handle leads to. It gets addresses with [`Object::map`], and nothing
/// else reaches it.
pub struct Object {
    section: HANDLE,
}

// The handle is a number that any thread may use.
unsafe impl Send for Object {}
unsafe impl Sync for Object {}

impl Object {
    /// A memory object of `size` bytes, filled with zeros. It costs
    /// nothing until bytes of it are given an address: then those are
    /// committed. Its size is set once.
    pub fn new(size: u64) -> Option<Object> {
        let section = unsafe {
            CreateFileMappingW(
                INVALID_HANDLE_VALUE,
                null(),
                PAGE_READWRITE | SEC_RESERVE,
                (size >> 32) as u32,
                size as u32,
                null(),
            )
        };
        (!section.is_null()).then_some(Object { section })
    }

    /// Put the `len` bytes at `offset` of the object at `addr`, readable,
    /// and writable if `writable` says so, never executable. The caller
    /// knows the range to be whole pieces of address space that
    /// [`reserve`] gave, and the offset to be whole pieces within the
    /// object. The same bytes can be at other addresses too; a store
    /// through one of them shows at all. Returns whether it did. If not,
    /// what is at the range is not known.
    pub fn map(&self, addr: u64, len: u64, offset: u64, writable: bool) -> bool {
        if addr % PIECE != 0 || len % PIECE != 0 || offset % PIECE != 0 || !clear(addr, len) {
            return false;
        }
        for at in (addr..addr + len).step_by(PIECE as usize) {
            split(at);
            let view = unsafe {
                MapViewOfFile3(
                    self.section,
                    process(),
                    at as *const c_void,
                    offset + (at - addr),
                    PIECE as usize,
                    MEM_REPLACE_PLACEHOLDER,
                    PAGE_READWRITE,
                    null_mut(),
                    0,
                )
            };
            if view.Value.is_null() {
                return refused("put a view", at, &seen(at));
            }
            // The bytes are the object's, and committed for all the
            // places they are at; then this place's own protection.
            let at = at as *const c_void;
            let committed = unsafe { VirtualAlloc(at, PIECE as usize, MEM_COMMIT, PAGE_READWRITE) };
            let mut before = 0;
            if committed.is_null()
                || (!writable
                    && unsafe { VirtualProtect(at, PIECE as usize, PAGE_READONLY, &mut before) }
                        == 0)
            {
                return refused("commit a view", at as u64, &seen(at as u64));
            }
        }
        true
    }
}

/* Code memory */

/// How much code memory a process can have: each is a sandbox's.
const CODE_PLACES: usize = 1024;

/// All code memory of this process: where each starts and how long it is.
/// A place is written once, the length first, and read without a lock,
/// since the fault handler reads it.
static CODE: [[AtomicU64; 2]; CODE_PLACES] =
    [const { [AtomicU64::new(0), AtomicU64::new(0)] }; CODE_PLACES];
static CODE_COUNT: AtomicUsize = AtomicUsize::new(0);

/// Are the bytes from `addr` up to `up_to` in one code memory?
fn in_code(addr: u64, up_to: u64) -> bool {
    let count = CODE_COUNT.load(Ordering::SeqCst).min(CODE_PLACES);
    CODE[..count].iter().any(|place| {
        let base = place[0].load(Ordering::SeqCst);
        let len = place[1].load(Ordering::SeqCst);
        base != 0 && base <= addr && addr <= up_to && up_to <= base + len
    })
}

/// Reserve `len` bytes of memory for code: filled with zeros, executable,
/// and written only by [`write_code`]. It is reserved only: a page is
/// committed, with zeros, when it is first written or first touched (the
/// fault handler does the latter).
pub fn reserve_code(len: u64) -> Option<u64> {
    handle_faults();
    let at = unsafe { VirtualAlloc(null(), len as usize, MEM_RESERVE, PAGE_NOACCESS) };
    if at.is_null() {
        return None;
    }
    let place = CODE_COUNT.fetch_add(1, Ordering::SeqCst);
    if place >= CODE_PLACES {
        unsafe { VirtualFree(at, 0, MEM_RELEASE) };
        return None;
    }
    CODE[place][1].store(len, Ordering::SeqCst);
    CODE[place][0].store(at as u64, Ordering::SeqCst);
    Some(at as u64)
}

/// Code that this thread wrote and that the CPU is not made to see yet,
/// and the pages it made writable last.
struct Pending {
    written: Written,
    open: (u64, u64),
}

thread_local! {
    static PENDING: core::cell::RefCell<Pending> = const {
        core::cell::RefCell::new(Pending {
            written: Written::new(),
            open: (0, 0),
        })
    };
}

/// Write bytes at `addr`, which the caller knows to be code memory of
/// this process: an address of a range that [`reserve_code`] gave. Code
/// memory can be run and not written; the pages of the bytes are made
/// writable, and not runnable, until [`code_written`], which has to come
/// before code memory runs again. No accepted instruction changes what
/// can be done with memory. Bytes that are not all in one code memory
/// are not written: `keep` ends, as it does if the system has no memory
/// for them.
pub unsafe fn write_code(addr: u64, bytes: &[u8]) {
    let up_to = addr.wrapping_add(bytes.len() as u64);
    let full = PENDING.with_borrow_mut(|p| {
        if !(p.open.0 <= addr && addr <= up_to && up_to <= p.open.1) {
            if !in_code(addr, up_to) {
                end(1, b"keep: a write to memory that is not code memory\n");
            }
            let lo = addr & !(SYSTEM_PAGE - 1);
            let hi = up_to.next_multiple_of(SYSTEM_PAGE);
            let (at, len) = (lo as *const c_void, (hi - lo) as usize);
            let mut before = 0;
            if unsafe { VirtualAlloc(at, len, MEM_COMMIT, PAGE_READWRITE) }.is_null()
                || unsafe { VirtualProtect(at, len, PAGE_READWRITE, &mut before) } == 0
            {
                end(1, b"keep: the system has no memory for code\n");
            }
            p.open = (lo, hi);
        }
        unsafe { core::ptr::copy_nonoverlapping(bytes.as_ptr(), addr as *mut u8, bytes.len()) };
        p.written.note(addr, up_to)
    });
    if full {
        code_written();
    }
}

/// Make the code that this thread wrote runnable and not writable again,
/// and make the CPU see it. Called before sandboxed code runs again.
pub fn code_written() {
    PENDING.with_borrow_mut(|p| {
        p.open = (0, 0);
        p.written.take(|lo, hi| {
            let from = lo & !(SYSTEM_PAGE - 1);
            let len = (hi.next_multiple_of(SYSTEM_PAGE) - from) as usize;
            let mut before = 0;
            unsafe {
                VirtualProtect(from as *const c_void, len, PAGE_EXECUTE_READ, &mut before);
                FlushInstructionCache(process(), lo as *const c_void, (hi - lo) as usize);
            }
        });
    });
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

/* Faults */

/// The signal for a word that is no instruction, and the one for memory
/// that cannot be reached, as the fault handler reports them: Linux's
/// numbers, which the supervisor knows.
pub const ILLEGAL_INSTRUCTION: i32 = 4;
const NO_MEMORY: i32 = 11;

/// A thread that faulted, as the system hands it to the handler: which
/// fault, where, and at which address the thread goes on.
pub struct Faulted {
    signal: i32,
    address: u64,
    context: *mut CONTEXT,
    not_ours: bool,
}

impl Faulted {
    /// The fault's number: [`ILLEGAL_INSTRUCTION`] for a word that is no
    /// instruction, another for memory that cannot be reached.
    pub fn signal(&self) -> i32 {
        self.signal
    }

    /// The address of the instruction that faulted.
    pub fn pc(&self) -> u64 {
        unsafe { (*self.context).Pc }
    }

    /// The address that could not be reached.
    pub fn address(&self) -> u64 {
        self.address
    }

    /// Let the thread go on at `pc`, with all its registers as the fault
    /// left them.
    pub fn go_on_at(&mut self, pc: u64) {
        unsafe { (*self.context).Pc = pc };
    }

    /// Let the system end the process for this fault as it does for a
    /// program without a handler.
    pub fn is_not_ours(&mut self) {
        self.not_ours = true;
    }
}

/// What is called for a fault. Set once.
static ON_FAULT: std::sync::OnceLock<fn(&mut Faulted)> = std::sync::OnceLock::new();

/// What the handler tells the system: the thread goes on as its context
/// says, or the fault is someone else's.
const GO_ON: i32 = -1;
const NOT_OURS: i32 = 0;

unsafe extern "system" fn faulted(pointers: *mut EXCEPTION_POINTERS) -> i32 {
    let record = unsafe { &*(*pointers).ExceptionRecord };
    let (signal, address) = match record.ExceptionCode {
        EXCEPTION_ILLEGAL_INSTRUCTION => (ILLEGAL_INSTRUCTION, record.ExceptionAddress as u64),
        // The second number the system gives with these is the address.
        EXCEPTION_ACCESS_VIOLATION | EXCEPTION_IN_PAGE_ERROR => {
            (NO_MEMORY, record.ExceptionInformation[1] as u64)
        }
        _ => return NOT_OURS,
    };
    // Code memory that was never written or touched: it is reserved, and
    // is to be zeros that can be run. Commit the page, and try again.
    if signal == NO_MEMORY && in_code(address, address) {
        let page = (address & !(SYSTEM_PAGE - 1)) as *const c_void;
        let mut is: MEMORY_BASIC_INFORMATION = unsafe { core::mem::zeroed() };
        let size = core::mem::size_of::<MEMORY_BASIC_INFORMATION>();
        if unsafe { VirtualQuery(page, &mut is, size) } != 0
            && is.State == MEM_RESERVE
            && !unsafe { VirtualAlloc(page, SYSTEM_PAGE as usize, MEM_COMMIT, PAGE_EXECUTE_READ) }
                .is_null()
        {
            return GO_ON;
        }
    }
    let Some(f) = ON_FAULT.get() else {
        return NOT_OURS;
    };
    let mut fault = Faulted {
        signal,
        address,
        context: unsafe { (*pointers).ContextRecord },
        not_ours: false,
    };
    f(&mut fault);
    if fault.not_ours { NOT_OURS } else { GO_ON }
}

/// From now on the system calls [`faulted`] first for every fault of this
/// process.
fn handle_faults() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| unsafe {
        AddVectoredExceptionHandler(1, Some(faulted));
    });
}

/// From now on `f` is called for a thread that faults: on memory it
/// cannot reach, and on a word that is no instruction. It runs on the
/// stack of the thread that faulted.
pub fn on_faults(f: fn(&mut Faulted)) {
    let _ = ON_FAULT.set(f);
    handle_faults();
}

/* Bytes in and out, time, random bytes */

/// The number of the system's last error.
pub fn last_error() -> i32 {
    unsafe { GetLastError() as i32 }
}

/// What the interrupted code finds as the error of its last call.
pub fn error_now() -> i32 {
    last_error()
}

pub fn set_error_now(error: i32) {
    unsafe { SetLastError(error as u32) };
}

/// The handle of a standard stream.
fn standard(raw: Raw) -> HANDLE {
    let which = match raw {
        super::INPUT => STD_INPUT_HANDLE,
        super::OUTPUT => STD_OUTPUT_HANDLE,
        _ => STD_ERROR_HANDLE,
    };
    unsafe { GetStdHandle(which) }
}

/// Write the bytes at `at` to the handle `to`. How many were written, or
/// the system's error.
unsafe fn write_to(to: HANDLE, at: *const u8, len: u64) -> Result<u64, i32> {
    let mut written = 0;
    let len = len.min(u32::MAX as u64) as u32;
    if unsafe { WriteFile(to, at, len, &mut written, null_mut()) } == 0 {
        Err(last_error())
    } else {
        Ok(written as u64)
    }
}

/// Read up to `len` bytes from the handle `from` to `at`. How many were
/// read, 0 at the end, or the system's error. A pipe whose other end is
/// gone is at its end.
unsafe fn read_from(from: HANDLE, at: *mut u8, len: u64) -> Result<u64, i32> {
    let mut read = 0;
    let len = len.min(u32::MAX as u64) as u32;
    if unsafe { ReadFile(from, at, len, &mut read, null_mut()) } == 0 {
        match last_error() as u32 {
            ERROR_BROKEN_PIPE => Ok(0),
            error => Err(error as i32),
        }
    } else {
        Ok(read as u64)
    }
}

/// Write the `len` bytes at `addr` to the output stream `stream` (1 or
/// 2). How many were written, or the system's error.
pub unsafe fn output(stream: u32, addr: u64, len: u64) -> Result<u64, i32> {
    unsafe { write_to(standard(stream as Raw), addr as *const u8, len) }
}

/// Copy up to `len` bytes of `file`, from its byte `offset` on, to
/// `addr`. How many were copied, or the system's error.
pub unsafe fn read_file_at(
    file: &std::fs::File,
    addr: u64,
    len: u64,
    offset: i64,
) -> Result<u64, i32> {
    use std::os::windows::fs::FileExt;
    let bytes = unsafe { core::slice::from_raw_parts_mut(addr as *mut u8, len as usize) };
    match file.seek_read(bytes, offset as u64) {
        Ok(n) => Ok(n as u64),
        Err(e) => Err(e.raw_os_error().unwrap_or(ERROR_ACCESS_DENIED as i32)),
    }
}

/// Is there something to read on standard input, or is it at its end?
/// Of a pipe the system says how much there is, and a file can always be
/// read. A console is asked whether anything happened at it, which may be
/// something else than a key: then reading waits for one.
pub fn input_ready() -> bool {
    let input = standard(super::INPUT);
    match unsafe { GetFileType(input) } {
        FILE_TYPE_PIPE => {
            let mut there = 0;
            let asked =
                unsafe { PeekNamedPipe(input, null_mut(), 0, null_mut(), &mut there, null_mut()) };
            // A pipe that cannot be asked is at its end.
            asked == 0 || there > 0
        }
        FILE_TYPE_CHAR => unsafe { WaitForSingleObject(input, 0) == WAIT_OBJECT_0 },
        _ => true,
    }
}

/// Copy up to `len` bytes of standard input to `addr`. How many were
/// copied, 0 at the end of the input; `None` for an error.
pub unsafe fn input(addr: u64, len: u64) -> Option<u64> {
    unsafe { read_from(standard(super::INPUT), addr as *mut u8, len) }.ok()
}

/// What the system's counter says, in nanoseconds: it counts from some
/// time before the process started, and never goes back.
fn counter() -> u64 {
    static EACH_SECOND: AtomicU64 = AtomicU64::new(0);
    let mut each_second = EACH_SECOND.load(Ordering::Relaxed) as i64;
    if each_second == 0 {
        unsafe { QueryPerformanceFrequency(&mut each_second) };
        EACH_SECOND.store(each_second as u64, Ordering::Relaxed);
    }
    let mut now = 0i64;
    unsafe { QueryPerformanceCounter(&mut now) };
    (now as u128 * 1_000_000_000 / each_second.max(1) as u128) as u64
}

/// The time this machine has been up, in nanoseconds: the system's
/// quickest clock, and one that never goes back.
pub fn uptime() -> u64 {
    counter()
}

/// A clock that never goes back, in nanoseconds.
pub fn steady() -> u64 {
    counter()
}

/// The system's time `time`, which counts tenths of microseconds, in
/// nanoseconds.
fn nanoseconds(time: &FILETIME) -> u64 {
    (((time.dwHighDateTime as u64) << 32) | time.dwLowDateTime as u64).wrapping_mul(100)
}

/// The time of day in nanoseconds, counted from the start of 1970. The
/// system counts from the start of 1601.
pub fn time_of_day() -> u64 {
    let mut now: FILETIME = unsafe { core::mem::zeroed() };
    unsafe { GetSystemTimePreciseAsFileTime(&mut now) };
    nanoseconds(&now).wrapping_sub(11_644_473_600 * 1_000_000_000)
}

/// How much processor time this process has used, in nanoseconds.
pub fn processor_time() -> u64 {
    let mut times: [FILETIME; 4] = unsafe { core::mem::zeroed() };
    let [started, ended, inside, outside] = &mut times;
    unsafe { GetProcessTimes(process(), started, ended, inside, outside) };
    nanoseconds(inside).wrapping_add(nanoseconds(outside))
}

/// Fill the `len` bytes at `addr` with random bytes of the system. If the
/// system gives none, `keep` ends.
pub unsafe fn random(addr: u64, len: u64) {
    let mut done = 0;
    while done < len {
        let piece = (len - done).min(1 << 30) as u32;
        let at = (addr + done) as *mut u8;
        let status =
            unsafe { BCryptGenRandom(null_mut(), at, piece, BCRYPT_USE_SYSTEM_PREFERRED_RNG) };
        if status != 0 {
            end(1, b"keep: the system gives no random bytes\n");
        }
        done += piece as u64;
    }
}

/// Let `ns` nanoseconds pass.
pub fn sleep(ns: u64) {
    std::thread::sleep(std::time::Duration::from_nanos(ns));
}

/* The end of `keep` */

/// End this process at once with `status`, after writing `message` to
/// standard error. None of the calls registered for the end are made.
/// May be called anywhere.
pub fn end(status: i32, message: &[u8]) -> ! {
    unsafe {
        let _ = write_to(
            standard(super::ERRORS),
            message.as_ptr(),
            message.len() as u64,
        );
        TerminateProcess(process(), status as u32);
    }
    // The system does not come back from that.
    loop {
        core::hint::spin_loop();
    }
}

unsafe extern "C" {
    /// The C library's list of calls for the end of the process.
    fn atexit(f: extern "C" fn()) -> i32;
}

/// Call `f` when this process ends in the ordinary way.
pub fn at_end(f: extern "C" fn()) {
    unsafe { atexit(f) };
}

/* Descriptors, and waiting for them */

/// The system's errors that the shared code tells apart: a call that was
/// interrupted, which Windows does not have, and one that would have to
/// wait.
pub const INTERRUPTED: i32 = -1;
pub const WOULD_WAIT: i32 = WSAEWOULDBLOCK;

/// What is not done on Windows yet says so with this error.
const NOT_YET: i32 = ERROR_CALL_NOT_IMPLEMENTED as i32;

/// Windows has no small numbers for what is open, as the rest of `keep`
/// passes them around: they are made here. 0, 1 and 2 are the standard
/// streams; from 3 on, a number is a place in this table. Sockets are all
/// there is in it so far.
static SOCKETS: Mutex<Vec<Option<SOCKET>>> = Mutex::new(Vec::new());
const FIRST: Raw = 3;

/// The socket that `raw` is the number of.
fn socket_of(raw: Raw) -> Option<SOCKET> {
    let sockets = SOCKETS.lock().unwrap_or_else(|e| e.into_inner());
    *sockets.get(usize::try_from(raw - FIRST).ok()?)?
}

/// An open descriptor of `keep`'s own, closed when it is dropped: a
/// socket and its number. (An open file is only kept so far: it has no
/// number, and no call takes it.)
pub struct Owned {
    raw: Raw,
    #[allow(dead_code)]
    file: Option<std::fs::File>,
}

impl Owned {
    /// The descriptor, for the calls here.
    pub fn raw(&self) -> Raw {
        self.raw
    }

    /// A number for the socket `socket`, which is `keep`'s from now on:
    /// it never waits, and is not passed on to programs that `keep`
    /// starts. `None`, and the socket closed, if it cannot be made so.
    fn of(socket: SOCKET) -> Option<Owned> {
        let mut on = 1;
        let ready = unsafe {
            ioctlsocket(socket, FIONBIO, &mut on) == 0
                && SetHandleInformation(socket as HANDLE, HANDLE_FLAG_INHERIT, 0) != 0
        };
        if !ready {
            unsafe { closesocket(socket) };
            return None;
        }
        let mut sockets = SOCKETS.lock().unwrap_or_else(|e| e.into_inner());
        let place = match sockets.iter().position(Option::is_none) {
            Some(place) => place,
            None => {
                sockets.push(None);
                sockets.len() - 1
            }
        };
        sockets[place] = Some(socket);
        Some(Owned {
            raw: place as Raw + FIRST,
            file: None,
        })
    }
}

impl Drop for Owned {
    fn drop(&mut self) {
        if self.raw < FIRST {
            return;
        }
        let mut sockets = SOCKETS.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(socket) = sockets[(self.raw - FIRST) as usize].take() {
            unsafe { closesocket(socket) };
        }
    }
}

/// The system's last error of a socket call.
fn socket_failed() -> i32 {
    unsafe { WSAGetLastError() }
}

/// Sockets are to be asked for before the first is made.
fn sockets_start() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| unsafe {
        let mut said: WSADATA = core::mem::zeroed();
        WSAStartup(0x0202, &mut said);
    });
}

/// Write `bytes` to `raw`. How many were written, or the system's error.
/// May be called anywhere.
pub fn write(raw: Raw, bytes: &[u8]) -> Result<usize, i32> {
    match raw {
        super::OUTPUT | super::ERRORS => {
            unsafe { write_to(standard(raw), bytes.as_ptr(), bytes.len() as u64) }
                .map(|n| n as usize)
        }
        _ => send(raw, bytes),
    }
}

/// Read from `raw` into `bytes`. How many were read, 0 at the end, or the
/// system's error.
pub fn read(raw: Raw, bytes: &mut [u8]) -> Result<usize, i32> {
    match raw {
        super::INPUT => unsafe { read_from(standard(raw), bytes.as_mut_ptr(), bytes.len() as u64) }
            .map(|n| n as usize),
        _ => receive(raw, bytes),
    }
}

/// A pipe whose two ends do not wait and are not passed on to programs
/// that `keep` starts: the end to read from, and the end to write to.
/// Windows cannot wait for a pipe and a socket in one call, so this is a
/// connection of this machine to itself: two sockets. Nobody else gets
/// to be the other end: the one that is taken is the one that was made.
pub fn pipe() -> Option<(Raw, Raw)> {
    use std::os::windows::io::IntoRawSocket;
    let here = std::net::TcpListener::bind((std::net::Ipv4Addr::LOCALHOST, 0)).ok()?;
    let to = std::net::TcpStream::connect(here.local_addr().ok()?).ok()?;
    let (from, came_from) = here.accept().ok()?;
    if came_from != to.local_addr().ok()? {
        return None;
    }
    let from = Owned::of(from.into_raw_socket() as SOCKET)?;
    let to = Owned::of(to.into_raw_socket() as SOCKET)?;
    let ends = (from.raw, to.raw);
    // They stay open for as long as `keep` runs.
    core::mem::forget(from);
    core::mem::forget(to);
    Some(ends)
}

/// Wait until one of `waited` is as it is waited for, or `ms`
/// milliseconds have passed; for ever if `ms` is below 0. Says of each
/// what is the case. Returns whether the wait came to an end by itself:
/// not if the system refused it.
///
/// Windows waits for sockets in one call, and for nothing else with them.
/// So standard input, when it is waited for, is asked again and again
/// between waits for the sockets of at most a hundredth of a second each.
/// A descriptor that is neither is gone.
pub fn wait_for(waited: &mut [Waited], ms: i32) -> bool {
    let until = (ms >= 0).then(|| steady() + ms as u64 * 1_000_000);
    let mut asked: Vec<WSAPOLLFD> = Vec::new();
    let mut whose: Vec<usize> = Vec::new();
    let (mut now, mut input) = (false, false);
    for (i, w) in waited.iter_mut().enumerate() {
        (w.is_readable, w.is_writable, w.is_over) = (false, false, false);
        match w.raw {
            super::NONE => {}
            super::INPUT => input |= w.readable,
            super::OUTPUT | super::ERRORS => w.is_writable = w.writable,
            _ => match socket_of(w.raw) {
                Some(socket) if w.readable || w.writable => {
                    let events = if w.readable { POLLRDNORM } else { 0 }
                        | if w.writable { POLLWRNORM } else { 0 };
                    asked.push(WSAPOLLFD {
                        fd: socket,
                        events,
                        revents: 0,
                    });
                    whose.push(i);
                }
                Some(_) => {}
                None => w.is_over = true,
            },
        }
        now |= w.is_writable || w.is_over;
    }
    loop {
        let input_is = input && input_ready();
        let left = until.map(|until| until.saturating_sub(steady()).div_ceil(1_000_000));
        // How long to wait for the sockets this time, in milliseconds.
        let this = if now || input_is {
            0
        } else if input || asked.is_empty() {
            left.unwrap_or(10).min(10)
        } else {
            left.unwrap_or(u64::MAX).min(i32::MAX as u64)
        };
        let ready = if asked.is_empty() {
            sleep(this * 1_000_000);
            0
        } else {
            unsafe { WSAPoll(asked.as_mut_ptr(), asked.len() as u32, this as i32) }
        };
        if ready < 0 {
            return false;
        }
        if ready > 0 || now || input_is || left == Some(0) {
            for (is, &i) in asked.iter().zip(&whose) {
                let is = is.revents;
                waited[i].is_readable = is & POLLRDNORM != 0;
                waited[i].is_writable = is & POLLWRNORM != 0;
                waited[i].is_over = is & (POLLERR | POLLHUP | POLLNVAL) != 0;
            }
            for w in waited.iter_mut().filter(|w| w.raw == super::INPUT) {
                w.is_readable = w.readable && input_is;
            }
            return true;
        }
    }
}

/// A tenant's open files and sockets are open files of `keep`. Windows
/// lets a program have as many as it has memory for: nothing to ask.
pub fn more_descriptors() {}

/* Sockets */

/// The descriptor of a port that takes connections.
pub fn listener(listener: std::net::TcpListener) -> Owned {
    use std::os::windows::io::IntoRawSocket;
    // A socket that cannot be prepared is closed, and has no number:
    // every call on it fails.
    Owned::of(listener.into_raw_socket() as SOCKET).unwrap_or(Owned {
        raw: super::NONE,
        file: None,
    })
}

/// A socket of the Internet protocol, version 4: a stream of bytes, or
/// datagrams if `datagrams` says so. It never waits.
pub fn socket(datagrams: bool) -> Result<Owned, i32> {
    sockets_start();
    let kind = if datagrams { SOCK_DGRAM } else { SOCK_STREAM };
    let flags = WSA_FLAG_OVERLAPPED | WSA_FLAG_NO_HANDLE_INHERIT;
    let made = unsafe { WSASocketW(AF_INET as i32, kind, 0, null(), 0, flags) };
    if made == INVALID_SOCKET {
        return Err(socket_failed());
    }
    Owned::of(made).ok_or_else(socket_failed)
}

/// The socket that `raw` is the number of, or the error for a number
/// that is none.
fn socket_or(raw: Raw) -> Result<SOCKET, i32> {
    socket_of(raw).ok_or(WSAENOTSOCK)
}

/// Connect the socket `raw` to the port `port` at `address`, and to
/// nothing else. A stream connects while the caller goes on: that is no
/// error.
pub fn connect(raw: Raw, address: [u8; 4], port: u16) -> Result<(), i32> {
    let mut name: SOCKADDR_IN = unsafe { core::mem::zeroed() };
    name.sin_family = AF_INET;
    name.sin_port = port.to_be();
    name.sin_addr.S_un.S_addr = u32::from_ne_bytes(address);
    let size = core::mem::size_of::<SOCKADDR_IN>() as i32;
    let done = unsafe { winsock_connect(socket_or(raw)?, (&raw const name).cast(), size) };
    if done != 0 && socket_failed() != WSAEWOULDBLOCK {
        Err(socket_failed())
    } else {
        Ok(())
    }
}

/// Send `bytes` on the socket `raw`. How many were taken. Windows sends
/// no signal for a connection that is gone: it is an error.
pub fn send(raw: Raw, bytes: &[u8]) -> Result<usize, i32> {
    let len = bytes.len().min(i32::MAX as usize) as i32;
    let n = unsafe { winsock_send(socket_or(raw)?, bytes.as_ptr(), len, 0) };
    if n < 0 {
        Err(socket_failed())
    } else {
        Ok(n as usize)
    }
}

/// Receive from the socket `raw` into `bytes`. How many came: 0 when a
/// stream is at its end.
pub fn receive(raw: Raw, bytes: &mut [u8]) -> Result<usize, i32> {
    let len = bytes.len().min(i32::MAX as usize) as i32;
    let n = unsafe { recv(socket_or(raw)?, bytes.as_mut_ptr(), len, 0) };
    if n < 0 {
        Err(socket_failed())
    } else {
        Ok(n as usize)
    }
}

/// Take a connection that came in on the socket `raw`. `Ok(None)` for
/// one that cannot be prepared.
pub fn accept(raw: Raw) -> Result<Option<Owned>, i32> {
    let taken = unsafe { winsock_accept(socket_or(raw)?, null_mut(), null_mut()) };
    if taken == INVALID_SOCKET {
        return Err(socket_failed());
    }
    Ok(Owned::of(taken))
}

/// How the connecting of the socket `raw` went: 0, or the system's
/// number for the error. `Err` if the system does not say.
pub fn socket_error(raw: Raw) -> Result<i32, i32> {
    let mut error = 0i32;
    let mut size = core::mem::size_of::<i32>() as i32;
    let at = (&raw mut error).cast();
    if unsafe { getsockopt(socket_or(raw)?, SOL_SOCKET, SO_ERROR, at, &mut size) } != 0 {
        Err(socket_failed())
    } else {
        Ok(error)
    }
}

/// Nothing more will be sent on the stream `raw`.
pub fn finish(raw: Raw) -> Result<(), i32> {
    if unsafe { shutdown(socket_or(raw)?, SD_SEND) } == 0 {
        Ok(())
    } else {
        Err(socket_failed())
    }
}

/* Errors */

/// The system's error number `host` as Linux's number for it, which a
/// tenant knows. Those that the calls here can give are named, and the
/// rest are an error of input and output.
pub fn linux_error(host: i32) -> u64 {
    match host {
        WSAEINTR => 4,
        WSAEBADF => 9,
        WSAEWOULDBLOCK => 11,
        WSAEACCES => 13,
        WSAEFAULT => 14,
        WSAEINVAL => 22,
        WSAEMFILE => 24,
        WSAESHUTDOWN => 32,
        WSAENOTSOCK => 88,
        WSAEMSGSIZE => 90,
        WSAEADDRINUSE => 98,
        WSAEADDRNOTAVAIL => 99,
        WSAENETDOWN => 100,
        WSAENETUNREACH => 101,
        WSAECONNABORTED => 103,
        WSAECONNRESET => 104,
        WSAENOBUFS => 105,
        WSAEISCONN => 106,
        WSAENOTCONN => 107,
        WSAETIMEDOUT => 110,
        WSAECONNREFUSED => 111,
        WSAEHOSTUNREACH => 113,
        WSAEALREADY => 114,
        WSAEINPROGRESS => 115,
        _ => match host as u32 {
            ERROR_FILE_NOT_FOUND | ERROR_PATH_NOT_FOUND => 2,
            ERROR_INVALID_HANDLE => 9,
            ERROR_NOT_ENOUGH_MEMORY | ERROR_OUTOFMEMORY => 12,
            ERROR_ACCESS_DENIED => 13,
            ERROR_ALREADY_EXISTS => 17,
            ERROR_DIRECTORY => 20,
            ERROR_BROKEN_PIPE | ERROR_NO_DATA => 32,
            ERROR_CALL_NOT_IMPLEMENTED => 38,
            _ => 5,
        },
    }
}

/// The system's errors that the shared code tells apart.
pub const EXISTS: i32 = ERROR_ALREADY_EXISTS as i32;
pub const NOT_A_DIRECTORY: i32 = ERROR_DIRECTORY as i32;
/// What the system says of a directory that is to be removed as a file.
pub const REMOVING_A_DIRECTORY: i32 = ERROR_ACCESS_DENIED as i32;

/* Not on Windows yet: what only a container needs */

/// The settings of a terminal. `keep` takes no console for a tenant yet.
#[derive(Clone, Copy)]
pub struct Terminal;

/// The settings of the terminal that standard input and standard output
/// are, if they are one: none yet.
pub fn terminal() -> Option<Terminal> {
    None
}

impl Terminal {
    pub fn make_raw(&self) -> bool {
        false
    }

    pub fn set(&self) {}
}

/// The rows and columns of the terminal that standard input is; 0 for
/// what it does not know.
pub fn terminal_size() -> (u16, u16) {
    (0, 0)
}

/// The signals that are passed on to a tenant, by Linux's numbers, which
/// the tenant knows. None comes yet.
pub const SIZE_CHANGED: i32 = 28;

/// Nothing is passed on to a tenant yet: what the console sends for the
/// interrupt key ends `keep`, as it ends a program that does not ask.
pub fn on_signals(_f: extern "C" fn(i32)) {}

/// From now on `f` is called each time this process has used `micros`
/// microseconds of processor time, whatever code used it, with the thread
/// that called this stopped where that finds it: the thread that runs the
/// tenant. Windows has no timer that interrupts a thread. Another thread
/// looks at the processor time twice in every `micros` microseconds that
/// pass, and when that much more was used it stops the first thread,
/// calls `f`, and lets the thread go on. So `f` makes only calls that may
/// be made while another thread is stopped anywhere: none that takes
/// memory or a lock.
pub fn on_processor_time(micros: i32, f: extern "C" fn(i32)) {
    let mut thread = null_mut();
    let same = unsafe {
        DuplicateHandle(
            process(),
            GetCurrentThread(),
            process(),
            &mut thread,
            0,
            0,
            DUPLICATE_SAME_ACCESS,
        )
    };
    if same == 0 {
        // Rather no tenant than one without the limit it was to have.
        end(2, b"keep: no share of a processor can be kept\n");
    }
    let thread = thread as usize;
    let every = micros.max(1) as u64 * 1000;
    std::thread::spawn(move || {
        let mut then = processor_time();
        loop {
            sleep(every / 2);
            let now = processor_time();
            if now.saturating_sub(then) >= every {
                then = now;
                unsafe {
                    SuspendThread(thread as HANDLE);
                    f(0);
                    ResumeThread(thread as HANDLE);
                }
            }
        }
    });
}

/// A socket of this machine alone that takes connections, and a
/// connection to one: the way in for commands. There are none yet:
/// nothing makes a value of these types.
pub struct LocalListener(());
pub struct LocalStream(());

fn not_yet() -> std::io::Error {
    std::io::Error::from_raw_os_error(NOT_YET)
}

impl LocalListener {
    pub fn set_nonblocking(&self, _: bool) -> std::io::Result<()> {
        Err(not_yet())
    }
}

impl LocalStream {
    pub fn set_nonblocking(&self, _: bool) -> std::io::Result<()> {
        Err(not_yet())
    }
}

impl std::io::Read for LocalStream {
    fn read(&mut self, _: &mut [u8]) -> std::io::Result<usize> {
        Err(not_yet())
    }
}

impl std::io::Write for LocalStream {
    fn write(&mut self, _: &[u8]) -> std::io::Result<usize> {
        Err(not_yet())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Err(not_yet())
    }
}

pub fn local_listener(_listener: LocalListener) -> Owned {
    unreachable!("no local socket is made on Windows yet")
}

pub fn local_raw(_stream: &LocalStream) -> Raw {
    super::NONE
}

pub fn opened(file: std::fs::File) -> Owned {
    Owned {
        raw: super::NONE,
        file: Some(file),
    }
}

pub fn stat(_raw: Raw) -> Result<[u64; 6], i32> {
    Err(NOT_YET)
}

pub fn stat_at(_dir: Raw, _name: &core::ffi::CStr) -> Result<[u64; 6], i32> {
    Err(NOT_YET)
}

pub fn make_directory_at(_dir: Raw, _name: &core::ffi::CStr, _mode: u32) -> Result<(), i32> {
    Err(NOT_YET)
}

pub fn open_at(_dir: Raw, _name: &core::ffi::CStr, _how: &How) -> Result<Owned, i32> {
    Err(NOT_YET)
}

pub fn read_at(_raw: Raw, _bytes: &mut [u8], _offset: i64) -> Result<usize, i32> {
    Err(NOT_YET)
}

pub fn write_at(_raw: Raw, _bytes: &[u8], _offset: i64) -> Result<usize, i32> {
    Err(NOT_YET)
}

pub fn truncate(_raw: Raw, _size: i64) -> Result<(), i32> {
    Err(NOT_YET)
}

pub fn sync(_raw: Raw) -> Result<(), i32> {
    Err(NOT_YET)
}

pub fn list(_dir: Raw, _each: &mut dyn FnMut(&[u8], u64, u64) -> bool) -> Result<(), i32> {
    Err(NOT_YET)
}

pub fn remove_at(_dir: Raw, _name: &core::ffi::CStr, _directory: bool) -> Result<(), i32> {
    Err(NOT_YET)
}

pub fn rename_at(
    _dir: Raw,
    _from: &core::ffi::CStr,
    _into: Raw,
    _to: &core::ffi::CStr,
) -> Result<(), i32> {
    Err(NOT_YET)
}

pub fn read_link_at(_dir: Raw, _name: &core::ffi::CStr, _bytes: &mut [u8]) -> Result<usize, i32> {
    Err(NOT_YET)
}

pub fn make_link_at(
    _dir: Raw,
    _name: &core::ffi::CStr,
    _says: &core::ffi::CStr,
) -> Result<(), i32> {
    Err(NOT_YET)
}

pub fn set_mode(_raw: Raw, _nine: u64) -> Result<(), i32> {
    Err(NOT_YET)
}

pub fn set_mode_at(_dir: Raw, _name: &core::ffi::CStr, _nine: u64) -> Result<(), i32> {
    Err(NOT_YET)
}

pub fn set_changed(_raw: Raw, _ns: u64) -> Result<(), i32> {
    Err(NOT_YET)
}

pub fn set_changed_at(_dir: Raw, _name: &core::ffi::CStr, _ns: u64) -> Result<(), i32> {
    Err(NOT_YET)
}

/// No file can be made yet, so there is none to mark.
pub fn mark(_raw: Raw) {}
