//! Windows on arm64.
//!
//! Programs run and containers start with what is here: memory, code
//! memory, faults, the standard streams, the clocks, random bytes,
//! sockets, a share of a processor, files, the way in for a second
//! command, the console as a tenant's terminal, and what the console
//! says in place of signals.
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
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use windows_sys::Wdk::Foundation::OBJECT_ATTRIBUTES;
use windows_sys::Wdk::Storage::FileSystem::{
    FILE_CASE_SENSITIVE_INFORMATION, FILE_CREATE, FILE_DIRECTORY_FILE, FILE_NON_DIRECTORY_FILE,
    FILE_OPEN, FILE_OPEN_IF, FILE_OPEN_REPARSE_POINT, FILE_OVERWRITE_IF,
    FILE_SYNCHRONOUS_IO_NONALERT, FileCaseSensitiveInformation, FileRenameInformationEx,
    IO_REPARSE_TAG_LX_SYMLINK, NtCreateFile, NtQueryEaFile, NtQueryInformationFile, NtSetEaFile,
    NtSetInformationFile,
};
use windows_sys::Win32::Foundation::{
    CloseHandle, ERROR_DIR_NOT_EMPTY, ERROR_DIRECTORY_NOT_SUPPORTED, ERROR_DISK_FULL,
    ERROR_FILE_EXISTS, ERROR_FILENAME_EXCED_RANGE, ERROR_HANDLE_EOF, ERROR_INVALID_FUNCTION,
    ERROR_INVALID_NAME, ERROR_NO_MORE_FILES, ERROR_NOT_A_REPARSE_POINT, ERROR_NOT_SUPPORTED,
    ERROR_SHARING_VIOLATION, ERROR_STOPPED_ON_SYMLINK, NTSTATUS, RtlNtStatusToDosError,
    STATUS_FILE_IS_A_DIRECTORY, UNICODE_STRING,
};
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
use windows_sys::Win32::NetworkManagement::IpHelper::{
    FIXED_INFO_W2KSP1, GetNetworkParams, IP_ADDR_STRING,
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
    BY_HANDLE_FILE_INFORMATION, DELETE, FILE_ADD_FILE, FILE_ADD_SUBDIRECTORY, FILE_APPEND_DATA,
    FILE_ATTRIBUTE_DIRECTORY, FILE_ATTRIBUTE_NORMAL, FILE_ATTRIBUTE_READONLY,
    FILE_ATTRIBUTE_REPARSE_POINT, FILE_ATTRIBUTE_TAG_INFO, FILE_BASIC_INFO, FILE_DELETE_CHILD,
    FILE_DISPOSITION_FLAG_DELETE, FILE_DISPOSITION_FLAG_IGNORE_READONLY_ATTRIBUTE,
    FILE_DISPOSITION_FLAG_POSIX_SEMANTICS, FILE_DISPOSITION_INFO_EX, FILE_END_OF_FILE_INFO,
    FILE_FLAG_BACKUP_SEMANTICS, FILE_ID_BOTH_DIR_INFO, FILE_LIST_DIRECTORY, FILE_READ_ATTRIBUTES,
    FILE_READ_DATA, FILE_READ_EA, FILE_RENAME_INFO, FILE_SHARE_DELETE, FILE_SHARE_READ,
    FILE_SHARE_WRITE, FILE_TRAVERSE, FILE_WRITE_ATTRIBUTES, FILE_WRITE_DATA, FILE_WRITE_EA,
    FileAttributeTagInfo, FileBasicInfo, FileDispositionInfoEx, FileEndOfFileInfo,
    FileIdBothDirectoryInfo, FileIdBothDirectoryRestartInfo, FlushFileBuffers,
    GetFileInformationByHandle, GetFileInformationByHandleEx, SYNCHRONIZE,
    SetFileInformationByHandle,
};
use windows_sys::Win32::Storage::FileSystem::{
    FILE_TYPE_CHAR, FILE_TYPE_PIPE, GetFileType, ReadFile, WriteFile,
};
use windows_sys::Win32::System::Console::{
    CONSOLE_SCREEN_BUFFER_INFO, CTRL_BREAK_EVENT, CTRL_C_EVENT, CTRL_CLOSE_EVENT,
    DISABLE_NEWLINE_AUTO_RETURN, ENABLE_PROCESSED_OUTPUT, ENABLE_VIRTUAL_TERMINAL_INPUT,
    ENABLE_VIRTUAL_TERMINAL_PROCESSING, ENABLE_WINDOW_INPUT, ENABLE_WRAP_AT_EOL_OUTPUT,
    GetConsoleCP, GetConsoleMode, GetConsoleOutputCP, GetConsoleScreenBufferInfo,
    GetNumberOfConsoleInputEvents, GetStdHandle, INPUT_RECORD, KEY_EVENT, ReadConsoleInputW,
    STD_ERROR_HANDLE, STD_INPUT_HANDLE, STD_OUTPUT_HANDLE, SetConsoleCP, SetConsoleCtrlHandler,
    SetConsoleMode, SetConsoleOutputCP, WINDOW_BUFFER_SIZE_EVENT,
};
use windows_sys::Win32::System::Diagnostics::Debug::{
    AddVectoredExceptionHandler, CONTEXT, EXCEPTION_POINTERS, FlushInstructionCache,
};
use windows_sys::Win32::System::IO::{DeviceIoControl, IO_STATUS_BLOCK, OVERLAPPED};
use windows_sys::Win32::System::Ioctl::{FSCTL_GET_REPARSE_POINT, FSCTL_SET_REPARSE_POINT};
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
use windows_sys::Win32::System::SystemServices::FILE_CS_FLAG_CASE_SENSITIVE_DIR;
use windows_sys::Win32::System::Threading::{
    GetCurrentProcess, GetCurrentThread, GetProcessTimes, ResumeThread, SuspendThread,
    TerminateProcess, WaitForSingleObject,
};
use windows_sys::Win32::System::WindowsProgramming::{
    FILE_CREATED, FILE_RENAME_FLAG_POSIX_SEMANTICS, FILE_RENAME_FLAG_REPLACE_IF_EXISTS,
};
use windows_sys::core::BOOL;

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
    if RAW.load(Ordering::SeqCst) {
        typed(false);
        return !TYPED.lock().unwrap_or_else(|e| e.into_inner()).0.is_empty();
    }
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
    if RAW.load(Ordering::SeqCst) {
        let bytes = unsafe { core::slice::from_raw_parts_mut(addr as *mut u8, len as usize) };
        return Some(read_typed(bytes) as u64);
    }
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
    /// The C library's end of the process: the calls of that list, and
    /// then the system's.
    #[link_name = "exit"]
    fn c_exit(status: i32) -> !;
}

/// Call `f` when this process ends in the ordinary way.
pub fn at_end(f: extern "C" fn()) {
    unsafe { atexit(f) };
}

/// End this process in the ordinary way, with the calls that were
/// registered for it. `std::process::exit` is the system's end here, which
/// makes none of them: the console would keep the container's settings,
/// and the socket for commands its file.
pub fn exit(status: i32) -> ! {
    use std::io::Write;
    let _ = std::io::stdout().flush();
    unsafe { c_exit(status) }
}

/* Another process */

/// Start `program` with `args` as a process that goes on when this one
/// and its console are gone: with no console, no standard input, and
/// with `log` as its standard output and standard error.
pub fn background(
    program: &std::path::Path,
    args: &[String],
    log: std::fs::File,
) -> std::io::Result<std::process::Child> {
    use std::os::windows::process::CommandExt;
    use std::process::{Command, Stdio};
    use windows_sys::Win32::System::Console::{
        GetStdHandle, STD_ERROR_HANDLE, STD_INPUT_HANDLE, STD_OUTPUT_HANDLE,
    };
    use windows_sys::Win32::System::Threading::{CREATE_NEW_PROCESS_GROUP, DETACHED_PROCESS};
    // A new process gets every handle of this one that may be passed on.
    // This one's own standard streams are not for it: whoever reads what
    // this process writes would wait for the new one too.
    for stream in [STD_INPUT_HANDLE, STD_OUTPUT_HANDLE, STD_ERROR_HANDLE] {
        unsafe {
            let handle = GetStdHandle(stream);
            if !handle.is_null() && handle != INVALID_HANDLE_VALUE {
                SetHandleInformation(handle, HANDLE_FLAG_INHERIT, 0);
            }
        }
    }
    let errors = log.try_clone()?;
    Command::new(program)
        .args(args)
        .stdin(Stdio::null())
        .stdout(log)
        .stderr(errors)
        .creation_flags(DETACHED_PROCESS | CREATE_NEW_PROCESS_GROUP)
        .spawn()
}

/* Descriptors, and waiting for them */

/// The system's errors that the shared code tells apart: a call that was
/// interrupted, which Windows does not have, and one that would have to
/// wait.
pub const INTERRUPTED: i32 = -1;
pub const WOULD_WAIT: i32 = WSAEWOULDBLOCK;

/// Windows has no small numbers for what is open, as the rest of `keep`
/// passes them around: they are made here. 0, 1 and 2 are the standard
/// streams; from 3 on, a number is a place in this table, of a socket or
/// of an open file or directory.
static OPEN: Mutex<Vec<Option<Open>>> = Mutex::new(Vec::new());
const FIRST: Raw = 3;

/// What a number stands for: a socket, or the handle of a file or a
/// directory.
#[derive(Clone, Copy)]
enum Open {
    Socket(SOCKET),
    File(usize),
}

/// What `raw` is the number of.
fn open_of(raw: Raw) -> Option<Open> {
    let open = OPEN.lock().unwrap_or_else(|e| e.into_inner());
    *open.get(usize::try_from(raw - FIRST).ok()?)?
}

/// The socket that `raw` is the number of.
fn socket_of(raw: Raw) -> Option<SOCKET> {
    match open_of(raw) {
        Some(Open::Socket(socket)) => Some(socket),
        _ => None,
    }
}

/// An open descriptor of `keep`'s own, closed when it is dropped: its
/// number.
pub struct Owned {
    raw: Raw,
}

impl Owned {
    /// The descriptor, for the calls here.
    pub fn raw(&self) -> Raw {
        self.raw
    }

    /// A number for `open`, which is `keep`'s from now on.
    fn keep(open: Open) -> Owned {
        let mut all = OPEN.lock().unwrap_or_else(|e| e.into_inner());
        let place = match all.iter().position(Option::is_none) {
            Some(place) => place,
            None => {
                all.push(None);
                all.len() - 1
            }
        };
        all[place] = Some(open);
        Owned {
            raw: place as Raw + FIRST,
        }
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
        Some(Owned::keep(Open::Socket(socket)))
    }
}

impl Drop for Owned {
    fn drop(&mut self) {
        if self.raw < FIRST {
            return;
        }
        let mut all = OPEN.lock().unwrap_or_else(|e| e.into_inner());
        match all[(self.raw - FIRST) as usize].take() {
            Some(Open::Socket(socket)) => unsafe {
                closesocket(socket);
            },
            Some(Open::File(handle)) => unsafe {
                CloseHandle(handle as HANDLE);
            },
            None => {}
        }
    }
}

/// The system's last error of a socket call.
fn socket_failed() -> i32 {
    unsafe { WSAGetLastError() }
}

/// Sockets are to be asked for before the first is made.
pub(super) fn sockets_start() {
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
        super::INPUT if RAW.load(Ordering::SeqCst) => Ok(read_typed(bytes)),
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
    Owned::of(listener.into_raw_socket() as SOCKET).unwrap_or(Owned { raw: super::NONE })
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
            ERROR_SHARING_VIOLATION => 16,
            ERROR_ALREADY_EXISTS | ERROR_FILE_EXISTS => 17,
            ERROR_DIRECTORY => 20,
            ERROR_DIRECTORY_NOT_SUPPORTED => 21,
            ERROR_INVALID_NAME | ERROR_NOT_A_REPARSE_POINT => 22,
            ERROR_DISK_FULL => 28,
            ERROR_BROKEN_PIPE | ERROR_NO_DATA => 32,
            ERROR_FILENAME_EXCED_RANGE => 36,
            ERROR_CALL_NOT_IMPLEMENTED => 38,
            ERROR_DIR_NOT_EMPTY => 39,
            ERROR_STOPPED_ON_SYMLINK => 40,
            ERROR_NOT_SUPPORTED => 95,
            _ => {
                // Which error it was is lost with the number 5: it is
                // said to whoever asks for it (`KEEP_ERRORS=1`).
                if std::env::var_os("KEEP_ERRORS").is_some() {
                    eprintln!("keep: the system's error {host} is an error of input and output");
                }
                5
            }
        },
    }
}

/* What reaches a tenant from outside */

/// The settings of a console: how it takes keys, how it shows what is
/// written to it, and in which encodings.
#[derive(Clone, Copy)]
pub struct Terminal {
    input: u32,
    output: u32,
    input_page: u32,
    output_page: u32,
}

/// UTF-8, as Windows numbers encodings.
const UTF_8: u32 = 65001;

/// Whether the console is the tenant's now: then its keys are read here,
/// one event at a time (`typed`).
static RAW: AtomicBool = AtomicBool::new(false);

/// The settings of the console that standard input and standard output
/// are, if they are one.
pub fn terminal() -> Option<Terminal> {
    let (mut input, mut output) = (0, 0);
    unsafe {
        if GetConsoleMode(standard(super::INPUT), &mut input) == 0
            || GetConsoleMode(standard(super::OUTPUT), &mut output) == 0
        {
            return None;
        }
        Some(Terminal {
            input,
            output,
            input_page: GetConsoleCP(),
            output_page: GetConsoleOutputCP(),
        })
    }
}

impl Terminal {
    /// Take the console's own handling of lines and keys away: every key
    /// comes as it is typed, as the bytes a terminal sends for it, and
    /// what is written is shown as a terminal shows it. Returns whether it
    /// did: a console that knows no such bytes is left as it was.
    pub fn make_raw(&self) -> bool {
        let input = ENABLE_VIRTUAL_TERMINAL_INPUT | ENABLE_WINDOW_INPUT;
        let output = ENABLE_PROCESSED_OUTPUT
            | ENABLE_WRAP_AT_EOL_OUTPUT
            | ENABLE_VIRTUAL_TERMINAL_PROCESSING
            | DISABLE_NEWLINE_AUTO_RETURN;
        let done = unsafe {
            SetConsoleMode(standard(super::INPUT), input) != 0
                && SetConsoleMode(standard(super::OUTPUT), output) != 0
                && SetConsoleCP(UTF_8) != 0
                && SetConsoleOutputCP(UTF_8) != 0
        };
        if done {
            RAW.store(true, Ordering::SeqCst);
        } else {
            self.set();
        }
        done
    }

    /// Give the console these settings. Only calls that may be made
    /// anywhere.
    pub fn set(&self) {
        RAW.store(false, Ordering::SeqCst);
        unsafe {
            SetConsoleMode(standard(super::INPUT), self.input);
            SetConsoleMode(standard(super::OUTPUT), self.output);
            SetConsoleCP(self.input_page);
            SetConsoleOutputCP(self.output_page);
        }
    }
}

/// The rows and columns of the console's window; 0 for what it does not
/// know.
pub fn terminal_size() -> (u16, u16) {
    let mut is: CONSOLE_SCREEN_BUFFER_INFO = unsafe { core::mem::zeroed() };
    if unsafe { GetConsoleScreenBufferInfo(standard(super::OUTPUT), &mut is) } == 0 {
        return (0, 0);
    }
    let window = is.srWindow;
    (
        (window.Bottom - window.Top + 1).max(0) as u16,
        (window.Right - window.Left + 1).max(0) as u16,
    )
}

/// What was typed at the tenant's console and is not read yet, as UTF-8,
/// and the first half of a letter that takes two of Windows's 16 bits.
static TYPED: Mutex<(Vec<u8>, u16)> = Mutex::new((Vec::new(), 0));

/// Take what happened at the tenant's console since this was last
/// called: the keys go to `TYPED`, and a new size of the window is a
/// signal. With `wait`, wait until something is there. A console tells
/// more than keys, and a read of its bytes would wait for a key after
/// something else has happened: so each thing that happened is taken by
/// itself.
fn typed(wait: bool) {
    let console = standard(super::INPUT);
    let mut typed = TYPED.lock().unwrap_or_else(|e| e.into_inner());
    loop {
        let mut there = 0;
        if unsafe { GetNumberOfConsoleInputEvents(console, &mut there) } == 0 {
            return;
        }
        if there == 0 {
            if !wait || !typed.0.is_empty() {
                return;
            }
            unsafe { WaitForSingleObject(console, u32::MAX) };
        }
        let mut events: [INPUT_RECORD; 64] = unsafe { core::mem::zeroed() };
        let mut count = 0;
        if unsafe { ReadConsoleInputW(console, events.as_mut_ptr(), 64, &mut count) } == 0 {
            return;
        }
        for event in &events[..count as usize] {
            if event.EventType as u32 == WINDOW_BUFFER_SIZE_EVENT {
                if let Some(f) = ON_SIGNAL.get() {
                    f(SIZE_CHANGED);
                }
                continue;
            }
            if event.EventType as u32 != KEY_EVENT {
                continue;
            }
            let key = unsafe { event.Event.KeyEvent };
            let unit = unsafe { key.uChar.UnicodeChar };
            // A key that went down, or a letter that was put together
            // from several keys and comes when the last is let go.
            if unit == 0 || (key.bKeyDown == 0 && key.wVirtualKeyCode != 0x12) {
                continue;
            }
            let letter = match (typed.1, unit) {
                (0xD800..=0xDBFF, 0xDC00..=0xDFFF) => {
                    let both = [typed.1, unit];
                    typed.1 = 0;
                    char::decode_utf16(both).next().and_then(Result::ok)
                }
                (_, 0xD800..=0xDBFF) => {
                    typed.1 = unit;
                    None
                }
                _ => char::from_u32(unit as u32),
            };
            if let Some(letter) = letter {
                let mut bytes = [0u8; 4];
                let bytes = letter.encode_utf8(&mut bytes).as_bytes();
                for _ in 0..key.wRepeatCount.max(1) {
                    typed.0.extend(bytes);
                }
            }
        }
    }
}

/// Take up to `bytes.len()` bytes of what was typed at the tenant's
/// console, after waiting until something was.
fn read_typed(bytes: &mut [u8]) -> usize {
    typed(true);
    let mut typed = TYPED.lock().unwrap_or_else(|e| e.into_inner());
    let n = bytes.len().min(typed.0.len());
    bytes[..n].copy_from_slice(&typed.0[..n]);
    typed.0.drain(..n);
    n
}

/// The signals that are passed on to a tenant, by Linux's numbers, which
/// the tenant knows. Windows has no signals. What it has is what the
/// console tells every program at it: that the interrupt key was pressed,
/// or the break key, that the console's window was closed, or that the
/// user logs off or the machine shuts down. They count as an interrupt, a
/// request to end, and the terminal hanging up.
const HANG_UP: i32 = 1;
const INTERRUPT: i32 = 2;
const TERMINATE: i32 = 15;
pub const SIZE_CHANGED: i32 = 28;

static ON_SIGNAL: std::sync::OnceLock<extern "C" fn(i32)> = std::sync::OnceLock::new();

/// Windows calls this on a thread of its own when the console has
/// something to say.
unsafe extern "system" fn console_said(what: u32) -> BOOL {
    let signal = match what {
        CTRL_C_EVENT => INTERRUPT,
        CTRL_BREAK_EVENT => TERMINATE,
        CTRL_CLOSE_EVENT => HANG_UP,
        _ => TERMINATE,
    };
    if let Some(f) = ON_SIGNAL.get() {
        f(signal);
    }
    // After the two keys `keep` goes on. After the others Windows ends
    // it when this returns, or five seconds later: the tenant gets most
    // of them to end by itself.
    if what != CTRL_C_EVENT && what != CTRL_BREAK_EVENT {
        sleep(4_500_000_000);
    }
    1
}

/// From now on `f` is called with a signal's number for what the console
/// says to this process, on a thread of its own, while the others go on.
pub fn on_signals(f: extern "C" fn(i32)) {
    if ON_SIGNAL.set(f).is_ok() {
        unsafe { SetConsoleCtrlHandler(Some(console_said), 1) };
    }
}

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
/// connection to one: the way in for commands (`control`).
pub struct LocalListener(SOCKET);
pub struct LocalStream(Owned);

/// Have the socket `socket` wait in its calls, or not.
fn waits(socket: SOCKET, not: bool) -> std::io::Result<()> {
    let mut not = not as u32;
    if unsafe { ioctlsocket(socket, FIONBIO, &mut not) } == 0 {
        Ok(())
    } else {
        Err(std::io::Error::from_raw_os_error(socket_failed()))
    }
}

impl LocalListener {
    pub(super) fn of(socket: SOCKET) -> LocalListener {
        LocalListener(socket)
    }

    pub fn set_nonblocking(&self, nonblocking: bool) -> std::io::Result<()> {
        waits(self.0, nonblocking)
    }
}

impl LocalStream {
    /// `None`, and the socket closed, if it cannot be prepared.
    pub(super) fn of(socket: SOCKET) -> Option<LocalStream> {
        Owned::of(socket).map(LocalStream)
    }

    pub fn set_nonblocking(&self, nonblocking: bool) -> std::io::Result<()> {
        waits(
            socket_or(self.0.raw).map_err(std::io::Error::from_raw_os_error)?,
            nonblocking,
        )
    }
}

impl std::io::Read for LocalStream {
    fn read(&mut self, bytes: &mut [u8]) -> std::io::Result<usize> {
        receive(self.0.raw, bytes).map_err(std::io::Error::from_raw_os_error)
    }
}

impl std::io::Write for LocalStream {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        send(self.0.raw, bytes).map_err(std::io::Error::from_raw_os_error)
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// The descriptor of a socket of this machine alone that takes
/// connections.
pub fn local_listener(listener: LocalListener) -> Owned {
    Owned::of(listener.0).unwrap_or(Owned { raw: super::NONE })
}

pub fn local_raw(stream: &LocalStream) -> Raw {
    stream.0.raw
}

/// A local connection as a socket for a tenant, which never waits.
/// `None` if it cannot be made so.
pub fn local_stream(stream: LocalStream) -> Option<Owned> {
    stream.set_nonblocking(true).ok()?;
    Some(stream.0)
}

/// The servers this machine asks for names, as Windows lists them: those
/// with an address of the Internet protocol, version 4.
pub fn name_servers() -> Vec<std::net::Ipv4Addr> {
    // Asked twice: for how much room the answer takes, and for the
    // answer.
    let mut size = 0u32;
    unsafe { GetNetworkParams(null_mut(), &mut size) };
    let mut room = vec![0u64; (size as usize).div_ceil(8).max(1)];
    let said: *mut FIXED_INFO_W2KSP1 = room.as_mut_ptr().cast();
    if size == 0 || unsafe { GetNetworkParams(said, &mut size) } != 0 {
        return Vec::new();
    }
    let mut servers = Vec::new();
    let mut at: *const IP_ADDR_STRING = unsafe { &raw const (*said).DnsServerList };
    while !at.is_null() {
        let text = unsafe { &(*at).IpAddress.String };
        let text: Vec<u8> = text
            .iter()
            .map(|&b| b as u8)
            .take_while(|&b| b != 0)
            .collect();
        if let Some(address) = core::str::from_utf8(&text)
            .ok()
            .and_then(|t| t.parse().ok())
        {
            servers.push(address);
        }
        at = unsafe { (*at).Next };
    }
    servers
}

/* Files and directories, each reached from an open directory by one name */

// Linux asks things of files that NTFS answers in a way of its own, or
// not at all. What is done here is what the Windows Subsystem for Linux
// does, so that the two agree about a directory:
//
// * Permission bits. NTFS has none. They are kept with the file, in its
//   extended attribute `$LXMOD`, and a file that has none counts as one
//   that everyone may read and run, and write unless Windows says it is
//   read-only.
// * Symbolic links. Windows lets only some users make its own. A link is
//   a file with a reparse point of the kind `LX_SYMLINK`, which says what
//   the link says. Windows itself does not follow such a link, and
//   neither does `keep`: a link is never opened.
// * Names. Windows takes two names that differ in case only for one,
//   unless the directory is marked otherwise: a tenant's directory, and
//   every directory in it that is opened, has to be marked so. A name is
//   UTF-8. The characters that Windows gives a meaning of its own in a
//   name (`\ : * ? " < > |` and the control characters), and a dot or a
//   space at its end, are refused.

/// The error for a link where something else was to be opened, for a
/// name that Windows does not take, and for what a link cannot do.
const LINK_IN_THE_WAY: i32 = ERROR_STOPPED_ON_SYMLINK as i32;
const NO_NAME: i32 = ERROR_INVALID_NAME as i32;
const NOT_DONE_HERE: i32 = ERROR_NOT_SUPPORTED as i32;
/// The error for a directory where a file was asked for. Windows's own
/// number for it is the one for what is not permitted, which says less.
const IS_A_DIRECTORY: i32 = ERROR_DIRECTORY_NOT_SUPPORTED as i32;

/// The system's errors that the shared code tells apart.
pub const EXISTS: i32 = ERROR_ALREADY_EXISTS as i32;
pub const NOT_A_DIRECTORY: i32 = ERROR_DIRECTORY as i32;
/// What the system says of a directory that is to be removed as a file.
pub const REMOVING_A_DIRECTORY: i32 = IS_A_DIRECTORY;

/// The kind of reparse point that a link is.
const LINK_KIND: u32 = IO_REPARSE_TAG_LX_SYMLINK as u32;
/// For a new name: also in the place of a file that Windows has as
/// read-only.
const FILE_RENAME_FLAG_IGNORE_READONLY_ATTRIBUTE: u32 = 0x40;

/// The kinds of file in the permission bits, as Linux has them.
const KIND_FILE: u32 = 0o100000;
const KIND_DIRECTORY: u32 = 0o040000;
const KIND_LINK: u32 = 0o120000;

/// What `keep` asks to do with a directory it opens, and with a file,
/// beside reading it and writing it.
const WITH_A_DIRECTORY: u32 = FILE_LIST_DIRECTORY
    | FILE_TRAVERSE
    | FILE_ADD_FILE
    | FILE_ADD_SUBDIRECTORY
    | FILE_DELETE_CHILD
    | FILE_READ_ATTRIBUTES
    | FILE_WRITE_ATTRIBUTES
    | FILE_READ_EA
    | FILE_WRITE_EA;
const WITH_A_FILE: u32 =
    FILE_READ_DATA | FILE_READ_ATTRIBUTES | FILE_WRITE_ATTRIBUTES | FILE_READ_EA | FILE_WRITE_EA;
const TO_LOOK: u32 = FILE_READ_ATTRIBUTES | FILE_READ_EA;

/// The system's error for the status `status` of one of its inner calls.
fn error_of(status: NTSTATUS) -> i32 {
    if status == STATUS_FILE_IS_A_DIRECTORY {
        IS_A_DIRECTORY
    } else {
        unsafe { RtlNtStatusToDosError(status) as i32 }
    }
}

/// The file that `raw` is the number of, or the error for a number that
/// is none.
fn file_or(raw: Raw) -> Result<HANDLE, i32> {
    match open_of(raw) {
        Some(Open::File(handle)) => Ok(handle as HANDLE),
        _ => Err(ERROR_INVALID_HANDLE as i32),
    }
}

/// A handle of the system that is closed when this is dropped.
struct Held(HANDLE);

impl Drop for Held {
    fn drop(&mut self) {
        unsafe { CloseHandle(self.0) };
    }
}

/// `name` as Windows takes a name: in UTF-16, and one that is refused if
/// Windows gives it a meaning of its own.
fn wide(name: &core::ffi::CStr) -> Result<Vec<u16>, i32> {
    let text = name.to_str().map_err(|_| NO_NAME)?;
    let refused = |c: char| c < ' ' || "\\/:*?\"<>|".contains(c);
    if text.is_empty() || text.chars().any(refused) || text.ends_with(['.', ' ']) {
        return Err(NO_NAME);
    }
    Ok(text.encode_utf16().collect())
}

/// Open what has the name `name`, in UTF-16, from the open `root`: a
/// name in a directory, or a stream of a file. Never through a link of
/// any kind: the link itself is opened. Whether it was made by this call.
fn open_from(
    root: HANDLE,
    name: &[u16],
    access: u32,
    disposition: u32,
    options: u32,
) -> Result<(Held, bool), i32> {
    let name = UNICODE_STRING {
        Length: (name.len() * 2) as u16,
        MaximumLength: (name.len() * 2) as u16,
        Buffer: name.as_ptr().cast_mut(),
    };
    let what = OBJECT_ATTRIBUTES {
        Length: core::mem::size_of::<OBJECT_ATTRIBUTES>() as u32,
        RootDirectory: root,
        ObjectName: &name,
        // Names as they are written: case counts.
        Attributes: 0,
        SecurityDescriptor: null(),
        SecurityQualityOfService: null(),
    };
    let mut handle: HANDLE = null_mut();
    let mut done: IO_STATUS_BLOCK = unsafe { core::mem::zeroed() };
    let status = unsafe {
        NtCreateFile(
            &mut handle,
            access | SYNCHRONIZE,
            &what,
            &mut done,
            null(),
            FILE_ATTRIBUTE_NORMAL,
            FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
            disposition,
            options | FILE_OPEN_REPARSE_POINT | FILE_SYNCHRONOUS_IO_NONALERT,
            null(),
            0,
        )
    };
    if status < 0 {
        Err(error_of(status))
    } else {
        Ok((Held(handle), done.Information == FILE_CREATED as usize))
    }
}

/// Open what has the name `name` in the directory `dir`.
fn open_name(
    dir: Raw,
    name: &core::ffi::CStr,
    access: u32,
    disposition: u32,
    options: u32,
) -> Result<(Held, bool), i32> {
    open_from(file_or(dir)?, &wide(name)?, access, disposition, options)
}

/// The attributes of the open `handle`, and what kind of reparse point it
/// is if it is one.
fn attributes(handle: HANDLE) -> Result<FILE_ATTRIBUTE_TAG_INFO, i32> {
    let mut is: FILE_ATTRIBUTE_TAG_INFO = unsafe { core::mem::zeroed() };
    let size = core::mem::size_of::<FILE_ATTRIBUTE_TAG_INFO>() as u32;
    let asked = unsafe {
        GetFileInformationByHandleEx(handle, FileAttributeTagInfo, (&raw mut is).cast(), size)
    };
    if asked == 0 {
        Err(last_error())
    } else {
        Ok(is)
    }
}

/// Is the open `handle` a reparse point: a link of some kind, or something
/// else that stands for what it is not?
fn is_link(handle: HANDLE) -> Result<bool, i32> {
    Ok(attributes(handle)?.FileAttributes & FILE_ATTRIBUTE_REPARSE_POINT != 0)
}

/// The name of the extended attribute with the permission bits, with the
/// zero byte behind it.
const BITS: &[u8; 7] = b"$LXMOD\0";

/// The permission bits that are kept with the open `handle`, with the
/// kind of file in them, if there are any.
fn kept_bits(handle: HANDLE) -> Option<u32> {
    // What is asked for: no next entry, the length of the name, the name.
    let mut asked = [0u32; 3];
    let mut got = [0u32; 8];
    let mut done: IO_STATUS_BLOCK = unsafe { core::mem::zeroed() };
    let status = unsafe {
        let at = asked.as_mut_ptr().cast::<u8>();
        *at.add(4) = (BITS.len() - 1) as u8;
        core::ptr::copy_nonoverlapping(BITS.as_ptr(), at.add(5), BITS.len());
        NtQueryEaFile(
            handle,
            &mut done,
            got.as_mut_ptr().cast(),
            core::mem::size_of_val(&got) as u32,
            false,
            asked.as_ptr().cast(),
            core::mem::size_of_val(&asked) as u32,
            null(),
            true,
        )
    };
    if status < 0 {
        return None;
    }
    // What comes back: no next entry, flags, the length of the name, the
    // length of the value, the name, the value.
    let bytes: [u8; 32] = unsafe { core::mem::transmute(got) };
    let value = u16::from_le_bytes([bytes[6], bytes[7]]) as usize;
    let at = 8 + bytes[5] as usize + 1;
    (value == 4 && at + 4 <= bytes.len())
        .then(|| u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()))
}

/// Keep the permission bits `bits`, with the kind of file in them, with
/// the open `handle`.
fn keep_bits(handle: HANDLE, bits: u32) -> Result<(), i32> {
    let mut set = [0u32; 5];
    let mut done: IO_STATUS_BLOCK = unsafe { core::mem::zeroed() };
    let status = unsafe {
        let at = set.as_mut_ptr().cast::<u8>();
        *at.add(5) = (BITS.len() - 1) as u8;
        *at.add(6) = 4;
        core::ptr::copy_nonoverlapping(BITS.as_ptr(), at.add(8), BITS.len());
        core::ptr::copy_nonoverlapping(bits.to_le_bytes().as_ptr(), at.add(8 + BITS.len()), 4);
        NtSetEaFile(
            handle,
            &mut done,
            set.as_ptr().cast(),
            8 + BITS.len() as u32 + 4,
        )
    };
    if status < 0 {
        Err(error_of(status))
    } else {
        Ok(())
    }
}

/// The permission bits of the open `handle`, with the kind of file in
/// them: those kept with it, or those of a file that has none.
fn bits(handle: HANDLE, attributes: u32) -> u32 {
    let kind = if attributes & FILE_ATTRIBUTE_DIRECTORY != 0 {
        KIND_DIRECTORY
    } else {
        KIND_FILE
    };
    kept_bits(handle).unwrap_or(if attributes & FILE_ATTRIBUTE_READONLY != 0 {
        kind | 0o555
    } else {
        kind | 0o755
    })
}

/// Does the open directory `handle` tell names apart that differ in case
/// only?
fn tells_case(handle: HANDLE) -> bool {
    let mut is = FILE_CASE_SENSITIVE_INFORMATION { Flags: 0 };
    let mut done: IO_STATUS_BLOCK = unsafe { core::mem::zeroed() };
    let size = core::mem::size_of::<FILE_CASE_SENSITIVE_INFORMATION>() as u32;
    let status = unsafe {
        NtQueryInformationFile(
            handle,
            &mut done,
            (&raw mut is).cast(),
            size,
            FileCaseSensitiveInformation,
        )
    };
    status >= 0 && is.Flags & FILE_CS_FLAG_CASE_SENSITIVE_DIR != 0
}

/// What the link that the open `handle` is says, if it is one of the
/// kind that is made here.
fn link_says(handle: HANDLE) -> Result<Vec<u8>, i32> {
    // The kind, the length of what follows the first eight bytes, and
    // then, for this kind, a version and the text.
    let mut point = vec![0u32; 4096];
    let mut size = 0;
    let asked = unsafe {
        DeviceIoControl(
            handle,
            FSCTL_GET_REPARSE_POINT,
            null(),
            0,
            point.as_mut_ptr().cast(),
            (point.len() * 4) as u32,
            &mut size,
            null_mut(),
        )
    };
    if asked == 0 {
        return Err(last_error());
    }
    let length = (point[1] & 0xFFFF) as usize;
    if point[0] != LINK_KIND || length < 4 || 8 + length > size as usize {
        return Err(ERROR_NOT_A_REPARSE_POINT as i32);
    }
    let bytes = unsafe { core::slice::from_raw_parts(point.as_ptr().cast::<u8>(), 8 + length) };
    Ok(bytes[12..].to_vec())
}

/// The directory at `path`, open, to be a tenant's ([`opened`]). It has
/// to tell names apart that differ in case only: Linux does, and one name
/// of a tenant must not be another name of the same file.
pub fn open_directory(path: &std::path::Path) -> std::io::Result<std::fs::File> {
    use std::os::windows::fs::OpenOptionsExt;
    use std::os::windows::io::AsRawHandle;
    let open = std::fs::OpenOptions::new()
        .access_mode(WITH_A_DIRECTORY | SYNCHRONIZE)
        .share_mode(FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE)
        .custom_flags(FILE_FLAG_BACKUP_SEMANTICS)
        .open(path)?;
    if open.metadata()?.is_dir() && !tells_case(open.as_raw_handle()) {
        return Err(std::io::Error::other(format!(
            "names that differ in case only are one name in it, and are two for a container \
             (`fsutil.exe file setCaseSensitiveInfo \"{}\" enable` changes that)",
            path.display()
        )));
    }
    Ok(open)
}

/// The file at `path`, open, to be a tenant's ([`opened`]): to read, and
/// to write unless it is given to read only. Opened as the files in a
/// tenant's directory are ([`open_at`]).
pub fn open_file(path: &std::path::Path, read_only: bool) -> std::io::Result<std::fs::File> {
    use std::os::windows::fs::OpenOptionsExt;
    let to_write = if read_only {
        0
    } else {
        FILE_WRITE_DATA | FILE_APPEND_DATA
    };
    std::fs::OpenOptions::new()
        .access_mode(WITH_A_FILE | to_write | SYNCHRONIZE)
        .share_mode(FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE)
        .open(path)
}

/// Make the new, empty directory at `path` tell names apart that differ
/// in case only, as a container expects and as [`open_directory`] asks.
pub fn tell_case_apart(path: &std::path::Path) -> std::io::Result<()> {
    use std::os::windows::fs::OpenOptionsExt;
    use std::os::windows::io::AsRawHandle;
    let open = std::fs::OpenOptions::new()
        .access_mode(WITH_A_DIRECTORY | SYNCHRONIZE)
        .share_mode(FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE)
        .custom_flags(FILE_FLAG_BACKUP_SEMANTICS)
        .open(path)?;
    let handle = open.as_raw_handle();
    if tells_case(handle) {
        return Ok(());
    }
    let tell = FILE_CASE_SENSITIVE_INFORMATION {
        Flags: FILE_CS_FLAG_CASE_SENSITIVE_DIR,
    };
    let mut done: IO_STATUS_BLOCK = unsafe { core::mem::zeroed() };
    let size = core::mem::size_of::<FILE_CASE_SENSITIVE_INFORMATION>() as u32;
    let status = unsafe {
        NtSetInformationFile(
            handle,
            &mut done,
            (&raw const tell).cast(),
            size,
            FileCaseSensitiveInformation,
        )
    };
    if status < 0 || !tells_case(handle) {
        return Err(std::io::Error::other(
            "this Windows does not let a directory tell names apart that differ in case only",
        ));
    }
    Ok(())
}

/// The descriptor of an open directory or file.
pub fn opened(file: std::fs::File) -> Owned {
    use std::os::windows::io::IntoRawHandle;
    Owned::keep(Open::File(file.into_raw_handle() as usize))
}

/// The system's time `time`, which counts tenths of microseconds from the
/// start of 1601, in nanoseconds since the start of 1970, and back.
const TO_1970: u64 = 11_644_473_600 * 10_000_000;

/// What the open `handle` is: [`super::FILE`], [`super::DIRECTORY`],
/// [`super::LINK`], or 0 for anything else; its size; its permission
/// bits; when it was last changed, in nanoseconds since 1970; the number
/// the system knows it by; and how many names it has.
fn what(handle: HANDLE) -> Result<[u64; 6], i32> {
    let mut is: BY_HANDLE_FILE_INFORMATION = unsafe { core::mem::zeroed() };
    if unsafe { GetFileInformationByHandle(handle, &mut is) } == 0 {
        return Err(last_error());
    }
    let size = (is.nFileSizeHigh as u64) << 32 | is.nFileSizeLow as u64;
    let (kind, size, mode) = if is.dwFileAttributes & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
        match link_says(handle) {
            Ok(says) => (super::LINK, says.len() as u64, 0o777),
            Err(_) => (0, 0, 0),
        }
    } else if is.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY != 0 {
        (
            super::DIRECTORY,
            0,
            bits(handle, is.dwFileAttributes) & 0o777,
        )
    } else {
        (super::FILE, size, bits(handle, is.dwFileAttributes) & 0o777)
    };
    let changed = (nanoseconds(&is.ftLastWriteTime) / 100).saturating_sub(TO_1970) * 100;
    Ok([
        kind,
        size,
        mode as u64,
        changed,
        (is.nFileIndexHigh as u64) << 32 | is.nFileIndexLow as u64,
        is.nNumberOfLinks as u64,
    ])
}

/// What the open `raw` is: six numbers, see [`what`].
pub fn stat(raw: Raw) -> Result<[u64; 6], i32> {
    what(file_or(raw)?)
}

/// What has the name `name` in the directory `dir` is. A symbolic link
/// is itself: it is not followed.
pub fn stat_at(dir: Raw, name: &core::ffi::CStr) -> Result<[u64; 6], i32> {
    what(open_name(dir, name, TO_LOOK, FILE_OPEN, 0)?.0.0)
}

/// Take away what the open `handle` is the name of, at once, also while
/// it is open elsewhere.
fn take_away(handle: HANDLE) -> Result<(), i32> {
    let how = FILE_DISPOSITION_INFO_EX {
        Flags: FILE_DISPOSITION_FLAG_DELETE
            | FILE_DISPOSITION_FLAG_POSIX_SEMANTICS
            | FILE_DISPOSITION_FLAG_IGNORE_READONLY_ATTRIBUTE,
    };
    let size = core::mem::size_of::<FILE_DISPOSITION_INFO_EX>() as u32;
    done(unsafe {
        SetFileInformationByHandle(handle, FileDispositionInfoEx, (&raw const how).cast(), size)
    })
}

fn done(result: i32) -> Result<(), i32> {
    if result != 0 {
        Ok(())
    } else {
        Err(last_error())
    }
}

/// Make the directory `name` in the directory `dir`, with the permission
/// bits `mode`. It tells names apart that differ in case only, as the
/// directory it is in does; if it cannot be made to, it is not made.
pub fn make_directory_at(dir: Raw, name: &core::ffi::CStr, mode: u32) -> Result<(), i32> {
    let (made, _) = open_name(
        dir,
        name,
        WITH_A_DIRECTORY | DELETE,
        FILE_CREATE,
        FILE_DIRECTORY_FILE,
    )?;
    if !tells_case(made.0) {
        let tell = FILE_CASE_SENSITIVE_INFORMATION {
            Flags: FILE_CS_FLAG_CASE_SENSITIVE_DIR,
        };
        let mut done: IO_STATUS_BLOCK = unsafe { core::mem::zeroed() };
        let size = core::mem::size_of::<FILE_CASE_SENSITIVE_INFORMATION>() as u32;
        let status = unsafe {
            NtSetInformationFile(
                made.0,
                &mut done,
                (&raw const tell).cast(),
                size,
                FileCaseSensitiveInformation,
            )
        };
        if status < 0 || !tells_case(made.0) {
            let _ = take_away(made.0);
            return Err(NOT_DONE_HERE);
        }
    }
    keep_bits(made.0, KIND_DIRECTORY | (mode & 0o777))
}

/// Open what has the name `name` in the directory `dir`. Never through a
/// symbolic link, and without waiting for anything.
pub fn open_at(dir: Raw, name: &core::ffi::CStr, how: &How) -> Result<Owned, i32> {
    let (access, options) = if how.directory {
        (WITH_A_DIRECTORY, FILE_DIRECTORY_FILE)
    } else if how.write {
        (
            WITH_A_FILE | FILE_WRITE_DATA | FILE_APPEND_DATA,
            FILE_NON_DIRECTORY_FILE,
        )
    } else {
        (WITH_A_FILE, FILE_NON_DIRECTORY_FILE)
    };
    let disposition = if how.directory || !how.create {
        FILE_OPEN
    } else if how.exclusive {
        FILE_CREATE
    } else {
        FILE_OPEN_IF
    };
    let (open, made) = open_name(dir, name, access, disposition, options)?;
    if is_link(open.0)? {
        return Err(LINK_IN_THE_WAY);
    }
    if made {
        keep_bits(open.0, KIND_FILE | (how.mode & 0o777))?;
    }
    if how.directory && !tells_case(open.0) {
        return Err(NOT_DONE_HERE);
    }
    let handle = open.0 as usize;
    core::mem::forget(open);
    Ok(Owned::keep(Open::File(handle)))
}

/// Where in a file a call reads or writes.
fn place(offset: i64) -> OVERLAPPED {
    let mut at: OVERLAPPED = unsafe { core::mem::zeroed() };
    at.Anonymous.Anonymous.Offset = offset as u32;
    at.Anonymous.Anonymous.OffsetHigh = (offset >> 32) as u32;
    at
}

/// Copy bytes of the file `raw`, from its byte `offset` on, into `bytes`.
pub fn read_at(raw: Raw, bytes: &mut [u8], offset: i64) -> Result<usize, i32> {
    let (mut read, mut at) = (0, place(offset));
    let len = bytes.len().min(u32::MAX as usize) as u32;
    if unsafe { ReadFile(file_or(raw)?, bytes.as_mut_ptr(), len, &mut read, &mut at) } == 0 {
        return match last_error() as u32 {
            ERROR_HANDLE_EOF => Ok(0),
            // A directory is not read so.
            ERROR_INVALID_FUNCTION => Err(IS_A_DIRECTORY),
            error => Err(error as i32),
        };
    }
    Ok(read as usize)
}

/// What Windows says of a file that was not opened to be written is that
/// it is not permitted: here it is a handle that is none for this.
fn not_to_write(error: i32) -> i32 {
    if error == ERROR_ACCESS_DENIED as i32 {
        ERROR_INVALID_HANDLE as i32
    } else {
        error
    }
}

/// Copy `bytes` into the file `raw`, from its byte `offset` on.
pub fn write_at(raw: Raw, bytes: &[u8], offset: i64) -> Result<usize, i32> {
    let (mut written, mut at) = (0, place(offset));
    let len = bytes.len().min(u32::MAX as usize) as u32;
    if unsafe { WriteFile(file_or(raw)?, bytes.as_ptr(), len, &mut written, &mut at) } == 0 {
        return Err(not_to_write(last_error()));
    }
    Ok(written as usize)
}

/// Make the file `raw` `size` bytes long.
pub fn truncate(raw: Raw, size: i64) -> Result<(), i32> {
    let end = FILE_END_OF_FILE_INFO { EndOfFile: size };
    let len = core::mem::size_of::<FILE_END_OF_FILE_INFO>() as u32;
    done(unsafe {
        SetFileInformationByHandle(
            file_or(raw)?,
            FileEndOfFileInfo,
            (&raw const end).cast(),
            len,
        )
    })
    .map_err(not_to_write)
}

/// Have the system write the file `raw` to where it keeps files. Of a
/// file that was not opened to be written there is nothing to write.
pub fn sync(raw: Raw) -> Result<(), i32> {
    match done(unsafe { FlushFileBuffers(file_or(raw)?) }) {
        Err(error) if error == ERROR_ACCESS_DENIED as i32 => Ok(()),
        other => other,
    }
}

/// The names in the directory `dir`, from its start, but for `.` and
/// `..`: `each` is called with a name, what it is ([`super::FILE`],
/// [`super::DIRECTORY`], [`super::LINK`], or 0 for anything else) and the
/// number the system knows it by, until it returns `false`. A name that
/// is no text is left out: no call could name it.
pub fn list(dir: Raw, each: &mut dyn FnMut(&[u8], u64, u64) -> bool) -> Result<(), i32> {
    let dir = file_or(dir)?;
    let mut names = vec![0u64; 8192];
    let size = (names.len() * 8) as u32;
    let mut class = FileIdBothDirectoryRestartInfo;
    loop {
        if unsafe { GetFileInformationByHandleEx(dir, class, names.as_mut_ptr().cast(), size) } == 0
        {
            return match last_error() as u32 {
                ERROR_NO_MORE_FILES => Ok(()),
                error => Err(error as i32),
            };
        }
        class = FileIdBothDirectoryInfo;
        let mut at = names.as_ptr().cast::<u8>();
        loop {
            let entry = unsafe { &*at.cast::<FILE_ID_BOTH_DIR_INFO>() };
            let name = unsafe {
                core::slice::from_raw_parts(
                    at.add(core::mem::offset_of!(FILE_ID_BOTH_DIR_INFO, FileName))
                        .cast::<u16>(),
                    entry.FileNameLength as usize / 2,
                )
            };
            // Of a reparse point, the field for the size of the extended
            // attributes says which kind it is.
            let kind = if entry.FileAttributes & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
                if entry.EaSize == LINK_KIND {
                    super::LINK
                } else {
                    0
                }
            } else if entry.FileAttributes & FILE_ATTRIBUTE_DIRECTORY != 0 {
                super::DIRECTORY
            } else {
                super::FILE
            };
            if let Ok(name) = String::from_utf16(name)
                && name != "."
                && name != ".."
                && !each(name.as_bytes(), kind, entry.FileId as u64)
            {
                return Ok(());
            }
            if entry.NextEntryOffset == 0 {
                break;
            }
            at = unsafe { at.add(entry.NextEntryOffset as usize) };
        }
    }
}

/// Remove what has the name `name` from the directory `dir`: a file or
/// a link, or with `directory` an empty directory.
pub fn remove_at(dir: Raw, name: &core::ffi::CStr, directory: bool) -> Result<(), i32> {
    let options = if directory {
        FILE_DIRECTORY_FILE
    } else {
        FILE_NON_DIRECTORY_FILE
    };
    take_away(open_name(dir, name, DELETE, FILE_OPEN, options)?.0.0)
}

/// Give what has the name `from` in the directory `dir` the name `to` in
/// the directory `into`. The name itself gets the new name, link or not,
/// and what has the new name already is replaced.
pub fn rename_at(
    dir: Raw,
    from: &core::ffi::CStr,
    into: Raw,
    to: &core::ffi::CStr,
) -> Result<(), i32> {
    let (into, to) = (file_or(into)?, wide(to)?);
    let (moved, _) = open_name(dir, from, DELETE, FILE_OPEN, 0)?;
    // How to rename, the directory of the new name, the length of the new
    // name in bytes, and the name.
    let name = core::mem::offset_of!(FILE_RENAME_INFO, FileName);
    let size = name + to.len() * 2 + 2;
    let mut how = vec![0u64; size.div_ceil(8)];
    unsafe {
        let at = how.as_mut_ptr().cast::<FILE_RENAME_INFO>();
        (*at).Anonymous.Flags = FILE_RENAME_FLAG_REPLACE_IF_EXISTS
            | FILE_RENAME_FLAG_POSIX_SEMANTICS
            | FILE_RENAME_FLAG_IGNORE_READONLY_ATTRIBUTE;
        (*at).RootDirectory = into;
        (*at).FileNameLength = (to.len() * 2) as u32;
        core::ptr::copy_nonoverlapping(to.as_ptr(), at.cast::<u8>().add(name).cast(), to.len());
    }
    // By the system's inner call: the one above it takes the name for a
    // path of its own kind, not for a name in the directory given.
    let mut said: IO_STATUS_BLOCK = unsafe { core::mem::zeroed() };
    let status = unsafe {
        NtSetInformationFile(
            moved.0,
            &mut said,
            how.as_ptr().cast(),
            // Never less than the whole of it with a name of one
            // letter, which the system refuses as too short.
            (name + to.len() * 2).max(core::mem::size_of::<FILE_RENAME_INFO>()) as u32,
            FileRenameInformationEx,
        )
    };
    if status < 0 {
        Err(error_of(status))
    } else {
        Ok(())
    }
}

/// Copy what the symbolic link `name` in the directory `dir` says into
/// `bytes`. How many bytes. The link is not followed.
pub fn read_link_at(dir: Raw, name: &core::ffi::CStr, bytes: &mut [u8]) -> Result<usize, i32> {
    let says = link_says(open_name(dir, name, TO_LOOK, FILE_OPEN, 0)?.0.0)?;
    let n = says.len().min(bytes.len());
    bytes[..n].copy_from_slice(&says[..n]);
    Ok(n)
}

/// Make the symbolic link `name` in the directory `dir`, which says
/// `says`.
pub fn make_link_at(dir: Raw, name: &core::ffi::CStr, says: &core::ffi::CStr) -> Result<(), i32> {
    let says = says.to_bytes();
    let (link, _) = open_name(
        dir,
        name,
        FILE_WRITE_ATTRIBUTES | FILE_WRITE_EA | TO_LOOK | DELETE,
        FILE_CREATE,
        FILE_NON_DIRECTORY_FILE,
    )?;
    // The kind, the length of what follows the first eight bytes, a
    // version, and the text.
    let mut point = vec![0u32; 3 + says.len().div_ceil(4)];
    point[0] = LINK_KIND;
    point[1] = 4 + says.len() as u32;
    point[2] = 2;
    let made = unsafe {
        core::ptr::copy_nonoverlapping(says.as_ptr(), point.as_mut_ptr().add(3).cast(), says.len());
        let mut size = 0;
        DeviceIoControl(
            link.0,
            FSCTL_SET_REPARSE_POINT,
            point.as_ptr().cast(),
            12 + says.len() as u32,
            null_mut(),
            0,
            &mut size,
            null_mut(),
        )
    };
    let made = done(made).and_then(|()| keep_bits(link.0, KIND_LINK | 0o777));
    if made.is_err() {
        // No file is left where no link could be made.
        let _ = take_away(link.0);
    }
    made
}

/// Set the nine permission bits of the open `handle` to `nine`; the
/// others stay as they are. A link has none of its own, as on Linux.
fn set_bits(handle: HANDLE, nine: u64) -> Result<(), i32> {
    let is = attributes(handle)?;
    if is.FileAttributes & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
        return Err(NOT_DONE_HERE);
    }
    let now = bits(handle, is.FileAttributes);
    keep_bits(handle, (now & !0o777) | (nine & 0o777) as u32)
}

/// Set the nine permission bits of the open `raw` to `nine`; the others
/// stay as they are.
pub fn set_mode(raw: Raw, nine: u64) -> Result<(), i32> {
    set_bits(file_or(raw)?, nine)
}

/// The same for what has the name `name` in the directory `dir`, which
/// is not followed if it is a link: a link has no permission bits of its
/// own, and the call is refused.
pub fn set_mode_at(dir: Raw, name: &core::ffi::CStr, nine: u64) -> Result<(), i32> {
    let access = TO_LOOK | FILE_WRITE_EA;
    set_bits(open_name(dir, name, access, FILE_OPEN, 0)?.0.0, nine)
}

/// Set when the open `handle` was last changed, in nanoseconds since
/// 1970. A time of 0 is one that stays as it is, as is the rest.
fn set_time(handle: HANDLE, ns: u64) -> Result<(), i32> {
    let mut is: FILE_BASIC_INFO = unsafe { core::mem::zeroed() };
    is.LastWriteTime = (ns / 100 + TO_1970) as i64;
    let size = core::mem::size_of::<FILE_BASIC_INFO>() as u32;
    done(unsafe { SetFileInformationByHandle(handle, FileBasicInfo, (&raw const is).cast(), size) })
}

/// Set when the open `raw` was last changed, in nanoseconds since 1970.
pub fn set_changed(raw: Raw, ns: u64) -> Result<(), i32> {
    set_time(file_or(raw)?, ns)
}

/// The same for what has the name `name` in the directory `dir`, which
/// is not followed if it is a link.
pub fn set_changed_at(dir: Raw, name: &core::ffi::CStr, ns: u64) -> Result<(), i32> {
    let access = FILE_WRITE_ATTRIBUTES | TO_LOOK;
    set_time(open_name(dir, name, access, FILE_OPEN, 0)?.0.0, ns)
}

/// Give the open file `raw` Windows's mark for what came from elsewhere,
/// as a browser gives it to what it downloads: a stream of the file with
/// the name `Zone.Identifier`, which says that it is from the Internet.
/// Windows then asks before it runs such a file. What a tenant makes or
/// writes in its directory gets it, since a tenant puts there what it
/// likes and the user may open it. A directory has no such mark, and
/// where the file system keeps none, there is none.
pub fn mark(raw: Raw) {
    let Ok(file) = file_or(raw) else {
        return;
    };
    if !attributes(file).is_ok_and(|is| is.FileAttributes & FILE_ATTRIBUTE_DIRECTORY == 0) {
        return;
    }
    let name: Vec<u16> = ":Zone.Identifier".encode_utf16().collect();
    let options = FILE_NON_DIRECTORY_FILE;
    if let Ok((stream, _)) = open_from(file, &name, FILE_WRITE_DATA, FILE_OVERWRITE_IF, options) {
        let says = b"[ZoneTransfer]\r\nZoneId=3\r\n";
        let mut written = 0;
        unsafe {
            WriteFile(
                stream.0,
                says.as_ptr(),
                says.len() as u32,
                &mut written,
                null_mut(),
            )
        };
    }
}
