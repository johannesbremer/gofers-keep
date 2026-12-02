//! What macOS and Linux have in common: the calls that POSIX names, which
//! both systems make in the same way. What each does in its own way is in
//! `macos.rs` and `linux.rs` (`system` here), and this file says where it
//! asks them.

use super::system;
use std::os::fd::AsRawFd;

/* Memory */

/// What can be done with memory of a region.
#[derive(Clone, Copy, PartialEq)]
pub enum Access {
    /// Nothing: every access faults.
    None,
    Read,
    ReadWrite,
}

impl Access {
    fn prot(self) -> i32 {
        match self {
            Access::None => libc::PROT_NONE,
            Access::Read => libc::PROT_READ,
            Access::ReadWrite => libc::PROT_READ | libc::PROT_WRITE,
        }
    }
}

pub(super) fn mmap(addr: u64, len: u64, prot: i32, flags: i32) -> Option<u64> {
    let p = unsafe {
        libc::mmap(
            addr as *mut libc::c_void,
            len as usize,
            prot,
            libc::MAP_PRIVATE | libc::MAP_ANON | flags,
            -1,
            0,
        )
    };
    (p != libc::MAP_FAILED).then_some(p as u64)
}

/// Reserve `len` bytes of address space that nothing can read, write or
/// execute, wherever the system puts them.
pub fn reserve(len: u64) -> Option<u64> {
    mmap(0, len, libc::PROT_NONE, 0)
}

/// Put fresh memory, filled with zeros and never executable, over the
/// `len` bytes at `addr`, which the caller knows to be whole pages of
/// address space that [`reserve`] gave; with [`Access::None`], take what
/// is there away and leave the address space reserved. Returns whether it
/// did. If not, what is at the range is not known.
pub fn map_fresh(addr: u64, len: u64, access: Access) -> bool {
    mmap(addr, len, access.prot(), libc::MAP_FIXED).is_some()
}

/// Code that a thread wrote and that the CPU is not made to see yet: the
/// ranges of byte addresses. The system's `write_code` adds to it, its
/// `code_written` empties it.
pub(super) struct Written {
    ranges: [(u64, u64); WRITTEN_RANGES],
    count: usize,
}

/// How many ranges of written code are noted before they are flushed. A
/// translated block is one range; the jumps of earlier blocks that are
/// pointed at it are one each.
const WRITTEN_RANGES: usize = 64;

impl Written {
    pub(super) const fn new() -> Written {
        Written {
            ranges: [(0, 0); WRITTEN_RANGES],
            count: 0,
        }
    }

    /// Note that the bytes from `addr` up to `end` were written. Returns
    /// whether there is no room for another range: then the ranges have
    /// to be taken before the next is noted.
    pub(super) fn note(&mut self, addr: u64, end: u64) -> bool {
        match self.count.checked_sub(1).map(|i| &mut self.ranges[i]) {
            // Most writes continue the one before.
            Some(last) if last.1 == addr => last.1 = end,
            _ => {
                self.ranges[self.count] = (addr, end);
                self.count += 1;
            }
        }
        self.count == WRITTEN_RANGES
    }

    /// Call `each` with the start and the end of every range that was
    /// noted, and forget them.
    pub(super) fn take(&mut self, mut each: impl FnMut(u64, u64)) {
        for &(lo, hi) in &self.ranges[..self.count] {
            each(lo, hi);
        }
        self.count = 0;
    }
}

/// Memory without an address and without a name: shared memory that only
/// its descriptor leads to. It gets addresses with [`Object::map`], and
/// nothing else reaches it.
pub struct Object {
    fd: i32,
}

impl Object {
    /// A memory object of `size` bytes, filled with zeros. It costs
    /// nothing until pages are touched. Its size is set once.
    pub fn new(size: u64) -> Option<Object> {
        let fd = system::nameless_memory()?;
        if unsafe { libc::ftruncate(fd, size as i64) } != 0 {
            unsafe { libc::close(fd) };
            return None;
        }
        Some(Object { fd })
    }

    /// Put the `len` bytes at `offset` of the object at `addr`, readable,
    /// and writable if `writable` says so, never executable. The caller
    /// knows the range to be whole pages of address space that [`reserve`]
    /// gave, and the offset to be whole pages within the object. The same
    /// bytes can be at other addresses too; a store through one of them
    /// shows at all. Returns whether it did. If not, what is at the range
    /// is not known.
    pub fn map(&self, addr: u64, len: u64, offset: u64, writable: bool) -> bool {
        let access = if writable {
            Access::ReadWrite
        } else {
            Access::Read
        };
        let p = unsafe {
            libc::mmap(
                addr as *mut libc::c_void,
                len as usize,
                access.prot(),
                libc::MAP_SHARED | libc::MAP_FIXED,
                self.fd,
                offset as i64,
            )
        };
        p != libc::MAP_FAILED
    }
}

/* Bytes in and out, time */

/// The number of the system's last error; 5, an error of input and
/// output, if it has none.
pub fn last_error() -> i32 {
    std::io::Error::last_os_error().raw_os_error().unwrap_or(5)
}

/// Write the `len` bytes at `addr` to the output stream `stream` (1 or
/// 2). How many were written, or the system's error.
pub unsafe fn output(stream: u32, addr: u64, len: u64) -> Result<u64, i32> {
    let n = unsafe { libc::write(stream as i32, addr as *const libc::c_void, len as usize) };
    if n < 0 {
        Err(last_error())
    } else {
        Ok(n as u64)
    }
}

/// Copy up to `len` bytes of `file`, from its byte `offset` on, to
/// `addr`. How many were copied, or the system's error.
pub unsafe fn read_file_at(
    file: &std::fs::File,
    addr: u64,
    len: u64,
    offset: i64,
) -> Result<u64, i32> {
    let n = unsafe {
        libc::pread(
            file.as_raw_fd(),
            addr as *mut libc::c_void,
            len as usize,
            offset,
        )
    };
    if n < 0 {
        Err(last_error())
    } else {
        Ok(n as u64)
    }
}

pub(super) fn clock(which: libc::clockid_t) -> u64 {
    let mut t = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    unsafe { libc::clock_gettime(which, &mut t) };
    (t.tv_sec as u64)
        .wrapping_mul(1_000_000_000)
        .wrapping_add(t.tv_nsec as u64)
}

/// The time of day in nanoseconds, counted from the start of 1970.
pub fn time_of_day() -> u64 {
    clock(libc::CLOCK_REALTIME)
}

/// Is there something to read on standard input, or is it at its end?
pub fn input_ready() -> bool {
    let mut p = libc::pollfd {
        fd: 0,
        events: libc::POLLIN,
        revents: 0,
    };
    unsafe { libc::poll(&mut p, 1, 0) > 0 }
}

/// Copy up to `len` bytes of standard input to `addr`. How many were
/// copied, 0 at the end of the input; `None` for an error.
pub unsafe fn input(addr: u64, len: u64) -> Option<u64> {
    let n = unsafe { libc::read(0, addr as *mut libc::c_void, len as usize) };
    (n >= 0).then_some(n as u64)
}

/* Descriptors, and waiting for them */

/// A descriptor of the system: an open file, socket or pipe. The rest of
/// `keep` passes these around and asks nothing of them.
pub type Raw = i32;

/// No descriptor.
pub const NONE: Raw = -1;

/// Standard input, standard output and standard error.
pub const INPUT: Raw = 0;
pub const OUTPUT: Raw = 1;
pub const ERRORS: Raw = 2;

/// What is waited for on a descriptor, and what is the case.
#[derive(Clone, Copy)]
pub struct Waited {
    /// The descriptor. [`NONE`] is not looked at.
    pub raw: Raw,
    /// Wait until there is something to read, or the other end is gone.
    pub readable: bool,
    /// Wait until something can be written.
    pub writable: bool,
    /// Written by [`wait_for`]: there is something to read.
    pub is_readable: bool,
    /// Written by [`wait_for`]: something can be written.
    pub is_writable: bool,
    /// Written by [`wait_for`]: the other end is gone, or the descriptor
    /// is in error or is none.
    pub is_over: bool,
}

impl Waited {
    /// Wait for `raw` to be readable (`readable`) or writable.
    pub fn new(raw: Raw, readable: bool, writable: bool) -> Waited {
        Waited {
            raw,
            readable,
            writable,
            is_readable: false,
            is_writable: false,
            is_over: false,
        }
    }
}

/// Wait until one of `waited` is as it is waited for, or `ms`
/// milliseconds have passed; for ever if `ms` is below 0. A signal ends
/// the wait too. Says of each what is the case. Returns whether the wait
/// came to an end by itself: not if the system refused it.
pub fn wait_for(waited: &mut [Waited], ms: i32) -> bool {
    let mut fds: Vec<libc::pollfd> = waited
        .iter()
        .map(|w| libc::pollfd {
            fd: w.raw,
            events: if w.readable { libc::POLLIN } else { 0 }
                | if w.writable { libc::POLLOUT } else { 0 },
            revents: 0,
        })
        .collect();
    let n = unsafe { libc::poll(fds.as_mut_ptr(), fds.len() as libc::nfds_t, ms) };
    for (w, p) in waited.iter_mut().zip(&fds) {
        let is = if n > 0 { p.revents } else { 0 };
        w.is_readable = is & libc::POLLIN != 0;
        w.is_writable = is & libc::POLLOUT != 0;
        w.is_over = is & (libc::POLLERR | libc::POLLHUP | libc::POLLNVAL) != 0;
    }
    n >= 0
}

/// A pipe whose two ends do not wait and are not passed on to programs
/// that `keep` starts: the end to read from, and the end to write to.
pub fn pipe() -> Option<(Raw, Raw)> {
    let mut ends = [0i32; 2];
    if unsafe { libc::pipe(ends.as_mut_ptr()) } != 0 {
        return None;
    }
    for fd in ends {
        unsafe {
            libc::fcntl(fd, libc::F_SETFL, libc::O_NONBLOCK);
            libc::fcntl(fd, libc::F_SETFD, libc::FD_CLOEXEC);
        }
    }
    Some((ends[0], ends[1]))
}

/// Write `bytes` to `raw`. How many were written, or the system's error.
/// May be called anywhere: in a signal handler and in the allocator too.
pub fn write(raw: Raw, bytes: &[u8]) -> Result<usize, i32> {
    let n = unsafe { libc::write(raw, bytes.as_ptr().cast(), bytes.len()) };
    if n < 0 {
        Err(last_error())
    } else {
        Ok(n as usize)
    }
}

/// Read from `raw` into `bytes`. How many were read, 0 at the end, or the
/// system's error.
pub fn read(raw: Raw, bytes: &mut [u8]) -> Result<usize, i32> {
    let n = unsafe { libc::read(raw, bytes.as_mut_ptr().cast(), bytes.len()) };
    if n < 0 {
        Err(last_error())
    } else {
        Ok(n as usize)
    }
}

/// The system's errors that the shared code tells apart: a call that was
/// interrupted, and one that would have to wait.
pub const INTERRUPTED: i32 = libc::EINTR;
pub const WOULD_WAIT: i32 = libc::EAGAIN;

/// Let `ns` nanoseconds pass. A signal ends the sleep early.
pub fn sleep(ns: u64) {
    let t = libc::timespec {
        tv_sec: (ns / 1_000_000_000) as libc::time_t,
        tv_nsec: (ns % 1_000_000_000) as libc::c_long,
    };
    unsafe { libc::nanosleep(&t, core::ptr::null_mut()) };
}

/* The end of `keep` */

/// End this process at once with `status`, after writing `message` to
/// standard error. None of the calls registered for the end are made.
/// May be called anywhere.
pub fn end(status: i32, message: &[u8]) -> ! {
    unsafe {
        libc::write(2, message.as_ptr().cast(), message.len());
        libc::_exit(status)
    }
}

/// Call `f` when this process ends in the ordinary way.
pub fn at_end(f: extern "C" fn()) {
    unsafe { libc::atexit(f) };
}

/* The terminal */

/// The settings of a terminal.
#[derive(Clone, Copy)]
pub struct Terminal(libc::termios);

/// The settings of the terminal that standard input and standard output
/// are, if they are one.
pub fn terminal() -> Option<Terminal> {
    unsafe {
        if libc::isatty(0) != 1 || libc::isatty(1) != 1 {
            return None;
        }
        let mut settings: libc::termios = core::mem::zeroed();
        (libc::tcgetattr(0, &mut settings) == 0).then_some(Terminal(settings))
    }
}

impl Terminal {
    /// Take the terminal's own handling of lines and keys away: every key
    /// comes as it is typed, and every byte goes to the screen as it is.
    /// Returns whether it did.
    pub fn make_raw(&self) -> bool {
        let mut raw = self.0;
        unsafe {
            libc::cfmakeraw(&mut raw);
            libc::tcsetattr(0, libc::TCSANOW, &raw) == 0
        }
    }

    /// Give the terminal these settings. May be called in a signal
    /// handler.
    pub fn set(&self) {
        unsafe { libc::tcsetattr(0, libc::TCSANOW, &self.0) };
    }
}

/// The rows and columns of the terminal that standard input is; 0 for
/// what it does not know.
pub fn terminal_size() -> (u16, u16) {
    let mut size: libc::winsize = unsafe { core::mem::zeroed() };
    unsafe { libc::ioctl(0, libc::TIOCGWINSZ, &mut size) };
    (size.ws_row, size.ws_col)
}

/* Signals */

/// The signal for a word that is no instruction, as the fault handler
/// reports it.
pub const ILLEGAL_INSTRUCTION: i32 = libc::SIGILL;

/// The signals that are passed on to a tenant, by Linux's numbers, which
/// the tenant knows and which are macOS's too: hang-up, interrupt, quit,
/// terminate, and a change of the terminal's size.
pub const HANG_UP: i32 = libc::SIGHUP;
pub const INTERRUPT: i32 = libc::SIGINT;
pub const QUIT: i32 = libc::SIGQUIT;
pub const TERMINATE: i32 = libc::SIGTERM;
pub const SIZE_CHANGED: i32 = libc::SIGWINCH;

/// From now on `f` is called with the number of each of these signals
/// that comes for this process. `f` runs wherever the signal finds the
/// process, so it makes only calls that may be made anywhere. The error
/// number of the interrupted code is kept for it.
pub fn on_signals(f: extern "C" fn(i32)) {
    unsafe {
        let mut action: libc::sigaction = core::mem::zeroed();
        action.sa_sigaction = f as usize;
        libc::sigemptyset(&mut action.sa_mask);
        for signal in [HANG_UP, INTERRUPT, QUIT, TERMINATE, SIZE_CHANGED] {
            libc::sigaction(signal, &action, core::ptr::null_mut());
        }
    }
}

/// What the interrupted code finds as the error of its last call: read
/// it at the start of a signal handler, and put it back at its end.
pub fn error_now() -> i32 {
    unsafe { *system::error_place() }
}

pub fn set_error_now(error: i32) {
    unsafe { *system::error_place() = error };
}

/* Processor time */

/// A clock that never goes back, in nanoseconds.
pub fn steady() -> u64 {
    clock(libc::CLOCK_MONOTONIC)
}

/// How much processor time this process has used, in nanoseconds.
pub fn processor_time() -> u64 {
    clock(libc::CLOCK_PROCESS_CPUTIME_ID)
}

/// From now on `f` is called each time this process has used `micros`
/// microseconds of processor time, whatever code used it. `f` runs
/// wherever that finds the process, so it makes only calls that may be
/// made anywhere. A call of the system that this interrupts starts again.
pub fn on_processor_time(micros: i32, f: extern "C" fn(i32)) {
    unsafe {
        let mut action: libc::sigaction = core::mem::zeroed();
        action.sa_sigaction = f as usize;
        action.sa_flags = libc::SA_RESTART;
        libc::sigemptyset(&mut action.sa_mask);
        libc::sigaction(libc::SIGPROF, &action, core::ptr::null_mut());
        let every = libc::timeval {
            tv_sec: 0,
            tv_usec: micros as libc::suseconds_t,
        };
        let timer = libc::itimerval {
            it_interval: every,
            it_value: every,
        };
        libc::setitimer(libc::ITIMER_PROF, &timer, core::ptr::null_mut());
    }
}

/* Faults */

/// A thread that faulted, as the system hands it to the handler: which
/// fault, where, and at which address the thread goes on.
pub struct Faulted {
    signal: i32,
    info: *mut libc::siginfo_t,
    context: *mut libc::ucontext_t,
}

impl Faulted {
    /// The fault's number: [`ILLEGAL_INSTRUCTION`] for a word that is no
    /// instruction, another for memory that cannot be reached.
    pub fn signal(&self) -> i32 {
        self.signal
    }

    /// The address of the instruction that faulted.
    pub fn pc(&self) -> u64 {
        unsafe { system::pc(self.context) }
    }

    /// The address that could not be reached.
    pub fn address(&self) -> u64 {
        unsafe { system::fault_address(self.info) }
    }

    /// Let the thread go on at `pc`, with all its registers as the fault
    /// left them.
    pub fn go_on_at(&mut self, pc: u64) {
        unsafe { system::set_pc(self.context, pc) };
    }

    /// Let the system end the process for this fault as it does for a
    /// program without a handler: the instruction runs again and faults.
    pub fn is_not_ours(&mut self) {
        unsafe { libc::signal(self.signal, libc::SIG_DFL) };
    }
}

/// What is called for a fault. Set once, before the handler is there.
static ON_FAULT: std::sync::OnceLock<fn(&mut Faulted)> = std::sync::OnceLock::new();

extern "C" fn faulted(signal: i32, info: *mut libc::siginfo_t, context: *mut libc::c_void) {
    if let Some(f) = ON_FAULT.get() {
        f(&mut Faulted {
            signal,
            info,
            context: context.cast(),
        });
    }
}

/// From now on `f` is called for a thread that faults: on memory it
/// cannot reach, and on a word that is no instruction. It runs on the
/// stack of the thread that faulted.
pub fn on_faults(f: fn(&mut Faulted)) {
    let _ = ON_FAULT.set(f);
    unsafe {
        let mut action: libc::sigaction = core::mem::zeroed();
        action.sa_sigaction =
            faulted as extern "C" fn(i32, *mut libc::siginfo_t, *mut libc::c_void) as usize;
        action.sa_flags = libc::SA_SIGINFO;
        libc::sigemptyset(&mut action.sa_mask);
        for signal in [libc::SIGSEGV, libc::SIGBUS, libc::SIGILL] {
            libc::sigaction(signal, &action, core::ptr::null_mut());
        }
    }
}

/* Sockets */

/// An open descriptor of `keep`'s own, closed when it is dropped.
pub struct Owned(std::os::fd::OwnedFd);

impl Owned {
    /// The descriptor, for the calls here.
    pub fn raw(&self) -> Raw {
        self.0.as_raw_fd()
    }
}

/// A socket of this machine alone that takes connections, and a
/// connection to one: the way in for commands (`control.rs`).
pub type LocalListener = std::os::unix::net::UnixListener;
pub type LocalStream = std::os::unix::net::UnixStream;

/// The descriptor of a port that takes connections.
pub fn listener(listener: std::net::TcpListener) -> Owned {
    Owned(listener.into())
}

/// The descriptor of a local socket that takes connections.
pub fn local_listener(listener: LocalListener) -> Owned {
    Owned(listener.into())
}

/// The descriptor of a local connection, which stays the connection's.
pub fn local_raw(stream: &LocalStream) -> Raw {
    stream.as_raw_fd()
}

/// A socket never waits, is not passed on to programs that `keep`
/// starts, and gives an error where the system would send a signal for a
/// connection that is gone (the system's `no_signal`, and its flags for
/// [`send`]).
fn prepare(fd: &std::os::fd::OwnedFd) -> bool {
    let raw = fd.as_raw_fd();
    unsafe {
        libc::fcntl(raw, libc::F_SETFL, libc::O_NONBLOCK) == 0
            && libc::fcntl(raw, libc::F_SETFD, libc::FD_CLOEXEC) == 0
            && system::no_signal(raw)
    }
}

/// A socket of the Internet protocol, version 4: a stream of bytes, or
/// datagrams if `datagrams` says so. It never waits.
pub fn socket(datagrams: bool) -> Result<Owned, i32> {
    use std::os::fd::FromRawFd;
    let kind = if datagrams {
        libc::SOCK_DGRAM
    } else {
        libc::SOCK_STREAM
    };
    let fd = unsafe { libc::socket(libc::AF_INET, kind, 0) };
    if fd < 0 {
        return Err(last_error());
    }
    let fd = unsafe { std::os::fd::OwnedFd::from_raw_fd(fd) };
    if prepare(&fd) {
        Ok(Owned(fd))
    } else {
        Err(last_error())
    }
}

/// Connect the socket `raw` to the port `port` at `address`, and to
/// nothing else. A stream connects while the caller goes on: that is no
/// error.
pub fn connect(raw: Raw, address: [u8; 4], port: u16) -> Result<(), i32> {
    let mut name = system::socket_name();
    name.sin_family = libc::AF_INET as libc::sa_family_t;
    name.sin_port = port.to_be();
    name.sin_addr.s_addr = u32::from_ne_bytes(address);
    let done = unsafe {
        libc::connect(
            raw,
            (&name as *const libc::sockaddr_in).cast(),
            core::mem::size_of::<libc::sockaddr_in>() as libc::socklen_t,
        )
    };
    if done != 0 && last_error() != libc::EINPROGRESS {
        Err(last_error())
    } else {
        Ok(())
    }
}

/// Send `bytes` on the socket `raw`. How many were taken.
pub fn send(raw: Raw, bytes: &[u8]) -> Result<usize, i32> {
    let n = unsafe { libc::send(raw, bytes.as_ptr().cast(), bytes.len(), system::SEND) };
    if n < 0 {
        Err(last_error())
    } else {
        Ok(n as usize)
    }
}

/// Receive from the socket `raw` into `bytes`. How many came: 0 when a
/// stream is at its end.
pub fn receive(raw: Raw, bytes: &mut [u8]) -> Result<usize, i32> {
    let n = unsafe { libc::recv(raw, bytes.as_mut_ptr().cast(), bytes.len(), 0) };
    if n < 0 {
        Err(last_error())
    } else {
        Ok(n as usize)
    }
}

/// Take a connection that came in on the socket `raw`. `Ok(None)` for
/// one that cannot be prepared: on macOS, one whose other end is gone
/// already.
pub fn accept(raw: Raw) -> Result<Option<Owned>, i32> {
    use std::os::fd::FromRawFd;
    let taken = unsafe { libc::accept(raw, core::ptr::null_mut(), core::ptr::null_mut()) };
    if taken < 0 {
        return Err(last_error());
    }
    let taken = unsafe { std::os::fd::OwnedFd::from_raw_fd(taken) };
    Ok(prepare(&taken).then_some(Owned(taken)))
}

/// How the connecting of the socket `raw` went: 0, or the system's
/// number for the error. `Err` if the system does not say.
pub fn socket_error(raw: Raw) -> Result<i32, i32> {
    let mut error: libc::c_int = 0;
    let mut size = core::mem::size_of::<libc::c_int>() as libc::socklen_t;
    let asked = unsafe {
        libc::getsockopt(
            raw,
            libc::SOL_SOCKET,
            libc::SO_ERROR,
            (&mut error as *mut libc::c_int).cast(),
            &mut size,
        )
    };
    if asked != 0 {
        Err(last_error())
    } else {
        Ok(error)
    }
}

/// Nothing more will be sent on the stream `raw`.
pub fn finish(raw: Raw) -> Result<(), i32> {
    if unsafe { libc::shutdown(raw, libc::SHUT_WR) } == 0 {
        Ok(())
    } else {
        Err(last_error())
    }
}

/* Files and directories, each reached from an open directory by one name */

/// What something in a directory is.
pub const FILE: u64 = 1;
pub const DIRECTORY: u64 = 2;
pub const LINK: u64 = 3;

/// The system's errors that the shared code tells apart.
pub const EXISTS: i32 = libc::EEXIST;
pub const NOT_A_DIRECTORY: i32 = libc::ENOTDIR;

/// The descriptor of an open directory or file.
pub fn opened(file: std::fs::File) -> Owned {
    Owned(file.into())
}

/// What the system says something is: [`FILE`], [`DIRECTORY`], [`LINK`],
/// or 0 for anything else; its size; its permission bits; when it was
/// last changed, in nanoseconds since 1970; the number the system knows
/// it by; and how many names it has.
fn what(st: &libc::stat) -> [u64; 6] {
    let kind = match st.st_mode & libc::S_IFMT {
        libc::S_IFREG => FILE,
        libc::S_IFDIR => DIRECTORY,
        libc::S_IFLNK => LINK,
        _ => 0,
    };
    let changed = (st.st_mtime as u64)
        .wrapping_mul(1_000_000_000)
        .wrapping_add(st.st_mtime_nsec as u64);
    [
        kind,
        st.st_size as u64,
        (st.st_mode & 0o777) as u64,
        changed,
        st.st_ino as u64,
        st.st_nlink as u64,
    ]
}

/// What the open `raw` is: six numbers, see [`what`].
pub fn stat(raw: Raw) -> Result<[u64; 6], i32> {
    let mut st: libc::stat = unsafe { core::mem::zeroed() };
    if unsafe { libc::fstat(raw, &mut st) } != 0 {
        return Err(last_error());
    }
    Ok(what(&st))
}

/// What has the name `name` in the directory `dir` is. A symbolic link
/// is itself: it is not followed.
pub fn stat_at(dir: Raw, name: &core::ffi::CStr) -> Result<[u64; 6], i32> {
    let mut st: libc::stat = unsafe { core::mem::zeroed() };
    let flags = libc::AT_SYMLINK_NOFOLLOW;
    if unsafe { libc::fstatat(dir, name.as_ptr(), &mut st, flags) } != 0 {
        return Err(last_error());
    }
    Ok(what(&st))
}

/// Make the directory `name` in the directory `dir`, with the permission
/// bits `mode`.
pub fn make_directory_at(dir: Raw, name: &core::ffi::CStr, mode: u32) -> Result<(), i32> {
    if unsafe { libc::mkdirat(dir, name.as_ptr(), mode as libc::mode_t) } == 0 {
        Ok(())
    } else {
        Err(last_error())
    }
}

/// How to open something.
pub struct How {
    /// A directory, not a file.
    pub directory: bool,
    /// To write as well as to read.
    pub write: bool,
    /// Make the file if it is not there.
    pub create: bool,
    /// With `create`, fail if it is there.
    pub exclusive: bool,
    /// The permission bits of what is made.
    pub mode: u32,
}

/// Open what has the name `name` in the directory `dir`. Never through a
/// symbolic link, and without waiting for whoever is at the other end of
/// a pipe.
pub fn open_at(dir: Raw, name: &core::ffi::CStr, how: &How) -> Result<Owned, i32> {
    use std::os::fd::FromRawFd;
    let mut flags = libc::O_NOFOLLOW | libc::O_CLOEXEC | libc::O_NONBLOCK;
    if how.directory {
        flags |= libc::O_RDONLY | libc::O_DIRECTORY;
    } else {
        flags |= if how.write {
            libc::O_RDWR
        } else {
            libc::O_RDONLY
        };
        if how.create {
            flags |= libc::O_CREAT;
            if how.exclusive {
                flags |= libc::O_EXCL;
            }
        }
    }
    let opened = unsafe { libc::openat(dir, name.as_ptr(), flags, how.mode as libc::c_uint) };
    if opened < 0 {
        return Err(last_error());
    }
    Ok(Owned(unsafe { std::os::fd::OwnedFd::from_raw_fd(opened) }))
}

/// Copy bytes of the file `raw`, from its byte `offset` on, into `bytes`.
pub fn read_at(raw: Raw, bytes: &mut [u8], offset: i64) -> Result<usize, i32> {
    let n = unsafe { libc::pread(raw, bytes.as_mut_ptr().cast(), bytes.len(), offset) };
    if n < 0 {
        Err(last_error())
    } else {
        Ok(n as usize)
    }
}

/// Copy `bytes` into the file `raw`, from its byte `offset` on.
pub fn write_at(raw: Raw, bytes: &[u8], offset: i64) -> Result<usize, i32> {
    let n = unsafe { libc::pwrite(raw, bytes.as_ptr().cast(), bytes.len(), offset) };
    if n < 0 {
        Err(last_error())
    } else {
        Ok(n as usize)
    }
}

fn done(result: i32) -> Result<(), i32> {
    if result == 0 {
        Ok(())
    } else {
        Err(last_error())
    }
}

/// Make the file `raw` `size` bytes long.
pub fn truncate(raw: Raw, size: i64) -> Result<(), i32> {
    done(unsafe { libc::ftruncate(raw, size) })
}

/// Have the system write the file `raw` to where it keeps files.
pub fn sync(raw: Raw) -> Result<(), i32> {
    done(unsafe { libc::fsync(raw) })
}

/// The names in the directory `dir`, from its start, but for `.` and
/// `..`: `each` is called with a name, what it is ([`FILE`],
/// [`DIRECTORY`], [`LINK`], or 0 if the directory does not say) and the
/// number the system knows it by, until it returns `false`.
pub fn list(dir: Raw, each: &mut dyn FnMut(&[u8], u64, u64) -> bool) -> Result<(), i32> {
    // A stream of its own for the directory, from its start.
    let copy = unsafe { libc::dup(dir) };
    if copy < 0 {
        return Err(last_error());
    }
    let stream = unsafe { libc::fdopendir(copy) };
    if stream.is_null() {
        let error = last_error();
        unsafe { libc::close(copy) };
        return Err(error);
    }
    unsafe { libc::rewinddir(stream) };
    loop {
        let entry = unsafe { libc::readdir(stream) };
        if entry.is_null() {
            break;
        }
        let name = unsafe { core::ffi::CStr::from_ptr((*entry).d_name.as_ptr()) }.to_bytes();
        if name == b"." || name == b".." {
            continue;
        }
        let kind = match unsafe { (*entry).d_type } {
            libc::DT_REG => FILE,
            libc::DT_DIR => DIRECTORY,
            libc::DT_LNK => LINK,
            _ => 0,
        };
        if !each(name, kind, unsafe { (*entry).d_ino } as u64) {
            break;
        }
    }
    unsafe { libc::closedir(stream) };
    Ok(())
}

/// Remove what has the name `name` from the directory `dir`: a file or
/// a link, or with `directory` an empty directory.
pub fn remove_at(dir: Raw, name: &core::ffi::CStr, directory: bool) -> Result<(), i32> {
    let flags = if directory { libc::AT_REMOVEDIR } else { 0 };
    done(unsafe { libc::unlinkat(dir, name.as_ptr(), flags) })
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
    done(unsafe { libc::renameat(dir, from.as_ptr(), into, to.as_ptr()) })
}

/// Copy what the symbolic link `name` in the directory `dir` says into
/// `bytes`. How many bytes. The link is not followed.
pub fn read_link_at(dir: Raw, name: &core::ffi::CStr, bytes: &mut [u8]) -> Result<usize, i32> {
    let n = unsafe { libc::readlinkat(dir, name.as_ptr(), bytes.as_mut_ptr().cast(), bytes.len()) };
    if n < 0 {
        Err(last_error())
    } else {
        Ok(n as usize)
    }
}

/// Make the symbolic link `name` in the directory `dir`, which says
/// `says`.
pub fn make_link_at(dir: Raw, name: &core::ffi::CStr, says: &core::ffi::CStr) -> Result<(), i32> {
    done(unsafe { libc::symlinkat(says.as_ptr(), dir, name.as_ptr()) })
}

/// The nine permission bits `nine`, and the others as they are, in
/// `now`.
fn mode(now: libc::mode_t, nine: u64) -> libc::mode_t {
    (now & 0o7000) | (nine & 0o777) as libc::mode_t
}

/// Set the nine permission bits of the open `raw` to `nine`; the others
/// stay as they are.
pub fn set_mode(raw: Raw, nine: u64) -> Result<(), i32> {
    let mut st: libc::stat = unsafe { core::mem::zeroed() };
    if unsafe { libc::fstat(raw, &mut st) } != 0 {
        return Err(last_error());
    }
    done(unsafe { libc::fchmod(raw, mode(st.st_mode, nine)) })
}

/// The same for what has the name `name` in the directory `dir`, which
/// is not followed if it is a link. A link has permission bits of its own
/// on macOS; on Linux it has none, and the system refuses.
pub fn set_mode_at(dir: Raw, name: &core::ffi::CStr, nine: u64) -> Result<(), i32> {
    let mut st: libc::stat = unsafe { core::mem::zeroed() };
    let flags = libc::AT_SYMLINK_NOFOLLOW;
    if unsafe { libc::fstatat(dir, name.as_ptr(), &mut st, flags) } != 0 {
        return Err(last_error());
    }
    done(unsafe { libc::fchmodat(dir, name.as_ptr(), mode(st.st_mode, nine), flags) })
}

/// The two times for something that was last changed `ns` nanoseconds
/// after the start of 1970. When it was last read stays as it is.
fn times(ns: u64) -> [libc::timespec; 2] {
    [
        libc::timespec {
            tv_sec: 0,
            tv_nsec: libc::UTIME_OMIT,
        },
        libc::timespec {
            tv_sec: (ns / 1_000_000_000) as libc::time_t,
            tv_nsec: (ns % 1_000_000_000) as libc::c_long,
        },
    ]
}

/// Set when the open `raw` was last changed, in nanoseconds since 1970.
pub fn set_changed(raw: Raw, ns: u64) -> Result<(), i32> {
    done(unsafe { libc::futimens(raw, times(ns).as_ptr()) })
}

/// The same for what has the name `name` in the directory `dir`, which
/// is not followed if it is a link.
pub fn set_changed_at(dir: Raw, name: &core::ffi::CStr, ns: u64) -> Result<(), i32> {
    let flags = libc::AT_SYMLINK_NOFOLLOW;
    done(unsafe { libc::utimensat(dir, name.as_ptr(), times(ns).as_ptr(), flags) })
}
