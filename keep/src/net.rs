//! The tenant's sockets: connections that the host makes for a tenant to
//! other machines, and ports of the host that a tenant was given. Trusted,
//! as the rest of the host layer; the gate passes its calls on to here
//! (`Gate::net`), and has checked that the memory of a call lies in the
//! tenant's region.
//!
//! What a tenant can do with them:
//!
//! * Without a network (`allow` was not called) it connects nowhere. A
//!   program by itself has none; a container has one unless told otherwise.
//!   If it has no way in for commands either (`control`), every call
//!   fails.
//! * It can ask for a connection to an address of the Internet protocol,
//!   version 4, and a port: a stream (TCP) or datagrams (UDP) to that one
//!   address. The address is not this machine's own loopback, unless that
//!   was allowed too, and not an address for many machines at once.
//! * It can take connections that come in on the ports that `keep` opened
//!   for it before it started (`publish`). It cannot open a port itself.
//! * It can take the connections of `keep exec`, which come in on a socket
//!   in a directory of the user's that `keep` opened for it before it
//!   started (`control`). Only that user's programs get to that socket.
//!   What comes in there are commands for the container, and the
//!   container's kernel answers them as it likes: whoever connects there
//!   trusts the container as far as that.
//! * A socket is named by a handle, a number into a table here. A call
//!   never waits: it does what can be done at once, or says that nothing
//!   can (`EAGAIN`). What a tenant waits for, it says with `WAIT`, and the
//!   host's wait (`outside::wait`) looks at those sockets.
//!
//! The connections are this process's own: what a tenant sends comes from
//! this machine, as from any program of the user who started `keep`.

use std::os::fd::{AsRawFd, FromRawFd, OwnedFd, RawFd};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};

/// Connect to the address in the call's memory: four bytes of address and
/// two of port, the first byte first. `arg` says what kind: `STREAM` or
/// `DATAGRAMS`. Returns the new handle. A stream is not connected yet when
/// the call returns: it is when it can be written to, and `STATE` then
/// says how it went.
pub const CONNECT: u32 = 1;
/// Send the bytes in the call's memory on `handle`. Returns how many were
/// taken.
pub const SEND: u32 = 2;
/// Receive bytes from `handle` into the call's memory. Returns how many:
/// 0 when a stream is at its end.
pub const RECEIVE: u32 = 3;
/// Take a connection that came in on the published port `handle`. Returns
/// the new handle.
pub const ACCEPT: u32 = 4;
/// Say which of some sockets are ready. The call's memory is a list of
/// entries of eight bytes: a handle (four bytes), what is waited for (two
/// bytes: `READABLE`, `WRITABLE`), and what is the case (two bytes, written
/// here: those two, and `OVER`). Returns how many entries have something
/// that is the case. If none has, the host's wait looks at these sockets.
pub const WAIT: u32 = 5;
/// How the connecting of the stream `handle` went: 0, or the error.
pub const STATE: u32 = 6;
/// Nothing more will be sent on the stream `handle`. What comes in is
/// still received.
pub const FINISH: u32 = 7;
/// Forget `handle`, and end its connection.
pub const CLOSE: u32 = 8;

/// `CONNECT`: a stream of bytes (TCP).
pub const STREAM: u64 = 1;
/// `CONNECT`: datagrams to and from the one address (UDP).
pub const DATAGRAMS: u64 = 2;

/// `WAIT`: there is something to receive or to accept, or the stream is
/// at its end.
pub const READABLE: u16 = 1;
/// `WAIT`: something can be sent, or the connecting is done.
pub const WRITABLE: u16 = 2;
/// `WAIT`: the connection is over or failed.
pub const OVER: u16 = 4;

/// Does the call `op` write into its memory? The others only read it.
pub fn writes_memory(op: u32) -> bool {
    matches!(op, RECEIVE | WAIT)
}

/// How many sockets there can be.
const MAX_SOCKETS: usize = 1024;

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    /// A port of the host, opened before the tenant started.
    Published,
    Stream,
    Datagrams,
}

struct Socket {
    fd: OwnedFd,
    kind: Kind,
}

/// The sockets, by handle. A handle that was closed is `None` and can be
/// given out again. The published ports come first, in the order they
/// were asked for, and are never closed.
static SOCKETS: Mutex<Vec<Option<Socket>>> = Mutex::new(Vec::new());

/// The sockets the tenant waits for, as its last `WAIT` said, if none of
/// them was ready then.
static WAITED_FOR: Mutex<Vec<libc::pollfd>> = Mutex::new(Vec::new());

/// Whether the tenant has a network at all.
static ALLOWED: AtomicBool = AtomicBool::new(false);
/// Whether it has a socket on which commands come in.
static CONTROL: AtomicBool = AtomicBool::new(false);
/// Whether it may connect to this machine's own loopback.
static LOOPBACK: AtomicBool = AtomicBool::new(false);

/// Give the tenant a network; with `loopback`, this machine's own
/// loopback too.
pub fn allow(loopback: bool) {
    ALLOWED.store(true, Ordering::SeqCst);
    LOOPBACK.store(loopback, Ordering::SeqCst);
}

/// Open the port `port` of this machine at its address `address` for the
/// tenant: connections that come in there are the tenant's to take. The
/// handle is the number of ports published before.
pub fn publish(address: std::net::Ipv4Addr, port: u16) -> std::io::Result<u64> {
    let listener = std::net::TcpListener::bind((address, port))?;
    listener.set_nonblocking(true)?;
    let mut sockets = SOCKETS.lock().map_err(|_| std::io::ErrorKind::Other)?;
    sockets.push(Some(Socket {
        fd: OwnedFd::from(listener),
        kind: Kind::Published,
    }));
    Ok(sockets.len() as u64 - 1)
}

/// Let the tenant take the connections that come in on `listener`, a
/// socket of this machine alone: the commands of `keep exec`. Returns its
/// handle.
pub fn control(listener: std::os::unix::net::UnixListener) -> std::io::Result<u64> {
    listener.set_nonblocking(true)?;
    let mut sockets = SOCKETS.lock().map_err(|_| std::io::ErrorKind::Other)?;
    sockets.push(Some(Socket {
        fd: OwnedFd::from(listener),
        kind: Kind::Published,
    }));
    CONTROL.store(true, Ordering::SeqCst);
    Ok(sockets.len() as u64 - 1)
}

/// The sockets the tenant waits for, for the host's wait.
pub fn waited_for() -> Vec<libc::pollfd> {
    WAITED_FOR.lock().map(|w| w.clone()).unwrap_or_default()
}

// Linux's error numbers, which the guest knows.
const EIO: u64 = 5;
const EBADF: u64 = 9;
const EAGAIN: u64 = 11;
const EINVAL: u64 = 22;
const EMFILE: u64 = 24;
const ENETUNREACH: u64 = 101;

fn err(errno: u64) -> u64 {
    errno.wrapping_neg()
}

/// The host's error number `host` as Linux's number for it. The small
/// numbers are the same on both; of the others, those a socket can give
/// are named here, and the rest are an error of input and output.
fn linux_error(host: i32) -> u64 {
    match host {
        libc::EAGAIN => EAGAIN,
        1..=34 => host as u64,
        libc::EINPROGRESS => 115,
        libc::EMSGSIZE => 90,
        libc::EADDRNOTAVAIL => 99,
        libc::ENETDOWN => 100,
        libc::ENETUNREACH => ENETUNREACH,
        libc::ECONNABORTED => 103,
        libc::ECONNRESET => 104,
        libc::ENOBUFS => 105,
        libc::EISCONN => 106,
        libc::ENOTCONN => 107,
        libc::ETIMEDOUT => 110,
        libc::ECONNREFUSED => 111,
        libc::EHOSTUNREACH => 113,
        _ => EIO,
    }
}

fn last_error() -> u64 {
    let host = std::io::Error::last_os_error().raw_os_error().unwrap_or(0);
    err(linux_error(host))
}

/// May the tenant connect to `address`?
fn reachable(address: [u8; 4]) -> bool {
    match address[0] {
        // "This network", and addresses for many machines at once.
        0 | 224..=255 => false,
        127 => LOOPBACK.load(Ordering::SeqCst),
        _ => true,
    }
}

/// A new socket of this process for the tenant: it never waits, it is not
/// passed on to another program, and a write to a connection that is over
/// is an error and not a signal for `keep`.
fn socket(kind: libc::c_int) -> Option<OwnedFd> {
    let fd = unsafe { libc::socket(libc::AF_INET, kind, 0) };
    if fd < 0 {
        return None;
    }
    let fd = unsafe { OwnedFd::from_raw_fd(fd) };
    prepare(&fd).then_some(fd)
}

fn prepare(fd: &OwnedFd) -> bool {
    let one: libc::c_int = 1;
    let raw = fd.as_raw_fd();
    unsafe {
        libc::fcntl(raw, libc::F_SETFL, libc::O_NONBLOCK) == 0
            && libc::fcntl(raw, libc::F_SETFD, libc::FD_CLOEXEC) == 0
            && libc::setsockopt(
                raw,
                libc::SOL_SOCKET,
                libc::SO_NOSIGPIPE,
                (&one as *const libc::c_int).cast(),
                core::mem::size_of::<libc::c_int>() as libc::socklen_t,
            ) == 0
    }
}

/// Put `socket` into the table: its handle.
fn keep(sockets: &mut Vec<Option<Socket>>, socket: Socket) -> u64 {
    match sockets.iter().position(|s| s.is_none()) {
        Some(free) => {
            sockets[free] = Some(socket);
            free as u64
        }
        None if sockets.len() < MAX_SOCKETS => {
            sockets.push(Some(socket));
            sockets.len() as u64 - 1
        }
        None => err(EMFILE),
    }
}

/// What is the case for `fd` now, of what `wanted` asks for.
fn ready(fd: RawFd, wanted: u16) -> u16 {
    let mut events = 0;
    if wanted & READABLE != 0 {
        events |= libc::POLLIN;
    }
    if wanted & WRITABLE != 0 {
        events |= libc::POLLOUT;
    }
    let mut p = libc::pollfd {
        fd,
        events,
        revents: 0,
    };
    if unsafe { libc::poll(&mut p, 1, 0) } <= 0 {
        return 0;
    }
    let mut is = 0;
    if p.revents & libc::POLLIN != 0 {
        is |= READABLE;
    }
    if p.revents & libc::POLLOUT != 0 {
        is |= WRITABLE;
    }
    if p.revents & (libc::POLLERR | libc::POLLHUP | libc::POLLNVAL) != 0 {
        is |= OVER;
    }
    is
}

/// A call. `memory` is the memory of the call, which the caller knows to
/// be memory of the tenant that may be read, and written if
/// `writes_memory(op)`.
pub fn call(op: u32, handle: u64, memory: &mut [u8], arg: u64) -> u64 {
    let network = ALLOWED.load(Ordering::SeqCst);
    if !network && !CONTROL.load(Ordering::SeqCst) {
        return err(ENETUNREACH);
    }
    let Ok(mut sockets) = SOCKETS.lock() else {
        return err(EIO);
    };
    let at = |sockets: &Vec<Option<Socket>>, handle: u64| {
        usize::try_from(handle)
            .ok()
            .and_then(|i| sockets.get(i))
            .and_then(|s| s.as_ref())
            .map(|s| (s.fd.as_raw_fd(), s.kind))
    };
    match op {
        CONNECT => {
            let Ok(to) = <[u8; 6]>::try_from(&*memory) else {
                return err(EINVAL);
            };
            let address = [to[0], to[1], to[2], to[3]];
            if !network || !reachable(address) {
                return err(ENETUNREACH);
            }
            let (kind, of) = match arg {
                STREAM => (Kind::Stream, libc::SOCK_STREAM),
                DATAGRAMS => (Kind::Datagrams, libc::SOCK_DGRAM),
                _ => return err(EINVAL),
            };
            let Some(fd) = socket(of) else {
                return last_error();
            };
            if kind == Kind::Stream {
                // What is sent goes out at once: whoever sends has
                // gathered it already.
                let one: libc::c_int = 1;
                unsafe {
                    libc::setsockopt(
                        fd.as_raw_fd(),
                        libc::IPPROTO_TCP,
                        libc::TCP_NODELAY,
                        (&one as *const libc::c_int).cast(),
                        core::mem::size_of::<libc::c_int>() as libc::socklen_t,
                    )
                };
            }
            let mut name: libc::sockaddr_in = unsafe { core::mem::zeroed() };
            name.sin_len = core::mem::size_of::<libc::sockaddr_in>() as u8;
            name.sin_family = libc::AF_INET as libc::sa_family_t;
            name.sin_port = u16::from_be_bytes([to[4], to[5]]).to_be();
            name.sin_addr.s_addr = u32::from_ne_bytes(address);
            let done = unsafe {
                libc::connect(
                    fd.as_raw_fd(),
                    (&name as *const libc::sockaddr_in).cast(),
                    core::mem::size_of::<libc::sockaddr_in>() as libc::socklen_t,
                )
            };
            // A stream connects while the tenant goes on.
            if done != 0
                && std::io::Error::last_os_error().raw_os_error() != Some(libc::EINPROGRESS)
            {
                return last_error();
            }
            keep(&mut sockets, Socket { fd, kind })
        }
        SEND => {
            let Some((fd, Kind::Stream | Kind::Datagrams)) = at(&sockets, handle) else {
                return err(EBADF);
            };
            let n = unsafe { libc::send(fd, memory.as_ptr().cast(), memory.len(), 0) };
            if n < 0 { last_error() } else { n as u64 }
        }
        RECEIVE => {
            let Some((fd, Kind::Stream | Kind::Datagrams)) = at(&sockets, handle) else {
                return err(EBADF);
            };
            let n = unsafe { libc::recv(fd, memory.as_mut_ptr().cast(), memory.len(), 0) };
            if n < 0 { last_error() } else { n as u64 }
        }
        ACCEPT => {
            let Some((fd, Kind::Published)) = at(&sockets, handle) else {
                return err(EBADF);
            };
            let taken = unsafe { libc::accept(fd, core::ptr::null_mut(), core::ptr::null_mut()) };
            if taken < 0 {
                return last_error();
            }
            let taken = unsafe { OwnedFd::from_raw_fd(taken) };
            // A connection whose other end is gone already cannot be
            // prepared on macOS. It is dropped, and that is no error of
            // the port: there may be more to take.
            if !prepare(&taken) {
                return err(EAGAIN);
            }
            keep(
                &mut sockets,
                Socket {
                    fd: taken,
                    kind: Kind::Stream,
                },
            )
        }
        WAIT => {
            // No more to wait for than there can be sockets: what is
            // noted here for the host's wait is as long as the list.
            if memory.len() / 8 > MAX_SOCKETS {
                return err(EINVAL);
            }
            let mut some = 0;
            let mut waited = Vec::new();
            for entry in memory.chunks_exact_mut(8) {
                let handle = u32::from_le_bytes([entry[0], entry[1], entry[2], entry[3]]);
                let wanted = u16::from_le_bytes([entry[4], entry[5]]);
                // A handle for nothing is over.
                let is = match at(&sockets, handle as u64) {
                    Some((fd, _)) => {
                        let mut events = 0;
                        if wanted & READABLE != 0 {
                            events |= libc::POLLIN;
                        }
                        if wanted & WRITABLE != 0 {
                            events |= libc::POLLOUT;
                        }
                        waited.push(libc::pollfd {
                            fd,
                            events,
                            revents: 0,
                        });
                        ready(fd, wanted)
                    }
                    None => OVER,
                };
                entry[6..8].copy_from_slice(&is.to_le_bytes());
                some += (is != 0) as u64;
            }
            if let Ok(mut w) = WAITED_FOR.lock() {
                *w = if some == 0 { waited } else { Vec::new() };
            }
            some
        }
        STATE => {
            let Some((fd, Kind::Stream)) = at(&sockets, handle) else {
                return err(EBADF);
            };
            let mut error: libc::c_int = 0;
            let mut size = core::mem::size_of::<libc::c_int>() as libc::socklen_t;
            let asked = unsafe {
                libc::getsockopt(
                    fd,
                    libc::SOL_SOCKET,
                    libc::SO_ERROR,
                    (&mut error as *mut libc::c_int).cast(),
                    &mut size,
                )
            };
            if asked != 0 {
                last_error()
            } else if error != 0 {
                err(linux_error(error))
            } else {
                0
            }
        }
        FINISH => {
            let Some((fd, Kind::Stream)) = at(&sockets, handle) else {
                return err(EBADF);
            };
            if unsafe { libc::shutdown(fd, libc::SHUT_WR) } == 0 {
                0
            } else {
                last_error()
            }
        }
        CLOSE => {
            // A published port stays.
            let Some((_, Kind::Stream | Kind::Datagrams)) = at(&sockets, handle) else {
                return err(EBADF);
            };
            // The host's wait must not look at a socket that is gone.
            if let Ok(mut w) = WAITED_FOR.lock() {
                w.clear();
            }
            sockets[handle as usize] = None;
            0
        }
        _ => err(EINVAL),
    }
}
