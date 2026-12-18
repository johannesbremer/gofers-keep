//! The tenant's sockets: connections that the host makes for a tenant to
//! other machines, and ports of the host that a tenant was given. Trusted,
//! as the rest of the host layer; the gate passes its calls on to here
//! (`Gate::net`, `Gate::connect`). It has checked that the memory of a
//! call lies in the tenant's region, and that an address to connect to
//! is one the tenant may connect to (`checker::policy::may_connect`,
//! with what `network` and `loopback` say here): nothing here decides
//! that.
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
//! * If it was put into a network of containers (`join`), an address of
//!   that network is a container of the network and no machine: the
//!   connection is one to that container's own socket, on which `keep`
//!   has said what it is for (`networks.rs`). Datagrams go to no
//!   container.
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

use crate::errors::{EAGAIN, EBADF, ECONNREFUSED, EINVAL, EIO, EMFILE, ENETUNREACH, err, of};
use crate::os::{self, Raw};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};

/// Connect to an address and a port. `arg` says what kind: `STREAM` or
/// `DATAGRAMS`. Returns the new handle. A stream is not connected yet when
/// the call returns: it is when it can be written to, and `STATE` then
/// says how it went. This one is not among the calls of `call`: the gate
/// has it by itself (`connect`), with the address as a value and not in
/// memory.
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
    fd: os::Owned,
    kind: Kind,
}

/// The sockets, by handle. A handle that was closed is `None` and can be
/// given out again. The published ports come first, in the order they
/// were asked for, and are never closed.
static SOCKETS: Mutex<Vec<Option<Socket>>> = Mutex::new(Vec::new());

/// The sockets the tenant waits for, as its last `WAIT` said, if none of
/// them was ready then.
static WAITED_FOR: Mutex<Vec<os::Waited>> = Mutex::new(Vec::new());

/// Whether the tenant has a network at all.
static ALLOWED: AtomicBool = AtomicBool::new(false);
/// Whether it may connect to this machine's own loopback.
static LOOPBACK: AtomicBool = AtomicBool::new(false);

/// The network of containers the tenant is in, if it is in one: its
/// directory, and its name.
static PEERS: Mutex<Option<(std::path::PathBuf, String)>> = Mutex::new(None);

/// Put the tenant into the network of containers `network`, whose
/// directory is `directory`. To be called before the tenant starts.
pub fn join(directory: std::path::PathBuf, network: String) {
    if let Ok(mut peers) = PEERS.lock() {
        *peers = Some((directory, network));
    }
}

/// Whether the tenant has a network. The gate asks.
pub fn network() -> bool {
    ALLOWED.load(Ordering::SeqCst)
}

/// Whether the tenant may connect to this machine's own loopback. The
/// gate asks.
pub fn loopback() -> bool {
    LOOPBACK.load(Ordering::SeqCst)
}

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
        fd: os::listener(listener),
        kind: Kind::Published,
    }));
    Ok(sockets.len() as u64 - 1)
}

/// Let the tenant take the connections that come in on `listener`, a
/// socket of this machine alone: the commands of `keep exec`. Returns its
/// handle.
pub fn control(listener: os::LocalListener) -> std::io::Result<u64> {
    listener.set_nonblocking(true)?;
    let mut sockets = SOCKETS.lock().map_err(|_| std::io::ErrorKind::Other)?;
    sockets.push(Some(Socket {
        fd: os::local_listener(listener),
        kind: Kind::Published,
    }));
    Ok(sockets.len() as u64 - 1)
}

/// The sockets the tenant waits for, for the host's wait.
pub fn waited_for() -> Vec<os::Waited> {
    WAITED_FOR.lock().map(|w| w.clone()).unwrap_or_default()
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

/// What to ask the host about `fd`, for what `wanted` asks for.
fn asks(fd: Raw, wanted: u16) -> os::Waited {
    os::Waited::new(fd, wanted & READABLE != 0, wanted & WRITABLE != 0)
}

/// What is the case now, of what `asked` asks for.
fn ready(asked: os::Waited) -> u16 {
    let mut now = [asked];
    os::wait_for(&mut now, 0);
    let mut is = 0;
    if now[0].is_readable {
        is |= READABLE;
    }
    if now[0].is_writable {
        is |= WRITABLE;
    }
    if now[0].is_over {
        is |= OVER;
    }
    is
}

/// Connect to the port `port` at `address`, and to nothing else, as a
/// stream (`STREAM`) or for datagrams (`DATAGRAMS`). The caller knows
/// that the tenant may connect there: the gate has asked the proven
/// `may_connect` (`connect_asks` in `refinement/CheckerProof/Gate.lean`).
/// Returns the new handle.
pub fn connect(address: [u8; 4], port: u16, kind: u64) -> u64 {
    let Ok(mut sockets) = SOCKETS.lock() else {
        return err(EIO);
    };
    let kind = match kind {
        STREAM => Kind::Stream,
        DATAGRAMS => Kind::Datagrams,
        _ => return err(EINVAL),
    };
    // An address of the tenant's network of containers is a container
    // and no machine: nothing is sent to that address. Without such a
    // network it is an address like any other.
    if address[..3] == crate::networks::ADDRESSES
        && let Ok(peers) = PEERS.lock()
        && let Some((directory, network)) = peers.as_ref()
    {
        if kind != Kind::Stream {
            return err(ENETUNREACH);
        }
        let to = crate::networks::to(directory, network, address[3], port);
        return match to.and_then(os::local_stream) {
            Some(fd) => keep(&mut sockets, Socket { fd, kind }),
            None => err(ECONNREFUSED),
        };
    }
    let fd = match os::socket(kind == Kind::Datagrams) {
        Ok(fd) => fd,
        Err(error) => return of(error),
    };
    // A stream connects while the tenant goes on.
    if let Err(error) = os::connect(fd.raw(), address, port) {
        return of(error);
    }
    keep(&mut sockets, Socket { fd, kind })
}

/// A call that connects to nothing. `memory` is the memory of the call,
/// which the caller knows to be memory of the tenant that may be read,
/// and written if `writes_memory(op)`.
pub fn call(op: u32, handle: u64, memory: &mut [u8], _arg: u64) -> u64 {
    let network = ALLOWED.load(Ordering::SeqCst);
    let Ok(mut sockets) = SOCKETS.lock() else {
        return err(EIO);
    };
    // Without a network, and without a socket that was opened for it
    // before it started, a tenant has nothing to call for.
    if !network && sockets.is_empty() {
        return err(ENETUNREACH);
    }
    let at = |sockets: &Vec<Option<Socket>>, handle: u64| {
        usize::try_from(handle)
            .ok()
            .and_then(|i| sockets.get(i))
            .and_then(|s| s.as_ref())
            .map(|s| (s.fd.raw(), s.kind))
    };
    match op {
        SEND => {
            let Some((fd, Kind::Stream | Kind::Datagrams)) = at(&sockets, handle) else {
                return err(EBADF);
            };
            match os::send(fd, memory) {
                Ok(n) => n as u64,
                Err(error) => of(error),
            }
        }
        RECEIVE => {
            let Some((fd, Kind::Stream | Kind::Datagrams)) = at(&sockets, handle) else {
                return err(EBADF);
            };
            match os::receive(fd, memory) {
                Ok(n) => n as u64,
                Err(error) => of(error),
            }
        }
        ACCEPT => {
            let Some((fd, Kind::Published)) = at(&sockets, handle) else {
                return err(EBADF);
            };
            // A connection whose other end is gone already is dropped,
            // and that is no error of the port: there may be more to
            // take.
            let taken = match os::accept(fd) {
                Ok(Some(taken)) => taken,
                Ok(None) => return err(EAGAIN),
                Err(error) => return of(error),
            };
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
                        let asked = asks(fd, wanted);
                        waited.push(asked);
                        ready(asked)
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
            match os::socket_error(fd) {
                Ok(0) => 0,
                Ok(error) | Err(error) => of(error),
            }
        }
        FINISH => {
            let Some((fd, Kind::Stream)) = at(&sockets, handle) else {
                return err(EBADF);
            };
            match os::finish(fd) {
                Ok(()) => 0,
                Err(error) => of(error),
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
