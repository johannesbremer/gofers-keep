//! The calls of a kernel in the sandbox on the tenant's files and sockets
//! of the host, on their way to the gate.
//!
//! The kernel makes such a call with a piece of its memory: file(op,
//! handle, addr, len, arg) and net(op, handle, addr, len, arg). Where a
//! call goes by a name of a file, or connects to an address, the name or
//! the address is in that memory. The gate takes these two as values and
//! not as memory ([`Gate::named`], [`Gate::connect`]): it decides
//! whether a name is one name and whether the tenant may connect to an
//! address, and the host layer gets nothing that the gate did not let
//! through. So the calls are taken apart here.
//!
//! Nothing here is trusted. What is wrong here gives the tenant a wrong
//! answer, and the gate still decides.

use alloc::vec::Vec;
use checker::gate::{Gate, Host};

const EFAULT: u64 = 14;
const EINVAL: u64 = 22;
const ENETUNREACH: u64 = 101;

/// `net`: connect to the address in the call's memory, four bytes of
/// address and two of port. The host layer's number for it.
const CONNECT: u32 = 1;

/// The `len` bytes at guest address `addr`, if the tenant has them.
/// No more than a name or an address takes.
fn bytes<H: Host>(gate: &Gate<H>, addr: u64, len: u64) -> Option<Vec<u8>> {
    if len > 4096 {
        return None;
    }
    let mut s = Vec::with_capacity(len as usize);
    let mut i = 0;
    while i < len {
        let a = addr.checked_add(i)?;
        // The gate reads eight bytes: at the end of memory, take the
        // bytes from the eight that end there.
        match gate.read(a) {
            Some(v) => {
                let n = (len - i).min(8);
                s.extend_from_slice(&v.to_le_bytes()[..n as usize]);
                i += n;
            }
            None => {
                s.push((gate.read(a.checked_sub(7)?)? >> 56) as u8);
                i += 1;
            }
        }
    }
    Some(s)
}

/// A call on the files of the tenant's directory, as the kernel in
/// the sandbox makes it: file(op, handle, addr, len, arg), with a name
/// in the call's memory if the call goes by one. The name goes to the
/// gate as it is, apart from the memory: the gate decides whether it
/// is one name, and the host layer gets no other. The result is what
/// Linux would return.
pub fn file<H: Host>(
    gate: &mut Gate<H>,
    op: u32,
    handle: u64,
    addr: u64,
    len: u64,
    arg: u64,
) -> u64 {
    // The host layer's numbers for the calls that go by a name.
    const OPEN: u32 = 1;
    const REMOVE: u32 = 6;
    const LOOK: u32 = 9;
    const RENAME: u32 = 10;
    const READ_LINK: u32 = 11;
    const MAKE_LINK: u32 = 12;
    const SET_MODE: u32 = 13;
    const SET_TIMES: u32 = 14;
    let fault = EFAULT.wrapping_neg();
    let invalid = EINVAL.wrapping_neg();
    // Where the names are in the call's memory, and which memory the
    // call has besides. A name is 255 bytes at most.
    let (names, memory) = match op {
        // The memory is the name.
        OPEN | REMOVE => (len, (addr, 0)),
        SET_MODE | SET_TIMES if len != 0 => (len, (addr, 0)),
        // The name is the first `arg` bytes, and what is found out is
        // written over it.
        LOOK | READ_LINK if arg <= len => (arg, (addr, len)),
        LOOK | READ_LINK => return invalid,
        // Two names with a `/` between them.
        RENAME => (len, (addr, 0)),
        // A name, a `/`, and what the link says, which stays in the
        // call's memory.
        MAKE_LINK => (len.min(256), (addr, len)),
        // No name: a call on what `handle` is.
        _ => return gate.file(op, handle, addr, len, arg).unwrap_or(fault),
    };
    if names > 511 || (op != RENAME && names > 256) {
        return invalid;
    }
    let Some(bytes) = bytes(gate, addr, names) else {
        return fault;
    };
    let (name, other, memory, arg) = match op {
        RENAME | MAKE_LINK => {
            let Some(at) = bytes.iter().position(|b| *b == b'/') else {
                return invalid;
            };
            let (first, second) = (&bytes[..at], &bytes[at + 1..]);
            if op == RENAME {
                (first, second, memory, arg)
            } else {
                let says = (addr + at as u64 + 1, len - at as u64 - 1);
                (first, &[][..], says, arg)
            }
        }
        LOOK | READ_LINK => (&bytes[..], &[][..], memory, 0),
        _ => (&bytes[..], &[][..], memory, arg),
    };
    // The gate asks the same of the names, and gives the host layer
    // none that is not one. Asked here only to say what was wrong.
    if !checker::policy::one_name(name) || (op == RENAME && !checker::policy::one_name(other)) {
        return invalid;
    }
    gate.named(op, handle, name, other, memory.0, memory.1, arg)
        .unwrap_or(fault)
}

/// A call on the tenant's sockets, as the kernel in the sandbox makes it:
/// net(op, handle, addr, len, arg). To connect, the address goes to the
/// gate as it is, apart from the memory: the gate decides whether the
/// tenant may connect there. The result is what Linux would return.
pub fn net<H: Host>(
    gate: &mut Gate<H>,
    op: u32,
    handle: u64,
    addr: u64,
    len: u64,
    arg: u64,
) -> u64 {
    if op != CONNECT {
        return gate
            .net(op, handle, addr, len, arg)
            .unwrap_or(EFAULT.wrapping_neg());
    }
    if len != 6 {
        return EINVAL.wrapping_neg();
    }
    let Some(to) = bytes(gate, addr, 6) else {
        return EFAULT.wrapping_neg();
    };
    let address = [to[0], to[1], to[2], to[3]];
    let port = u16::from_be_bytes([to[4], to[5]]);
    gate.connect(address, port, arg)
        .unwrap_or(ENETUNREACH.wrapping_neg())
}
