//! The calls on files and sockets as a tenant's kernel makes them: taken
//! apart by the supervisor (`supervisor::calls`), checked by the gate,
//! and done by the host layer. So the tests of the host layer's calls are
//! tests of what a tenant can reach, and not of a function that a tenant
//! never calls.

use checker::gate::Gate;
use keep::host::{HostLayer, PAGE};
use std::sync::Mutex;

/// The sandbox of the test's tenant.
static GATE: Mutex<Option<Gate<HostLayer>>> = Mutex::new(None);

/// Where the memory of a call lies in the tenant's region, and how much
/// of it there is.
const AT: u64 = 16 * PAGE;
const ROOM: u64 = 64 * PAGE;

/// Make the call `make` with `memory` as its memory: copied into the
/// tenant's region, and copied back afterwards.
fn with(memory: &mut [u8], make: impl FnOnce(&mut Gate<HostLayer>, u64, u64) -> u64) -> u64 {
    let mut gate = GATE.lock().unwrap_or_else(|e| e.into_inner());
    let gate = gate.get_or_insert_with(|| {
        let mut gate = Gate::setup(HostLayer::new(), 0).expect("a sandbox");
        assert!(gate.map(AT, ROOM));
        gate
    });
    assert!(memory.len() as u64 <= ROOM);
    let host = (gate.layout().base + AT) as *mut u8;
    unsafe { core::ptr::copy_nonoverlapping(memory.as_ptr(), host, memory.len()) };
    let result = make(gate, AT, memory.len() as u64);
    unsafe { core::ptr::copy_nonoverlapping(host, memory.as_mut_ptr(), memory.len()) };
    result
}

/// A call on the tenant's files.
#[allow(dead_code)]
pub fn file(op: u32, handle: u64, memory: &mut [u8], arg: u64) -> u64 {
    with(memory, |gate, addr, len| {
        supervisor::calls::file(gate, op, handle, addr, len, arg)
    })
}

/// A call on the tenant's sockets.
#[allow(dead_code)]
pub fn net(op: u32, handle: u64, memory: &mut [u8], arg: u64) -> u64 {
    with(memory, |gate, addr, len| {
        supervisor::calls::net(gate, op, handle, addr, len, arg)
    })
}
