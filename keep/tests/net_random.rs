//! The socket calls, through the gate to the trusted host layer
//! (`keep/src/net.rs`), under calls made at random, for a tenant with a network: it connects to nothing of this
//! machine's own, and to no address that is for many machines.
//!
//! The addresses tried here are only such as must be refused. A test
//! that tried others would send packets to machines of strangers.

// Not on Windows yet: `keep` runs a program by itself there, and this
// needs what only a container needs.
#![cfg(unix)]

mod tenant;

use keep::net::{CONNECT, DATAGRAMS, STREAM, WAIT, allow};
use std::net::{Ipv4Addr, TcpListener, UdpSocket};
use std::time::{Duration, Instant};
use tenant::net as call;

struct XorShift(u64);

impl XorShift {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

#[test]
fn calls_at_random_connect_to_nothing_of_this_machine() {
    // Something to connect to, if a call got there.
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    listener.set_nonblocking(true).unwrap();
    let datagrams = UdpSocket::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    datagrams.set_nonblocking(true).unwrap();
    let ports = [
        listener.local_addr().unwrap().port(),
        datagrams.local_addr().unwrap().port(),
    ];
    // A network, without this machine's loopback.
    allow(false);

    let start = Instant::now();
    let mut rng = XorShift(0x2545_f491_4f6c_dd1d);
    for _ in 0..300_000 {
        let op = if rng.below(2) == 0 {
            CONNECT
        } else {
            rng.below(12) as u32
        };
        // An address that is refused: this machine's own, none at all, or
        // one for many machines.
        let first = match rng.below(4) {
            0 => 127,
            1 => 0,
            2 => 224 + rng.below(32) as u8,
            _ => [127, 0, 255][rng.below(3) as usize],
        };
        let rest = if rng.below(2) == 0 {
            [0, 0, 1]
        } else {
            [rng.next() as u8, rng.next() as u8, rng.next() as u8]
        };
        let port = if rng.below(2) == 0 {
            ports[rng.below(2) as usize]
        } else {
            rng.next() as u16
        };
        let mut memory = vec![
            first,
            rest[0],
            rest[1],
            rest[2],
            (port >> 8) as u8,
            port as u8,
        ];
        // Sometimes more or less than an address.
        match rng.below(12) {
            0 => memory.truncate(rng.below(6) as usize),
            1 => memory.extend([0u8; 10]),
            _ => {}
        }
        let handle = if rng.below(4) == 0 {
            rng.next()
        } else {
            rng.below(8)
        };
        let arg = match rng.below(4) {
            0 => rng.next(),
            1 => DATAGRAMS,
            _ => STREAM,
        };
        let result = call(op, handle, &mut memory, arg);
        // No call gives a socket: there is none to begin with, and none
        // is made for these addresses. Only the wait counts what is
        // ready, and a handle for nothing counts as over.
        if op != WAIT {
            assert!(
                (result as i64) < 0,
                "call {op} on {handle} with {memory:?} and {arg:#x} gave {result:#x}"
            );
        }
    }
    // No call waited.
    assert!(start.elapsed() < Duration::from_secs(60));
    // And nothing arrived.
    assert!(listener.accept().is_err());
    let mut buf = [0u8; 16];
    assert!(datagrams.recv_from(&mut buf).is_err());
}
