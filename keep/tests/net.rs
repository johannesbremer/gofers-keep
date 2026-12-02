//! The socket calls on real sockets of this machine, as a tenant makes
//! them: through the gate, which decides where a tenant may connect, to
//! the trusted host layer (`keep/src/net.rs`). What they do, and which
//! addresses are refused.

// Not on Windows yet: `keep` runs a program by itself there, and this
// needs what only a container needs.
#![cfg(unix)]

mod tenant;

use keep::net::{
    ACCEPT, CLOSE, CONNECT, DATAGRAMS, FINISH, OVER, READABLE, RECEIVE, SEND, STATE, STREAM, WAIT,
    WRITABLE, allow, publish,
};
use std::io::{Read, Write};
use std::net::{Ipv4Addr, TcpListener, TcpStream, UdpSocket};
use tenant::net as call;

const EBADF: u64 = -9i64 as u64;
const EAGAIN: u64 = -11i64 as u64;
const EINVAL: u64 = -22i64 as u64;
const ENETUNREACH: u64 = -101i64 as u64;
const ECONNREFUSED: u64 = -111i64 as u64;

/// The six bytes of an address and a port.
fn to(address: [u8; 4], port: u16) -> Vec<u8> {
    let mut b = address.to_vec();
    b.extend(port.to_be_bytes());
    b
}

fn connect(address: [u8; 4], port: u16, kind: u64) -> u64 {
    call(CONNECT, 0, &mut to(address, port), kind)
}

/// Wait for `handle` to be as `wanted`: what is the case then.
fn wait(handle: u64, wanted: u16) -> u16 {
    for _ in 0..5000 {
        let mut entry = (handle as u32).to_le_bytes().to_vec();
        entry.extend(wanted.to_le_bytes());
        entry.extend([0, 0]);
        if call(WAIT, 0, &mut entry, 0) == 1 {
            return u16::from_le_bytes([entry[6], entry[7]]);
        }
        std::thread::sleep(std::time::Duration::from_millis(1));
    }
    panic!("handle {handle} did not become ready");
}

fn error(result: u64) -> bool {
    (result as i64) < 0
}

#[test]
fn the_socket_calls() {
    let server = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    let port = server.local_addr().unwrap().port();

    // Without a network, nothing.
    assert_eq!(connect([127, 0, 0, 1], port, STREAM), ENETUNREACH);
    assert_eq!(connect([192, 0, 2, 1], 80, STREAM), ENETUNREACH);
    assert_eq!(call(SEND, 0, &mut [1], 0), ENETUNREACH);

    // A port of this machine for the tenant: its handle is 0.
    let free = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    let published = free.local_addr().unwrap().port();
    drop(free);
    assert_eq!(publish(Ipv4Addr::LOCALHOST, published).unwrap(), 0);

    // With a network, but without this machine's own loopback: not that,
    // in none of its addresses, and no address for many machines.
    allow(false);
    assert_eq!(connect([127, 0, 0, 1], port, STREAM), ENETUNREACH);
    assert_eq!(connect([127, 9, 9, 9], port, DATAGRAMS), ENETUNREACH);
    assert_eq!(connect([0, 0, 0, 0], port, STREAM), ENETUNREACH);
    assert_eq!(connect([224, 0, 0, 1], port, DATAGRAMS), ENETUNREACH);
    assert_eq!(connect([255, 255, 255, 255], port, DATAGRAMS), ENETUNREACH);
    // An address that is not six bytes, and a kind that is none.
    assert_eq!(call(CONNECT, 0, &mut [192, 0, 2, 1, 0], STREAM), EINVAL);
    assert_eq!(connect([192, 0, 2, 1], 80, 3), EINVAL);
    // Any other address is tried. Datagrams need nobody at the other end.
    let far = connect([192, 0, 2, 1], 9, DATAGRAMS);
    assert!(!error(far), "{}", far as i64);
    assert_eq!(call(CLOSE, far, &mut [], 0), 0);

    // With the loopback too: a stream to the server here.
    allow(true);
    let stream = connect([127, 0, 0, 1], port, STREAM);
    assert_eq!(stream, 1);
    assert_ne!(wait(stream, WRITABLE) & WRITABLE, 0);
    assert_eq!(call(STATE, stream, &mut [], 0), 0);
    let (mut other, _) = server.accept().unwrap();
    // Nothing to receive yet: the call does not wait.
    let mut memory = [0u8; 16];
    assert_eq!(call(RECEIVE, stream, &mut memory, 0), EAGAIN);
    other.write_all(b"to the tenant").unwrap();
    assert_eq!(wait(stream, READABLE), READABLE);
    assert_eq!(call(RECEIVE, stream, &mut memory, 0), 13);
    assert_eq!(&memory[..13], b"to the tenant");
    assert_eq!(call(SEND, stream, &mut b"from the tenant".to_vec(), 0), 15);
    // Nothing more will be sent: the other end sees the end, and can still
    // answer.
    assert_eq!(call(FINISH, stream, &mut [], 0), 0);
    let mut got = String::new();
    other.read_to_string(&mut got).unwrap();
    assert_eq!(got, "from the tenant");
    other.write_all(b"bye").unwrap();
    drop(other);
    assert_eq!(wait(stream, READABLE) & READABLE, READABLE);
    assert_eq!(call(RECEIVE, stream, &mut memory, 0), 3);
    assert_ne!(wait(stream, READABLE), 0);
    assert_eq!(call(RECEIVE, stream, &mut memory, 0), 0);
    assert_eq!(call(CLOSE, stream, &mut [], 0), 0);
    // The handle is nothing now.
    assert_eq!(call(SEND, stream, &mut [1], 0), EBADF);
    assert_eq!(call(CLOSE, stream, &mut [], 0), EBADF);
    assert_eq!(wait(stream, READABLE), OVER);

    // Nobody listens: connecting ends, and its state says how.
    drop(server);
    let refused = connect([127, 0, 0, 1], port, STREAM);
    assert!(!error(refused));
    assert_ne!(wait(refused, WRITABLE), 0);
    assert_eq!(call(STATE, refused, &mut [], 0), ECONNREFUSED);
    assert_eq!(call(CLOSE, refused, &mut [], 0), 0);

    // Datagrams to one address, and back from it.
    let peer = UdpSocket::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    let datagrams = connect([127, 0, 0, 1], peer.local_addr().unwrap().port(), DATAGRAMS);
    assert!(!error(datagrams));
    assert_eq!(call(SEND, datagrams, &mut b"one".to_vec(), 0), 3);
    let mut packet = [0u8; 16];
    let (n, from) = peer.recv_from(&mut packet).unwrap();
    assert_eq!(&packet[..n], b"one");
    peer.send_to(b"answer", from).unwrap();
    assert_eq!(wait(datagrams, READABLE), READABLE);
    assert_eq!(call(RECEIVE, datagrams, &mut memory, 0), 6);
    assert_eq!(&memory[..6], b"answer");
    // A stream's calls are not for datagrams.
    assert_eq!(call(STATE, datagrams, &mut [], 0), EBADF);
    assert_eq!(call(FINISH, datagrams, &mut [], 0), EBADF);
    assert_eq!(call(CLOSE, datagrams, &mut [], 0), 0);

    // The published port: connections that come in are the tenant's to
    // take. It is not a connection itself, and it stays.
    assert_eq!(call(ACCEPT, 0, &mut [], 0), EAGAIN);
    assert_eq!(call(SEND, 0, &mut [1], 0), EBADF);
    assert_eq!(call(CLOSE, 0, &mut [], 0), EBADF);
    assert_eq!(call(ACCEPT, 5, &mut [], 0), EBADF);
    let mut outside = TcpStream::connect((Ipv4Addr::LOCALHOST, published)).unwrap();
    assert_eq!(wait(0, READABLE), READABLE);
    let taken = call(ACCEPT, 0, &mut [], 0);
    assert!(!error(taken));
    assert_eq!(call(SEND, taken, &mut b"welcome".to_vec(), 0), 7);
    let mut got = [0u8; 7];
    outside.read_exact(&mut got).unwrap();
    assert_eq!(&got, b"welcome");
    assert_eq!(call(CLOSE, taken, &mut [], 0), 0);
    // An operation that is none.
    assert_eq!(call(99, 0, &mut [], 0), EINVAL);
    // A list to wait for that is longer than there can be sockets is no
    // list: what is noted of it for the host's wait is as long as it is.
    assert_eq!(call(WAIT, 0, &mut vec![0u8; 8 * 1025], 0), EINVAL);
    assert_ne!(call(WAIT, 0, &mut vec![0u8; 8 * 1024], 0), EINVAL);
}
