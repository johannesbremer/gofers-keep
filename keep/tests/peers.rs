//! The host layer's connection to a container of the tenant's network
//! (`networks::to`), against a container that takes no connections. A
//! test program of its own: it says where `keep` keeps things for the
//! whole process.
#![cfg(unix)]

use std::os::unix::fs::PermissionsExt;
use std::os::unix::net::UnixListener;
use std::path::PathBuf;
use std::time::{Duration, Instant};

/// A member of the network that never takes a connection holds nobody
/// up: connections to it are made while it has room for them, and after
/// that there are none, at once. And a number that is no member's, or a
/// member that does not run, is nothing to connect to.
#[test]
fn a_member_that_takes_no_connections_holds_nobody_up() {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("peers");
    let _ = std::fs::remove_dir_all(&dir);
    let network = dir.join("networks/inner");
    std::fs::create_dir_all(&network).unwrap();
    std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700)).unwrap();
    // No other thread of this program reads the environment.
    unsafe { std::env::set_var("KEEP_DIR", &dir) };
    keep::more_descriptors();
    std::fs::write(network.join("2"), "full\nwith-another-name\n").unwrap();
    std::fs::write(network.join("3"), "gone\n").unwrap();
    std::fs::write(network.join("4"), "../full\n").unwrap();
    let _listener = UnixListener::bind(dir.join("full.socket")).unwrap();

    let start = Instant::now();
    let mut made = Vec::new();
    let refused = loop {
        match keep::networks::to(&network, "inner", 2, 80) {
            Some(stream) => made.push(stream),
            None => break true,
        }
        if made.len() > 20_000 {
            break false;
        }
    };
    assert!(refused, "{} connections were made", made.len());
    assert!(!made.is_empty());
    assert!(
        start.elapsed() < Duration::from_secs(20),
        "{:?}",
        start.elapsed()
    );
    // What was said on a connection that was made: what it is for.
    use std::io::Read;
    let (mut taken, _) = _listener.accept().unwrap();
    let mut said = [0u8; 12];
    taken.read_exact(&mut said).unwrap();
    assert_eq!(&said, b"C\x07\0\0\0\x50\0inner");

    for none in [0, 1, 3, 4, 5, 255] {
        assert!(
            keep::networks::to(&network, "inner", none, 80).is_none(),
            "{none}"
        );
    }
}
