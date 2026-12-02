//! A container's network: what it reaches, and what reaches it.
//!
//! The servers of these tests are on this machine's own loopback, so that
//! the tests need no other machine. A container reaches that only if it is
//! allowed to (`--host-loopback`), at the address 10.0.2.2.

// Not on Windows yet: `keep` runs a program by itself there, and this
// needs what only a container needs.
#![cfg(unix)]

mod common;
use common::keep;
use std::io::{Read, Write};
use std::net::{Ipv4Addr, TcpListener, TcpStream, UdpSocket};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

/// The container's kernel, built once.
fn kernel() -> String {
    static KERNEL: OnceLock<String> = OnceLock::new();
    KERNEL
        .get_or_init(|| {
            let out = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("gvisor");
            assert!(
                std::env::var_os("GVISOR_SRC").is_some(),
                "GVISOR_SRC is not set: run the tests inside `nix develop`"
            );
            let build = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../gvisor/build.sh");
            let status = Command::new(build).arg(&out).status().unwrap();
            assert!(status.success(), "gvisor/build.sh failed");
            out.join("kernel").to_str().unwrap().to_string()
        })
        .clone()
}

fn alpine() -> String {
    std::env::var("IMAGE_ALPINE")
        .expect("IMAGE_ALPINE is not set: run the tests inside `nix develop`")
}

/// Run `script` in a shell of an Alpine container that was started with
/// `options`.
fn container(options: &[&str], script: &str) -> (Option<i32>, String, String) {
    let (kernel, alpine) = (kernel(), alpine());
    let mut args = vec!["run", "--kernel", &kernel];
    args.extend(options);
    args.extend([alpine.as_str(), "sh", "-c", script]);
    keep(&args)
}

/// What the server below sends for `GET /big`: bytes that are not all the
/// same, so that a piece in the wrong place shows.
fn big() -> Vec<u8> {
    (0..3_000_000u32)
        .map(|i| (i.wrapping_mul(2654435761) >> 24) as u8)
        .collect()
}

/// A server on this machine's loopback. It answers a request for `/` with
/// a greeting and one for `/big` with three million bytes, as HTTP; and to
/// anything else it reads to the end and says how many bytes came. Returns
/// its port and the count of connections it took.
fn server() -> (u16, Arc<AtomicUsize>) {
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    let port = listener.local_addr().unwrap().port();
    let taken = Arc::new(AtomicUsize::new(0));
    let count = taken.clone();
    std::thread::spawn(move || {
        for stream in listener.incoming() {
            let Ok(mut stream) = stream else { continue };
            count.fetch_add(1, Ordering::SeqCst);
            std::thread::spawn(move || {
                let mut first = [0u8; 4];
                if stream.read_exact(&mut first).is_err() {
                    return;
                }
                if &first == b"GET " {
                    let mut request = Vec::new();
                    let mut byte = [0u8; 1];
                    while !request.ends_with(b"\r\n\r\n")
                        && stream.read(&mut byte).unwrap_or(0) == 1
                    {
                        request.push(byte[0]);
                    }
                    let body = if request.starts_with(b"/big ") {
                        big()
                    } else {
                        b"Hello from the host!\n".to_vec()
                    };
                    let head = format!("HTTP/1.0 200 OK\r\nContent-Length: {}\r\n\r\n", body.len());
                    let _ = stream.write_all(head.as_bytes());
                    let _ = stream.write_all(&body);
                } else {
                    let mut rest = Vec::new();
                    let _ = stream.read_to_end(&mut rest);
                    let _ = writeln!(stream, "{} bytes came", 4 + rest.len());
                }
            });
        }
    });
    (port, taken)
}

/// A container has a network of its own kind: an interface with an
/// address, a route out, and the servers to ask for names that it was
/// told. Without a network it has its loopback alone, which works.
#[test]
fn a_container_has_an_interface() {
    let (code, out, err) = container(
        &["--dns", "192.0.2.53", "--hostname", "box"],
        "ip -o -4 addr | awk '{print $2, $4}'; ip route; cat /etc/resolv.conf; \
         grep box /etc/hosts; cat /etc/hostname",
    );
    assert_eq!((code, err.as_str()), (Some(0), ""), "{out}");
    assert_eq!(
        out,
        "lo 127.0.0.1/8\neth0 10.0.2.100/24\ndefault dev eth0 scope link \n\
         127.0.0.0/8 dev lo scope link \nnameserver 192.0.2.53\n10.0.2.100\tbox\nbox\n"
    );
    let (code, out, err) = container(
        &["--network", "none"],
        "ip -o -4 addr | awk '{print $2, $4}'; ip route; \
         wget -T 2 -qO- http://192.0.2.1/ 2>&1; echo status $?; \
         (echo within | nc -l -p 7000 >/dev/null &) ; sleep 1; nc -w 2 127.0.0.1 7000",
    );
    assert_eq!((code, err.as_str()), (Some(0), ""), "{out}");
    assert_eq!(
        out,
        "lo 127.0.0.1/8\n127.0.0.0/8 dev lo scope link \n\
         wget: can't connect to remote host (192.0.2.1): Network unreachable\nstatus 1\nwithin\n"
    );
}

/// A container reaches a server outside it: a small answer, a large one
/// that comes whole and in order, and a large amount sent, whose end the
/// server sees before it answers.
#[test]
fn a_container_reaches_a_server() {
    let (port, _) = server();
    let (code, out, err) = container(
        &["--host-loopback"],
        &format!(
            "wget -qO- http://10.0.2.2:{port}/; \
             wget -qO- http://10.0.2.2:{port}/big | sha256sum | cut -c1-64; \
             head -c 2000000 /dev/zero | nc 10.0.2.2 {port}"
        ),
    );
    assert_eq!((code, err.as_str()), (Some(0), ""), "{out}");
    // The sum of the large answer, computed here by the same program.
    let mut sum = Command::new("shasum")
        .args(["-a", "256"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    sum.stdin.take().unwrap().write_all(&big()).unwrap();
    let sum = String::from_utf8(sum.wait_with_output().unwrap().stdout).unwrap();
    assert_eq!(
        out,
        format!("Hello from the host!\n{}\n2000000 bytes came\n", &sum[..64])
    );
}

/// This machine's own loopback is not a container's to reach, unless it
/// was allowed: the address that stands for it refuses, and 127.0.0.1 in
/// a container is the container itself.
#[test]
fn a_container_does_not_reach_this_machines_loopback() {
    let (port, taken) = server();
    let (code, out, err) = container(
        &[],
        &format!(
            "wget -T 5 -qO- http://10.0.2.2:{port}/ 2>&1; echo status $?; \
             wget -T 5 -qO- http://127.0.0.1:{port}/ 2>&1; echo status $?"
        ),
    );
    assert_eq!((code, err.as_str()), (Some(0), ""), "{out}");
    assert_eq!(
        out,
        "wget: can't connect to remote host (10.0.2.2): Connection refused\nstatus 1\n\
         wget: can't connect to remote host (127.0.0.1): Connection refused\nstatus 1\n"
    );
    assert_eq!(taken.load(Ordering::SeqCst), 0);
}

/// Datagrams go out and their answers come back.
#[test]
fn a_container_exchanges_datagrams() {
    let peer = UdpSocket::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    let port = peer.local_addr().unwrap().port();
    std::thread::spawn(move || {
        let mut packet = [0u8; 1500];
        while let Ok((n, from)) = peer.recv_from(&mut packet) {
            let mut answer = b"answer to ".to_vec();
            answer.extend(&packet[..n]);
            let _ = peer.send_to(&answer, from);
        }
    });
    let (code, out, err) = container(
        &["--host-loopback"],
        &format!("echo question | nc -u -w 2 10.0.2.2 {port}"),
    );
    assert_eq!((code, err.as_str()), (Some(0), ""), "{out}");
    assert_eq!(out, "answer to question\n");
}

/// A port of this machine that was opened for a container: what connects
/// there is connected to the container's port, both ways.
#[test]
fn a_port_of_a_container_is_published() {
    let free = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    let port = free.local_addr().unwrap().port();
    drop(free);
    let (kernel, alpine) = (kernel(), alpine());
    let mut child = Command::new(env!("CARGO_BIN_EXE_keep"))
        .args([
            "run",
            "--kernel",
            &kernel,
            "--publish",
            &format!("{port}:8080"),
            &alpine,
        ])
        .args(["sh", "-c", "echo from the container | nc -l -p 8080"])
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    // The port is open before the container listens: until it does, a
    // connection is taken and ended.
    let start = Instant::now();
    let got = Arc::new(Mutex::new(String::new()));
    let mut probed = false;
    loop {
        if start.elapsed() > Duration::from_secs(120) || child.try_wait().unwrap().is_some() {
            let _ = child.kill();
            let output = child.wait_with_output().unwrap();
            panic!(
                "no answer. keep ended with {:?} and wrote {:?} and {:?}",
                output.status.code(),
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
        }
        // Not even open yet, while keep starts.
        let Ok(mut stream) = TcpStream::connect((Ipv4Addr::LOCALHOST, port)) else {
            std::thread::sleep(Duration::from_millis(50));
            continue;
        };
        // Connections that go away at once, before anyone has taken them,
        // do not keep the port from taking the next one. (On the socket
        // for commands such a connection made the container stop taking
        // any, `keep/tests/exec.rs`. On a port it was not seen to.)
        if !probed {
            probed = true;
            for _ in 0..30 {
                drop(TcpStream::connect((Ipv4Addr::LOCALHOST, port)));
            }
        }
        let _ = stream.write_all(b"from outside\n");
        let _ = stream.shutdown(std::net::Shutdown::Write);
        let mut answer = String::new();
        let _ = stream.read_to_string(&mut answer);
        if !answer.is_empty() {
            *got.lock().unwrap() = answer;
            break;
        }
        std::thread::sleep(Duration::from_millis(200));
    }
    assert_eq!(*got.lock().unwrap(), "from the container\n");
    let output = child.wait_with_output().unwrap();
    assert_eq!(
        (
            output.status.code(),
            String::from_utf8_lossy(&output.stdout).as_ref(),
            String::from_utf8_lossy(&output.stderr).as_ref()
        ),
        (Some(0), "from outside\n", "")
    );
}
