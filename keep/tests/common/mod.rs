//! What the tests with guest programs share.
#![allow(dead_code)]

use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::path::PathBuf;
use std::process::{Child, Command, Output, Stdio};
use std::sync::OnceLock;
use std::time::{Duration, Instant};

/// Build the guest programs once and give the directory they are in.
pub fn guests() -> &'static PathBuf {
    static DIR: OnceLock<PathBuf> = OnceLock::new();
    DIR.get_or_init(|| {
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
        let out = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("guests");
        assert!(
            std::env::var_os("GUEST_CC").is_some() && std::env::var_os("GUEST_GO").is_some(),
            "GUEST_CC or GUEST_GO is not set: run the tests inside `nix develop`"
        );
        let status = Command::new(root.join("guest/build.sh"))
            .arg(&out)
            .status()
            .unwrap();
        assert!(status.success(), "guest/build.sh failed");
        out
    })
}

pub fn run(name: &str) -> (Option<i32>, String, String) {
    keep(&[guests().join(name).to_str().unwrap()])
}

/// Run `keep` with these arguments: its exit status, and what it wrote to
/// standard output and standard error.
pub fn keep(args: &[&str]) -> (Option<i32>, String, String) {
    keep_with_input(args, "")
}

/// As `keep`, with `input` as its standard input.
pub fn keep_with_input(args: &[&str], input: &str) -> (Option<i32>, String, String) {
    use std::io::Write;
    let mut child = Command::new(env!("CARGO_BIN_EXE_keep"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    // The input is short: it fits into the pipe, and the pipe ends here.
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    let Output {
        status,
        stdout,
        stderr,
    } = child.wait_with_output().unwrap();
    (
        status.code(),
        String::from_utf8(stdout).unwrap(),
        String::from_utf8(stderr).unwrap(),
    )
}

/// `keep` at a terminal.
pub struct AtTerminal {
    pub master: OwnedFd,
    pub replica: OwnedFd,
    pub child: Child,
    /// What was on the screen and has not been looked at yet.
    pub screen: String,
}

pub fn window(rows: u16, columns: u16) -> libc::winsize {
    libc::winsize {
        ws_row: rows,
        ws_col: columns,
        ws_xpixel: 0,
        ws_ypixel: 0,
    }
}

/// Whether the terminal handles lines itself, as it does when no program
/// has asked for every key.
pub fn handles_lines(terminal: &OwnedFd) -> bool {
    let mut settings: libc::termios = unsafe { core::mem::zeroed() };
    assert_eq!(
        unsafe { libc::tcgetattr(terminal.as_raw_fd(), &mut settings) },
        0
    );
    settings.c_lflag & libc::ICANON != 0
}

impl AtTerminal {
    /// Start `keep` with `args` at a terminal of `rows` by `columns`.
    pub fn start(args: &[&str], rows: u16, columns: u16) -> AtTerminal {
        AtTerminal::start_with(args, &[], rows, columns)
    }

    /// The same, with more variables in `keep`'s environment.
    pub fn start_with(args: &[&str], env: &[(&str, &str)], rows: u16, columns: u16) -> AtTerminal {
        let (mut master, mut replica) = (0, 0);
        let size = window(rows, columns);
        let made = unsafe {
            libc::openpty(
                &mut master,
                &mut replica,
                core::ptr::null_mut(),
                core::ptr::null_mut(),
                &size as *const _ as *mut _,
            )
        };
        assert_eq!(made, 0, "no pseudo-terminal");
        let (master, replica) =
            unsafe { (OwnedFd::from_raw_fd(master), OwnedFd::from_raw_fd(replica)) };
        let end = || Stdio::from(replica.try_clone().unwrap());
        let child = Command::new(env!("CARGO_BIN_EXE_keep"))
            .args(args)
            .envs(env.iter().copied())
            .stdin(end())
            .stdout(end())
            .stderr(end())
            .spawn()
            .unwrap();
        AtTerminal {
            master,
            replica,
            child,
            screen: String::new(),
        }
    }

    pub fn type_keys(&self, keys: &str) {
        let n = unsafe { libc::write(self.master.as_raw_fd(), keys.as_ptr().cast(), keys.len()) };
        assert_eq!(n, keys.len() as isize);
    }

    /// Read the screen for up to `ms` milliseconds. Returns whether
    /// something came.
    pub fn look(&mut self, ms: i32) -> bool {
        let mut p = libc::pollfd {
            fd: self.master.as_raw_fd(),
            events: libc::POLLIN,
            revents: 0,
        };
        if unsafe { libc::poll(&mut p, 1, ms) } <= 0 {
            return false;
        }
        let mut bytes = [0u8; 4096];
        let n = unsafe { libc::read(p.fd, bytes.as_mut_ptr().cast(), bytes.len()) };
        if n <= 0 {
            return false;
        }
        self.screen
            .push_str(&String::from_utf8_lossy(&bytes[..n as usize]));
        true
    }

    /// Wait until `text` is on the screen, and give what came up to its
    /// end. What follows it stays for the next look.
    pub fn until(&mut self, text: &str) -> String {
        let start = Instant::now();
        loop {
            if let Some(at) = self.screen.find(text) {
                let rest = self.screen.split_off(at + text.len());
                return std::mem::replace(&mut self.screen, rest);
            }
            assert!(
                start.elapsed() < Duration::from_secs(120),
                "{text:?} did not come. On the screen: {:?}",
                self.screen
            );
            self.look(1000);
        }
    }

    /// Wait for `keep` to end: its exit status.
    pub fn end(&mut self) -> Option<i32> {
        let start = Instant::now();
        loop {
            if let Some(status) = self.child.try_wait().unwrap() {
                return status.code();
            }
            assert!(
                start.elapsed() < Duration::from_secs(120),
                "keep did not end. On the screen: {:?}",
                self.screen
            );
            self.look(100);
        }
    }
}
