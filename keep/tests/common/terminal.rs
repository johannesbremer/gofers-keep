//! `keep` at a pseudo-terminal, for the tests that need one.

use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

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
