//! A container at a terminal, and the signals that are sent to `keep`.
//!
//! The terminal of these tests is a pseudo-terminal of this machine: its
//! replica end is `keep`'s standard input, output and error, and the test
//! holds the master end, as a terminal program does. It types by writing
//! there and sees the screen by reading there.

mod common;
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::sync::OnceLock;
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

/// `keep` at a terminal.
struct AtTerminal {
    master: OwnedFd,
    replica: OwnedFd,
    child: Child,
    /// What was on the screen and has not been looked at yet.
    screen: String,
}

fn window(rows: u16, columns: u16) -> libc::winsize {
    libc::winsize {
        ws_row: rows,
        ws_col: columns,
        ws_xpixel: 0,
        ws_ypixel: 0,
    }
}

/// Whether the terminal handles lines itself, as it does when no program
/// has asked for every key.
fn handles_lines(terminal: &OwnedFd) -> bool {
    let mut settings: libc::termios = unsafe { core::mem::zeroed() };
    assert_eq!(
        unsafe { libc::tcgetattr(terminal.as_raw_fd(), &mut settings) },
        0
    );
    settings.c_lflag & libc::ICANON != 0
}

impl AtTerminal {
    /// Start `keep` with `args` at a terminal of `rows` by `columns`.
    fn start(args: &[&str], rows: u16, columns: u16) -> AtTerminal {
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

    fn type_keys(&self, keys: &str) {
        let n = unsafe { libc::write(self.master.as_raw_fd(), keys.as_ptr().cast(), keys.len()) };
        assert_eq!(n, keys.len() as isize);
    }

    /// Read the screen for up to `ms` milliseconds. Returns whether
    /// something came.
    fn look(&mut self, ms: i32) -> bool {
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
    fn until(&mut self, text: &str) -> String {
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
    fn end(&mut self) -> Option<i32> {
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

/// A container that is started at a terminal has a terminal: a shell shows
/// its prompt, lines are echoed, the terminal has the size of the real one
/// and follows it, the interrupt key interrupts the command in the
/// foreground and not the shell, and the container ends as its shell does.
/// Afterwards the real terminal is as it was.
#[test]
fn a_container_at_a_terminal_has_a_terminal() {
    let kernel = kernel();
    let mut t = AtTerminal::start(&["run", "--kernel", &kernel, &alpine()], 30, 100);
    assert!(handles_lines(&t.replica));
    // The image's command is a shell. Its prompt comes without a line end.
    t.until("# ");
    // While the container runs, every key is the container's.
    assert!(!handles_lines(&t.replica));
    t.type_keys("tty; stty size; echo sum-$((6 * 7)); echo $TERM\r");
    let seen = t.until("xterm\r\n");
    // What was typed is echoed, and each line ends as a terminal wants it.
    assert!(
        seen.contains("tty; stty size; echo sum-$((6 * 7))"),
        "{seen:?}"
    );
    assert!(
        seen.contains("\r\n/dev/pts/0\r\n30 100\r\nsum-42\r\n"),
        "{seen:?}"
    );
    // The window gets another size. The command in the foreground is
    // told, and the terminal has the new size.
    t.until("# ");
    t.type_keys(
        "sh -c 'trap \"echo resized; exit 0\" WINCH; echo waiting; while :; do sleep 0.2; done'\r",
    );
    t.until("\r\nwaiting\r\n");
    let size = window(42, 132);
    assert_eq!(
        unsafe { libc::ioctl(t.master.as_raw_fd(), libc::TIOCSWINSZ, &size) },
        0
    );
    unsafe { libc::kill(t.child.id() as i32, libc::SIGWINCH) };
    t.until("resized\r\n");
    t.until("# ");
    t.type_keys("stty size\r");
    t.until("\r\n42 132\r\n");
    // The interrupt key ends the sleep, and the shell goes on.
    t.until("# ");
    t.type_keys("sleep 1000\r");
    t.until("sleep 1000\r\n");
    std::thread::sleep(Duration::from_millis(500));
    t.type_keys("\x03");
    t.until("# ");
    t.type_keys("echo status-$?\r");
    t.until("\r\nstatus-130\r\n");
    // A line can be corrected before it is sent: the last key is taken
    // back.
    t.type_keys("echo wrong\x7f\x7f\x7f\x7f\x7fright\r");
    t.until("\r\nright\r\n");
    t.type_keys("exit 7\r");
    assert_eq!(t.end(), Some(7));
    assert!(handles_lines(&t.replica));
}

/// `keep` with pipes, to send it signals: the child, and what it has
/// written so far.
fn piped(args: &[&str]) -> Child {
    Command::new(env!("CARGO_BIN_EXE_keep"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap()
}

/// Read standard output of `child` until `text` has come.
fn output_until(child: &mut Child, text: &str) -> String {
    use std::io::Read;
    let out = child.stdout.as_mut().unwrap();
    let mut seen = String::new();
    let mut byte = [0u8; 1];
    while !seen.contains(text) {
        assert_eq!(out.read(&mut byte).unwrap(), 1, "ended after {seen:?}");
        seen.push(byte[0] as char);
    }
    seen
}

/// A signal that asks `keep` to end is the container's: its command gets
/// it and does with it what it likes.
#[test]
fn a_signal_for_keep_is_the_containers() {
    let kernel = kernel();
    let script = "trap 'echo caught; exit 5' TERM; echo ready; while :; do sleep 1; done";
    let mut child = piped(&["run", "--kernel", &kernel, &alpine(), "sh", "-c", script]);
    output_until(&mut child, "ready\n");
    unsafe { libc::kill(child.id() as i32, libc::SIGTERM) };
    assert_eq!(output_until(&mut child, "caught\n"), "caught\n");
    assert_eq!(child.wait().unwrap().code(), Some(5));
}

/// A command that ignores the signal goes on. The second signal ends
/// `keep`, whatever the container does.
#[test]
fn the_second_signal_ends_keep() {
    let kernel = kernel();
    let script = "trap '' TERM; echo ready; sleep 1000";
    let mut child = piped(&["run", "--kernel", &kernel, &alpine(), "sh", "-c", script]);
    output_until(&mut child, "ready\n");
    unsafe { libc::kill(child.id() as i32, libc::SIGTERM) };
    std::thread::sleep(Duration::from_secs(2));
    assert_eq!(child.try_wait().unwrap(), None, "the first signal ended it");
    unsafe { libc::kill(child.id() as i32, libc::SIGTERM) };
    assert_eq!(child.wait().unwrap().code(), Some(128 + 15));
}

/// A program by itself gets the signal too. With a handler for it the
/// program goes on, and its wait for input goes on after the handler;
/// without one the signal ends the program, as it does on Linux.
#[test]
fn a_signal_for_keep_is_the_programs() {
    use std::io::Read;
    let program = common::guests().join("waits");
    let program = program.to_str().unwrap();
    let mut child = piped(&[program]);
    output_until(&mut child, "ready\n");
    unsafe { libc::kill(child.id() as i32, libc::SIGINT) };
    std::thread::sleep(Duration::from_millis(500));
    assert_eq!(child.try_wait().unwrap(), None, "the interrupt ended it");
    // Its input ends.
    drop(child.stdin.take());
    let mut rest = String::new();
    child
        .stdout
        .as_mut()
        .unwrap()
        .read_to_string(&mut rest)
        .unwrap();
    assert_eq!(rest, "interrupts: 1\n");
    assert_eq!(child.wait().unwrap().code(), Some(0));

    let mut child = piped(&[program]);
    output_until(&mut child, "ready\n");
    unsafe { libc::kill(child.id() as i32, libc::SIGTERM) };
    assert_eq!(child.wait().unwrap().code(), Some(128 + 15));
}
