//! A container at a terminal, and the signals that are sent to `keep`.
//!
//! The terminal of these tests is a pseudo-terminal of this machine: its
//! replica end is `keep`'s standard input, output and error, and the test
//! holds the master end, as a terminal program does. It types by writing
//! there and sees the screen by reading there.

mod common;
use common::AtTerminal;
use common::ask_to_end;
#[cfg(unix)]
use common::{handles_lines, window};
#[cfg(unix)]
use std::os::fd::AsRawFd;
use std::process::{Child, Command, Stdio};
use std::time::Duration;

/// The container's kernel.
fn kernel() -> String {
    common::gvisor()
        .join("kernel")
        .to_str()
        .unwrap()
        .to_string()
}

fn alpine() -> String {
    std::env::var("IMAGE_ALPINE")
        .expect("IMAGE_ALPINE is not set: run the tests inside `nix develop`")
}

/// A container that is started at a terminal has a terminal: a shell shows
/// its prompt, lines are echoed, the terminal has the size of the real one
/// and follows it, the interrupt key interrupts the command in the
/// foreground and not the shell, and the container ends as its shell does.
/// Afterwards the real terminal is as it was.
#[cfg(unix)]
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

/// The same at a console of Windows: the keys are the container's, its
/// terminal has the size of the console's window and follows it, the
/// interrupt key interrupts the command in the foreground and not the
/// shell, and the container ends as its shell does. Windows shows the
/// screen in its own way: words are looked for, not lines.
#[cfg(windows)]
#[test]
fn a_container_at_a_console_has_a_terminal() {
    let kernel = kernel();
    let mut t = AtTerminal::start(&["run", "--kernel", &kernel, &alpine()], 30, 100);
    // The prompt, without the space at its end: a console does not send
    // spaces that end a line.
    t.until("#");
    // The shell asks the terminal where the cursor is, and a console
    // answers, as a terminal does (a pseudo-terminal of a test does not).
    // BusyBox takes the answer for row 1 and column 5, where the first
    // prompt of a cleared screen ends, for the start of another key, and
    // drops it with whatever was typed in the next 50 ms. Nobody types
    // that fast.
    std::thread::sleep(Duration::from_millis(500));
    t.type_keys("tty; stty size; echo sum-$((6 * 7)); echo $TERM\r");
    let seen = t.until("xterm");
    for word in ["/dev/pts/0", "30 100", "sum-42"] {
        assert!(seen.contains(word), "no {word} in {seen:?}\n{}", t.sent());
    }
    // The window gets another size.
    t.resize(40, 120);
    std::thread::sleep(Duration::from_millis(500));
    t.type_keys("stty size\r");
    t.until("40 120");
    // The interrupt key ends the sleep, and the shell goes on.
    t.type_keys("sleep 1000\r");
    t.until("sleep 1000");
    std::thread::sleep(Duration::from_millis(500));
    t.type_keys("\x03");
    t.type_keys("echo went-$((5 + 4))-on\r");
    t.until("went-9-on");
    t.type_keys("exit 5\r");
    assert_eq!(t.end(), Some(5));
}

/// The interrupt key ends a program that does not read what is typed to
/// it, also when a line was typed to it before, and when the key comes in
/// one piece with what follows it. The line is dropped, as Linux drops
/// what was typed and not read when a key sends a signal.
#[test]
fn the_interrupt_key_does_not_wait_for_what_was_typed_before() {
    let kernel = kernel();
    let mut t = AtTerminal::start(&["run", "--kernel", &kernel, &alpine()], 30, 100);
    t.until("#");
    // The shell has asked where the cursor is; see the test of a console.
    std::thread::sleep(Duration::from_millis(500));
    t.type_keys("sleep 1000\r");
    t.until("sleep 1000");
    std::thread::sleep(Duration::from_millis(500));
    t.type_keys("echo typed-$((2 + 3))-ahead\r");
    t.until("ahead");
    std::thread::sleep(Duration::from_millis(500));
    t.type_keys("\x03echo went-$((5 + 4))-on\r");
    let seen = t.until("went-9-on");
    assert!(!seen.contains("typed-5-ahead"), "{seen:?}");
    t.type_keys("exit 6\r");
    assert_eq!(t.end(), Some(6));
}

/// What is typed at a console of Windows reaches the container, byte for
/// byte, and nothing else does when nothing was asked. A container that
/// asks the terminal where its cursor is gets the console's answer, and
/// then what is typed.
#[cfg(windows)]
#[test]
fn a_console_gives_a_container_what_was_typed() {
    let kernel = kernel();
    let script = "stty raw -echo; echo ready-1; \
        a=$(timeout 4 dd bs=1 count=64 2>/dev/null | od -An -tx1); \
        printf '\\033[6n'; echo ready-2; \
        b=$(timeout 4 dd bs=1 count=64 2>/dev/null | od -An -tx1); \
        stty sane; echo first: $a.; echo second: $b.; echo over";
    let mut t = AtTerminal::start(
        &["run", "--kernel", &kernel, &alpine(), "sh", "-c", script],
        30,
        100,
    );
    t.until("ready-1");
    std::thread::sleep(Duration::from_secs(1));
    t.type_keys("abcdefgh");
    t.until("ready-2");
    std::thread::sleep(Duration::from_secs(1));
    t.type_keys("ijklmnop");
    let seen = t.until("over");
    let line = "first: 61 62 63 64 65 66 67 68.";
    assert!(seen.contains(line), "no {line:?} in {seen:?}\n{}", t.sent());
    // ESC [ row ; column R, in digits, and then the keys.
    let second = seen.split("second: ").nth(1).unwrap_or("");
    let answer = second
        .strip_prefix("1b 5b ")
        .and_then(|rest| rest.split_once(" 52 69 6a 6b 6c 6d 6e 6f 70."))
        .map(|(place, _)| place.split(' ').collect::<Vec<_>>())
        .unwrap_or_default();
    let digits = |part: &[&str]| !part.is_empty() && part.iter().all(|d| ("30"..="39").contains(d));
    let place: Vec<&[&str]> = answer.split(|d| *d == "3b").collect();
    assert!(
        place.len() == 2 && digits(place[0]) && digits(place[1]),
        "no answer and keys in {seen:?}\n{}",
        t.sent()
    );
    assert_eq!(t.end(), Some(0));
}

/// `keep` with pipes, to send it signals: the child, and what it has
/// written so far.
fn piped(args: &[&str]) -> Child {
    common::to_be_asked(&mut Command::new(env!("CARGO_BIN_EXE_keep")))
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
    ask_to_end(&child);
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
    ask_to_end(&child);
    std::thread::sleep(Duration::from_secs(2));
    assert_eq!(child.try_wait().unwrap(), None, "the first signal ended it");
    ask_to_end(&child);
    assert_eq!(child.wait().unwrap().code(), Some(128 + 15));
}

/// A program by itself gets the signal too. With a handler for it the
/// program goes on, and its wait for input goes on after the handler;
/// without one the signal ends the program, as it does on Linux.
#[test]
fn a_signal_for_keep_is_the_programs() {
    let program = common::guests().join("waits");
    let program = program.to_str().unwrap();
    // On Windows a test can send the break key to one program, and the
    // interrupt key only to all at its console, itself among them.
    #[cfg(unix)]
    {
        use std::io::Read;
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
    }

    let mut child = piped(&[program]);
    output_until(&mut child, "ready\n");
    ask_to_end(&child);
    assert_eq!(child.wait().unwrap().code(), Some(128 + 15));
}
