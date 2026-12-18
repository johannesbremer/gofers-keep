//! A second command in a container that runs (`keep exec`), and the names
//! by which containers are found (`--name`, `keep ps`).

mod common;
use common::AtTerminal;
#[cfg(unix)]
use common::{handles_lines, window};
use std::io::{Read, Write};
#[cfg(unix)]
use std::os::fd::AsRawFd;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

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

/// A new directory for the sockets of a test's containers, the user's
/// alone. On Windows `keep` makes it so itself: one that is made here
/// lets in whom the directory around it lets in.
fn sockets(test: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(test);
    let _ = std::fs::remove_dir_all(&dir);
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700)).unwrap();
    }
    dir
}

/// Let others into the directory `dir`.
fn open_to_others(dir: &Path) {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(dir, std::fs::Permissions::from_mode(0o755)).unwrap();
    }
    // Everyone, by the name the system has for them in every language.
    #[cfg(windows)]
    assert!(
        Command::new("icacls.exe")
            .arg(dir)
            .args(["/grant", "*S-1-1-0:(OI)(CI)R"])
            .output()
            .unwrap()
            .status
            .success()
    );
}

/// How many files a `keep` leaves that is ended without a chance to take
/// anything away: its socket and its lock's file. Windows takes the
/// lock's file away itself.
const LEFT: usize = if cfg!(windows) { 1 } else { 2 };

fn keep(dir: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_keep"));
    command.env("KEEP_DIR", dir);
    command
}

/// A container that runs `script` until its standard input ends, started
/// with `more` options. It has said "started" when this returns.
fn container(dir: &Path, more: &[&str], script: &str) -> Child {
    let mut child = keep(dir)
        .args(["run", "--kernel", &kernel(), "--network", "none"])
        .args(more)
        .args([alpine().as_str(), "sh", "-c", script])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    until(&mut child, "started\n");
    child
}

/// Read standard output of `child` until `text` has come.
fn until(child: &mut Child, text: &str) -> String {
    let out = child.stdout.as_mut().unwrap();
    let mut seen = String::new();
    let mut byte = [0u8; 1];
    while !seen.contains(text) {
        if out.read(&mut byte).unwrap() != 1 {
            let mut err = String::new();
            let _ = child.stderr.as_mut().unwrap().read_to_string(&mut err);
            panic!("ended after {seen:?}, before {text:?}. Errors: {err}");
        }
        seen.push(byte[0] as char);
    }
    seen
}

/// `keep exec` with these arguments and this input: its status, and what
/// it wrote to standard output and standard error.
fn exec(dir: &Path, args: &[&str], input: &[u8]) -> (Option<i32>, Vec<u8>, String) {
    let mut child = keep(dir)
        .arg("exec")
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    // The input from a thread of its own: what the command writes is read
    // meanwhile.
    let mut to = child.stdin.take().unwrap();
    let input = input.to_vec();
    let writer = std::thread::spawn(move || {
        let _ = to.write_all(&input);
    });
    let out = child.wait_with_output().unwrap();
    writer.join().unwrap();
    (
        out.status.code(),
        out.stdout,
        String::from_utf8(out.stderr).unwrap(),
    )
}

fn text(dir: &Path, args: &[&str]) -> (Option<i32>, String, String) {
    let (code, out, err) = exec(dir, args, b"");
    (code, String::from_utf8(out).unwrap(), err)
}

fn names(dir: &Path) -> String {
    let out = keep(dir).arg("ps").output().unwrap();
    assert!(out.status.success());
    String::from_utf8(out.stdout).unwrap()
}

/// A second command is a process of the container beside the first: it
/// sees the first, has the container's files, environment, directory and
/// user unless it is told otherwise, gets its standard input and gives its
/// standard output and error, each for itself, and `keep exec` ends with
/// its status. The first command goes on.
#[test]
fn a_second_command_runs_in_the_container() {
    let dir = sockets("exec-runs");
    let mut first = container(
        &dir,
        &["--name", "one", "--env", "FROM=run", "--workdir", "/srv"],
        "echo first > /tmp/made; echo started; read line; echo over $(cat /tmp/more)",
    );
    assert_eq!(names(&dir), "one\n");

    // Beside the first command, with what the container was started with.
    assert_eq!(
        text(
            &dir,
            &["one", "sh", "-c", "cat /tmp/made; echo $FROM $(pwd) $(id -u) $(hostname); ps -o pid,args | grep read | grep -v grep"]
        ),
        (
            Some(0),
            "first\nrun /srv 0 container\n    1 sh -c echo first > /tmp/made; echo started; read line; echo over $(cat /tmp/more)\n".into(),
            String::new()
        )
    );
    // Told otherwise.
    assert_eq!(
        text(
            &dir,
            &[
                "--env",
                "FROM=exec",
                "--env",
                "MORE=too",
                "--workdir",
                "/tmp",
                "--user",
                "1000:1000",
                "one",
                "sh",
                "-c",
                "echo $FROM $MORE $(pwd) $(id -u):$(id -g)"
            ]
        ),
        (Some(0), "exec too /tmp 1000:1000\n".into(), String::new())
    );
    // Its status, its two outputs, and what it leaves for the first.
    assert_eq!(
        text(
            &dir,
            &[
                "one",
                "sh",
                "-c",
                "echo out; echo err >&2; echo more > /tmp/more; exit 7"
            ]
        ),
        (Some(7), "out\n".into(), "err\n".into())
    );
    // Its input, to its end, and a lot of it both ways.
    let (code, out, err) = exec(
        &dir,
        &["one", "sh", "-c", "wc -l; echo counted >&2"],
        b"one\ntwo\nthree\n",
    );
    assert_eq!(
        (code, out.as_slice(), err.as_str()),
        (Some(0), &b"3\n"[..], "counted\n")
    );
    let much: Vec<u8> = (0..1_500_000u32)
        .map(|i| (i * 31 + i / 253) as u8)
        .collect();
    let (code, out, err) = exec(&dir, &["one", "cat"], &much);
    assert_eq!((code, err.as_str()), (Some(0), ""));
    assert!(
        out == much,
        "{} bytes came back of {}",
        out.len(),
        much.len()
    );
    // A command that does not read its input does not hold up its output.
    let (code, out, _) = exec(
        &dir,
        &["one", "sh", "-c", "head -c 300000 /dev/zero"],
        &much,
    );
    assert_eq!((code, out.len()), (Some(0), 300000));

    // A command that is over before its input is: its status all the
    // same, and not that the connection ended.
    for _ in 0..10 {
        let (code, _, err) = exec(&dir, &["one", "sh", "-c", "exit 3"], &much);
        assert_eq!((code, err.as_str()), (Some(3), ""));
    }

    // Ended by a signal: as a shell says it. No such program. No command.
    assert_eq!(text(&dir, &["one", "sh", "-c", "kill -9 $$"]).0, Some(137));
    assert_eq!(
        text(&dir, &["one", "no-such-program"]),
        (
            Some(127),
            String::new(),
            "keep: no-such-program: no such program in the container\n".into()
        )
    );
    assert_eq!(
        text(&dir, &["--user", "nobody-there", "one", "true"]).0,
        Some(125)
    );
    assert_eq!(
        keep(&dir)
            .args(["exec", "one"])
            .output()
            .unwrap()
            .status
            .code(),
        Some(2)
    );

    // The first command goes on, and ends when it likes.
    first.stdin.as_mut().unwrap().write_all(b"\n").unwrap();
    assert_eq!(until(&mut first, "over more\n"), "over more\n");
    assert_eq!(first.wait().unwrap().code(), Some(0));
    assert_eq!(names(&dir), "");
    assert_eq!(
        text(&dir, &["one", "true"]),
        (
            Some(125),
            String::new(),
            "keep: no container with the name one is running\n".into()
        )
    );
}

/// `keep exec` at a terminal: the command has a terminal of its own, of
/// that size, which follows the window; the interrupt key is the
/// command's; and the terminal is as it was afterwards.
#[cfg(unix)]
#[test]
fn a_second_command_at_a_terminal_has_one() {
    let dir = sockets("exec-terminal");
    let mut first = container(&dir, &["--name", "shell"], "echo started; read line");
    let env = [("KEEP_DIR", dir.to_str().unwrap())];
    let mut t = AtTerminal::start_with(&["exec", "shell", "sh"], &env, 33, 111);
    t.until("# ");
    assert!(!handles_lines(&t.replica));
    t.type_keys("tty; stty size; echo $TERM\r");
    let seen = t.until("xterm\r\n");
    assert!(seen.contains("\r\n/dev/pts/0\r\n33 111\r\n"), "{seen:?}");
    // The window gets another size.
    t.until("# ");
    let size = window(40, 120);
    assert_eq!(
        unsafe { libc::ioctl(t.master.as_raw_fd(), libc::TIOCSWINSZ, &size) },
        0
    );
    unsafe { libc::kill(t.child.id() as i32, libc::SIGWINCH) };
    std::thread::sleep(Duration::from_millis(500));
    t.type_keys("stty size\r");
    t.until("\r\n40 120\r\n");
    // The interrupt key ends the sleep, and the shell goes on.
    t.until("# ");
    t.type_keys("sleep 1000\r");
    t.until("sleep 1000\r\n");
    std::thread::sleep(Duration::from_millis(500));
    t.type_keys("\x03");
    t.until("# ");
    t.type_keys("exit 5\r");
    assert_eq!(t.end(), Some(5));
    assert!(handles_lines(&t.replica));
    // The first command had no terminal and has none.
    first.stdin.as_mut().unwrap().write_all(b"\n").unwrap();
    assert_eq!(first.wait().unwrap().code(), Some(0));
}

/// The same at a console of Windows, where words are looked for and not
/// lines.
#[cfg(windows)]
#[test]
fn a_second_command_at_a_console_has_a_terminal() {
    let dir = sockets("exec-terminal");
    let mut first = container(&dir, &["--name", "shell"], "echo started; read line");
    let env = [("KEEP_DIR", dir.to_str().unwrap())];
    let mut t = AtTerminal::start_with(&["exec", "shell", "sh"], &env, 33, 111);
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
    t.type_keys("tty; stty size; echo $TERM\r");
    let seen = t.until("xterm");
    for word in ["/dev/pts/0", "33 111"] {
        assert!(seen.contains(word), "no {word} in {seen:?}");
    }
    t.resize(40, 120);
    std::thread::sleep(Duration::from_millis(500));
    t.type_keys("stty size\r");
    t.until("40 120");
    t.type_keys("sleep 1000\r");
    t.until("sleep 1000");
    std::thread::sleep(Duration::from_millis(500));
    t.type_keys("\x03");
    t.type_keys("echo went-$((5 + 4))-on\r");
    t.until("went-9-on");
    t.type_keys("exit 5\r");
    assert_eq!(t.end(), Some(5));
    // The first command had no terminal and has none.
    first.stdin.as_mut().unwrap().write_all(b"\n").unwrap();
    assert_eq!(first.wait().unwrap().code(), Some(0));
}

/// A signal for `keep exec` is the command's. And when the container ends,
/// its commands end with it, and `keep exec` says so.
#[test]
fn signals_and_the_end_of_the_container_reach_a_second_command() {
    let dir = sockets("exec-signals");
    let mut first = container(&dir, &["--name", "box"], "echo started; read line");
    let start = |script: &str| {
        let mut child = common::to_be_asked(&mut keep(&dir))
            .args(["exec", "box", "sh", "-c", script])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        until(&mut child, "ready\n");
        child
    };
    let mut second =
        start("trap 'echo caught; exit 5' TERM; echo ready; while :; do sleep 1; done");
    common::ask_to_end(&second);
    assert_eq!(until(&mut second, "caught\n"), "caught\n");
    assert_eq!(second.wait().unwrap().code(), Some(5));

    let second = start("echo ready; sleep 1000");
    first.stdin.as_mut().unwrap().write_all(b"\n").unwrap();
    assert_eq!(first.wait().unwrap().code(), Some(0));
    let out = second.wait_with_output().unwrap();
    assert_eq!(out.status.code(), Some(137));
    assert_eq!(
        String::from_utf8(out.stderr).unwrap(),
        "keep: the container ended\n"
    );
}

/// Containers are found by their names: the one given, or the number of
/// the `keep` process. No two that run have the same name; a name is a
/// file's name and nothing else; a container whose every run is the same
/// takes no commands; and the directory with the sockets is the user's
/// alone.
#[test]
fn containers_have_names() {
    let dir = sockets("exec-names");
    let mut a = container(&dir, &["--name", "a.b_c-1"], "echo started; read line");
    let mut numbered = container(&dir, &[], "echo started; read line");
    let number = numbered.id().to_string();
    let mut expected = vec!["a.b_c-1".to_string(), number.clone()];
    expected.sort();
    assert_eq!(names(&dir), expected.join("\n") + "\n");
    assert_eq!(text(&dir, &[&number, "echo", "by number"]).1, "by number\n");

    // The name is taken.
    let out = keep(&dir)
        .args([
            "run",
            "--kernel",
            &kernel(),
            "--name",
            "a.b_c-1",
            &alpine(),
            "true",
        ])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(125));
    assert_eq!(
        String::from_utf8(out.stderr).unwrap(),
        "keep: --name a.b_c-1: a container with the name a.b_c-1 is running\n"
    );
    // Nothing that leads out of the directory.
    for name in ["../a", "a/b", ".hidden", "", "a b"] {
        let out = keep(&dir)
            .args([
                "run",
                "--kernel",
                &kernel(),
                "--name",
                name,
                &alpine(),
                "true",
            ])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(125), "{name:?}");
        let (code, _, err) = text(&dir, &[name, "true"]);
        assert!(code == Some(125) || code == Some(2), "{name:?}: {err}");
    }
    // Two containers: a socket and a lock for each, on Windows a file
    // that names its process too, and nothing else.
    let each = if cfg!(windows) { 3 } else { 2 };
    assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 2 * each);

    // Every run the same: nothing comes in from outside.
    let mut same = container(
        &dir,
        &["--repeatable", "--name", "same"],
        "echo started; read line",
    );
    assert_eq!(text(&dir, &["same", "true"]).0, Some(125));

    for child in [&mut a, &mut numbered, &mut same] {
        child.stdin.as_mut().unwrap().write_all(b"\n").unwrap();
        assert_eq!(child.wait().unwrap().code(), Some(0));
    }
    // The sockets went with their containers.
    assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 0);

    // A `keep` that is ended without a chance to take anything away
    // leaves its socket and its lock's file. Its name is free all the
    // same: the system gave up the lock, and that is what is asked.
    let mut killed = container(&dir, &["--name", "left"], "echo started; read line");
    assert_eq!(names(&dir), "left\n");
    killed.kill().unwrap();
    killed.wait().unwrap();
    assert_eq!(std::fs::read_dir(&dir).unwrap().count(), LEFT);
    assert_eq!(names(&dir), "");
    assert_eq!(text(&dir, &["left", "true"]).0, Some(125));
    let mut again = container(&dir, &["--name", "left"], "echo started; read line");
    assert_eq!(names(&dir), "left\n");
    assert_eq!(text(&dir, &["left", "echo", "again"]).1, "again\n");
    again.stdin.as_mut().unwrap().write_all(b"\n").unwrap();
    assert_eq!(again.wait().unwrap().code(), Some(0));
    // What a `keep` started later finds left behind by others, it takes
    // away.
    let mut other = container(&dir, &["--name", "abandoned"], "echo started; read line");
    other.kill().unwrap();
    other.wait().unwrap();
    let mut sweeper = container(&dir, &["--name", "sweeper"], "echo started; read line");
    assert_eq!(std::fs::read_dir(&dir).unwrap().count(), each);
    sweeper.stdin.as_mut().unwrap().write_all(b"\n").unwrap();
    assert_eq!(sweeper.wait().unwrap().code(), Some(0));
    assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 0);

    // A directory that others can get into is not used.
    open_to_others(&dir);
    let out = keep(&dir).arg("ps").output().unwrap();
    assert_eq!(out.status.code(), Some(125));
    assert!(
        String::from_utf8(out.stderr)
            .unwrap()
            .contains("others can get into it")
    );
    let (code, _, err) = text(&dir, &["a", "true"]);
    assert_eq!(code, Some(125), "{err}");
}

/// Whoever connects to a container's socket and says nothing, as `keep
/// ps` does, or goes away at once, does not keep the container from
/// taking the next command.
#[test]
fn a_connection_that_says_nothing_does_no_harm() {
    let dir = sockets("exec-probes");
    let mut first = container(&dir, &["--name", "probed"], "echo started; read line");
    let start = Instant::now();
    for _ in 0..50 {
        assert_eq!(names(&dir), "probed\n");
    }
    assert_eq!(
        text(&dir, &["probed", "echo", "still here"]).1,
        "still here\n"
    );
    assert!(start.elapsed() < Duration::from_secs(60));
    first.stdin.as_mut().unwrap().write_all(b"\n").unwrap();
    assert_eq!(first.wait().unwrap().code(), Some(0));
}

/// One message as the two ends send them.
#[cfg(unix)]
fn message(kind: u8, bytes: &[u8]) -> Vec<u8> {
    let mut m = vec![kind];
    m.extend((bytes.len() as u32).to_le_bytes());
    m.extend(bytes);
    m
}

#[cfg(unix)]
/// `keep exec` against a container that answers with `answer` and then
/// goes away: its status, its standard output and its standard error.
/// The "container" is this test, at a socket where a container's would be.
fn against(dir: &Path, name: &str, answer: Vec<u8>) -> (Option<i32>, Vec<u8>, String) {
    use std::os::unix::net::UnixListener;
    let path = dir.join(format!("{name}.socket"));
    let _ = std::fs::remove_file(&path);
    let listener = UnixListener::bind(&path).unwrap();
    let hostile = std::thread::spawn(move || {
        let (mut conn, _) = listener.accept().unwrap();
        // What `keep exec` asks for is read and not looked at.
        let mut request = [0u8; 5];
        conn.read_exact(&mut request).unwrap();
        let length = u32::from_le_bytes([request[1], request[2], request[3], request[4]]);
        std::io::copy(&mut (&mut conn).take(length as u64), &mut std::io::sink()).unwrap();
        let _ = conn.write_all(&answer);
    });
    let out = keep(dir)
        .args(["exec", name, "anything"])
        .stdin(Stdio::null())
        .output()
        .unwrap();
    hostile.join().unwrap();
    let _ = std::fs::remove_file(&path);
    (
        out.status.code(),
        out.stdout,
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

/// What a container sends to `keep exec` is the container's to choose.
/// `keep exec` makes of it bytes for its two outputs and a status, and
/// nothing else: it does not wait for more than it is sent, takes no
/// message of any size, and ends when the container says so or goes away.
#[cfg(unix)]
#[test]
fn keep_exec_takes_only_messages_from_a_container() {
    let dir = sockets("exec-hostile");
    // As it should be: output, errors, and a status.
    let mut answer = message(b'O', b"out");
    answer.extend(message(b'R', b"err"));
    answer.extend(message(b'X', &3u32.to_le_bytes()));
    assert_eq!(
        against(&dir, "h", answer),
        (Some(3), b"out".to_vec(), "err".into())
    );
    // Kinds of message that there are not, and a status that is no
    // status: passed over, and the status is one byte of what was sent.
    let mut answer = message(b'?', b"what");
    answer.extend(message(0, &[]));
    answer.extend(message(b'X', b"12345"));
    answer.extend(message(b'A', b"more than nothing"));
    answer.extend(message(b'O', b"still"));
    answer.extend(message(b'X', &0xFFFF_FF07u32.to_le_bytes()));
    answer.extend(message(b'O', b"not this"));
    assert_eq!(
        against(&dir, "h", answer),
        (Some(7), b"still".to_vec(), String::new())
    );
    // A failure, as the container words it.
    let mut failed = vec![126];
    failed.extend(b"as the container says");
    assert_eq!(
        against(&dir, "h", message(b'F', &failed)),
        (
            Some(126),
            Vec::new(),
            "keep: as the container says\n".into()
        )
    );
    // A message longer than any is: not waited for, not kept.
    let mut answer = vec![b'O'];
    answer.extend(u32::MAX.to_le_bytes());
    answer.extend(vec![b'x'; 100_000]);
    let (code, out, err) = against(&dir, "h", answer);
    assert_eq!((code, out.len()), (Some(125), 0));
    assert_eq!(err, "keep: the container sent what is no answer; ended\n");
    // Half a message, and nothing: the container is gone.
    for answer in [
        message(b'O', b"whole")[..7].to_vec(),
        Vec::new(),
        vec![b'X'],
    ] {
        let (code, out, err) = against(&dir, "h", answer);
        assert_eq!((code, out.len()), (Some(137), 0));
        assert_eq!(err, "keep: the container ended\n");
    }
    // A great many messages: all of them written, in order.
    let mut answer = Vec::new();
    let mut expected = Vec::new();
    for i in 0..20_000u32 {
        let piece = format!("{i} ");
        answer.extend(message(b'O', piece.as_bytes()));
        expected.extend(piece.as_bytes());
    }
    answer.extend(message(b'X', &0u32.to_le_bytes()));
    let (code, out, _) = against(&dir, "h", answer);
    assert_eq!(code, Some(0));
    assert!(out == expected);
}
