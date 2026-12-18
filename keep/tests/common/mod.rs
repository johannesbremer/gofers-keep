//! What the tests with guest programs share.
#![allow(dead_code)]

use std::path::PathBuf;
use std::process::{Command, Output, Stdio};
use std::sync::OnceLock;

/// `keep` at a terminal: a pseudo-terminal of Unix, or a pseudo-console
/// of Windows.
#[cfg(unix)]
mod terminal;
#[cfg(unix)]
#[allow(unused_imports)]
pub use terminal::*;
#[cfg(windows)]
mod console;
#[cfg(windows)]
#[allow(unused_imports)]
pub use console::*;

/// Build the guest programs once and give the directory they are in.
pub fn guests() -> &'static PathBuf {
    static DIR: OnceLock<PathBuf> = OnceLock::new();
    DIR.get_or_init(|| {
        // Where there is no compiler for guest programs (CI on Windows),
        // they are built elsewhere, and this says where they are.
        if let Some(built) = std::env::var_os("KEEP_GUESTS") {
            return PathBuf::from(built);
        }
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

/// The directory with `kernel`, the container's kernel, and `sentry`,
/// gVisor's own program: built once, or built elsewhere where there is
/// nothing to build it with (CI on Windows), as `KEEP_GVISOR` says.
pub fn gvisor() -> &'static PathBuf {
    static DIR: OnceLock<PathBuf> = OnceLock::new();
    DIR.get_or_init(|| {
        if let Some(built) = std::env::var_os("KEEP_GVISOR") {
            return PathBuf::from(built);
        }
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
        let out = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("gvisor");
        assert!(
            std::env::var_os("GVISOR_SRC").is_some(),
            "GVISOR_SRC is not set: run the tests inside `nix develop`"
        );
        let status = Command::new(root.join("gvisor/build.sh"))
            .arg(&out)
            .status()
            .unwrap();
        assert!(status.success(), "gvisor/build.sh failed");
        out
    })
}

/// The image of the program that fetches images (`pull/build.sh`): built
/// once, or built elsewhere, as `KEEP_PULL` says.
pub fn puller() -> &'static PathBuf {
    static FILE: OnceLock<PathBuf> = OnceLock::new();
    FILE.get_or_init(|| {
        if let Some(built) = std::env::var_os("KEEP_PULL") {
            return PathBuf::from(built);
        }
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
        let out = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("pull");
        assert!(
            std::env::var_os("GUEST_GO").is_some() && std::env::var_os("KEEP_CA_BUNDLE").is_some(),
            "GUEST_GO or KEEP_CA_BUNDLE is not set: run the tests inside `nix develop`"
        );
        let status = Command::new(root.join("pull/build.sh"))
            .arg(&out)
            .status()
            .unwrap();
        assert!(status.success(), "pull/build.sh failed");
        out.join("pull.tar")
    })
}

/// The SHA-256 sum of `bytes` in hexadecimal, by the system's program for
/// it, whichever of the two it has.
pub fn sum_of(bytes: &[u8]) -> String {
    use std::io::Write;
    let programs: [(&str, &[&str]); 2] = [("sha256sum", &[]), ("shasum", &["-a", "256"])];
    for (program, args) in programs {
        let started = Command::new(program)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn();
        if let Ok(mut sum) = started {
            // Who writes may wait for who reads: from another thread.
            let mut to = sum.stdin.take().unwrap();
            let all = bytes.to_vec();
            let wrote = std::thread::spawn(move || to.write_all(&all).unwrap());
            let out = sum.wait_with_output().unwrap().stdout;
            wrote.join().unwrap();
            return String::from_utf8(out).unwrap()[..64].to_string();
        }
    }
    panic!("neither sha256sum nor shasum");
}

/// `tools/make_image.py`, to be given its arguments. Windows does not run
/// a script by its first line, and does not say which file is a program:
/// there every file of the image is one.
pub fn make_image() -> Command {
    let script = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../tools/make_image.py");
    if cfg!(windows) {
        let mut python = Command::new("python");
        python.arg(script).arg("--programs");
        python
    } else {
        Command::new(script)
    }
}

/// Make the directory `dir`, as one that can be given to a container. On
/// Windows such a directory has to tell names apart that differ in case
/// only, which the system's own tool makes it do.
pub fn directory_for_a_container(dir: &std::path::Path) {
    std::fs::create_dir_all(dir).unwrap();
    if cfg!(windows) {
        let told = Command::new("fsutil.exe")
            .args(["file", "setCaseSensitiveInfo"])
            .arg(dir)
            .arg("enable")
            .output()
            .unwrap();
        assert!(told.status.success(), "{told:?}");
    }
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

/// `command` is started so that it can be asked to end by itself. On
/// Windows that is asked of a group of processes: it is one of its own.
pub fn to_be_asked(command: &mut Command) -> &mut Command {
    #[cfg(windows)]
    {
        use std::os::windows::process::CommandExt;
        command.creation_flags(0x200);
    }
    command
}

/// Ask the `keep` that `child` is to end: the signal for that, or on
/// Windows what the console says when the break key is pressed.
pub fn ask_to_end(child: &std::process::Child) {
    #[cfg(unix)]
    unsafe {
        libc::kill(child.id() as i32, libc::SIGTERM);
    }
    #[cfg(windows)]
    {
        unsafe extern "system" {
            fn GenerateConsoleCtrlEvent(event: u32, group: u32) -> i32;
        }
        assert_ne!(unsafe { GenerateConsoleCtrlEvent(1, child.id()) }, 0);
    }
}
