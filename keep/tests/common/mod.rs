//! What the tests with guest programs share.
#![allow(dead_code)]

use std::path::PathBuf;
use std::process::{Command, Output, Stdio};
use std::sync::OnceLock;

/// `keep` at a terminal: a pseudo-terminal of Unix.
#[cfg(unix)]
mod terminal;
#[cfg(unix)]
#[allow(unused_imports)]
pub use terminal::*;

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
