//! Runs the guest programs of `guest/` in the sandbox.

use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::OnceLock;

/// Build the guest programs once and give the directory they are in.
fn guests() -> &'static PathBuf {
    static DIR: OnceLock<PathBuf> = OnceLock::new();
    DIR.get_or_init(|| {
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
        let out = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("guests");
        assert!(
            std::env::var_os("GUEST_CC").is_some(),
            "GUEST_CC is not set: run the tests inside `nix develop`"
        );
        let status = Command::new(root.join("guest/build.sh"))
            .arg(&out)
            .status()
            .unwrap();
        assert!(status.success(), "guest/build.sh failed");
        out
    })
}

fn run(name: &str) -> (Option<i32>, String, String) {
    let Output {
        status,
        stdout,
        stderr,
    } = Command::new(env!("CARGO_BIN_EXE_keep"))
        .arg(guests().join(name))
        .output()
        .unwrap();
    (
        status.code(),
        String::from_utf8(stdout).unwrap(),
        String::from_utf8(stderr).unwrap(),
    )
}

#[test]
fn hello() {
    assert_eq!(
        run("hello"),
        (Some(0), "Hello, world!\n".into(), String::new())
    );
}

#[test]
fn a_c_program() {
    assert_eq!(
        run("chello"),
        (
            Some(0),
            "Hello from C!\nfib(20) = 6765\n".into(),
            String::new()
        )
    );
}

#[test]
fn registers_stack_and_flags_are_kept() {
    assert_eq!(run("regs"), (Some(0), ".".into(), String::new()));
}

#[test]
fn a_store_far_outside_stays_in_the_region_and_faults() {
    let (code, out, err) = run("fault");
    assert_eq!((code, out.as_str()), (Some(139), ""));
    assert!(
        err.contains("touched memory it does not have (address 0xfffff000)"),
        "{err}"
    );
}

#[test]
fn a_load_past_the_region_hits_the_guard_zone() {
    let (code, out, err) = run("guard");
    assert_eq!((code, out.as_str()), (Some(139), ""));
    // 0xfffffff8 + 32760
    assert!(
        err.contains("touched memory it does not have (address 0x100007ff0)"),
        "{err}"
    );
}

#[test]
fn a_jump_to_no_memory_stops_the_program() {
    let (code, _, err) = run("wild");
    assert_eq!(code, Some(139));
    assert!(
        err.contains("jumped to 0x12345678, where it has no memory"),
        "{err}"
    );
}

#[test]
fn a_jump_into_an_instruction_stops_the_program() {
    let (code, _, err) = run("odd");
    assert_eq!(code, Some(139));
    assert!(err.contains("which is not a code address"), "{err}");
}

#[test]
fn an_unknown_instruction_stops_the_program() {
    let (code, _, err) = run("unsupported");
    assert_eq!(code, Some(132));
    assert!(err.contains("instruction 0xd53bd040 at 0x"), "{err}");
}
