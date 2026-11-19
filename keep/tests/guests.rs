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
fn a_c_program_with_a_c_library() {
    let (code, out, err) = run("mhello");
    let path = guests().join("mhello");
    assert_eq!(
        (code, out, err),
        (
            Some(0),
            format!(
                "Hello from musl! 1 argument(s), the first is \"{}\".\n",
                path.display()
            ),
            String::new()
        )
    );
}

#[test]
fn the_c_library_computes_what_it_should() {
    // The expected lines were computed outside the sandbox, from the
    // definitions of the operations, not by running the program elsewhere.
    let expected = "format: abc-00042-beef-1234567890123-z (30)\n\
        sorted: -8 -3 0 1 5 5 9 14 27 100\n\
        string: 19 quick brown fox 32 brown fox\n\
        parse: -12345 255 511\n\
        hash: 95f06194f90f5fe1\n\
        divide: -27027 -4 41237113 46 -7642478347751\n\
        sum: 5050 shift: 53e43d7f84000000 ff2be0c329f21ebf\n";
    assert_eq!(run("mtest"), (Some(0), expected.into(), String::new()));
}

/// `malloc`, `realloc`, `calloc` and `free`, through `brk` and `mmap`. The
/// numbers were computed outside the sandbox.
#[test]
fn the_c_library_gets_memory_from_the_system() {
    let expected = "list: 50005000\n\
        grown to 1048576 bytes: 9dd29076f2080000\n\
        large: 0 bytes not zero, the last one now 42\n\
        again: the last one is 0\n\
        5 GiB: refused\n";
    assert_eq!(run("malloc"), (Some(0), expected.into(), String::new()));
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
    assert!(err.contains("instruction 0x1e622820 at 0x"), "{err}");
}
