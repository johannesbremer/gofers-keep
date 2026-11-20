//! gVisor in the sandbox: its Sentry, built with the platform for the
//! nucleus, and its kernel running programs on that platform
//! (`gvisor/build.sh`).

mod common;
use common::{guests, keep};
use std::path::PathBuf;
use std::process::Command;
use std::sync::OnceLock;

/// Build gVisor once and give the directory with `sentry` and `keepboot`.
/// `keepboot` has the guest programs for pages of 64 KiB built into it.
fn gvisor() -> &'static PathBuf {
    static DIR: OnceLock<PathBuf> = OnceLock::new();
    DIR.get_or_init(|| {
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
        let out = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("gvisor");
        assert!(
            std::env::var_os("GVISOR_SRC").is_some(),
            "GVISOR_SRC is not set: run the tests inside `nix develop`"
        );
        let status = Command::new(root.join("gvisor/build.sh"))
            .arg(&out)
            .arg(guests().join("pages64"))
            .status()
            .unwrap();
        assert!(status.success(), "gvisor/build.sh failed");
        out
    })
}

/// Run the guest program `name` under gVisor's kernel: what `keepboot`
/// wrote to standard output.
fn under_gvisor(name: &str) -> String {
    let boot = gvisor().join("keepboot");
    let (code, out, err) = keep(&[boot.to_str().unwrap(), name]);
    assert_eq!(code, Some(0), "{name}: {out}{err}");
    out
}

/// The Sentry loads and gets through its start-up: the Go runtime and the
/// initialisation of all its packages, the platform for the nucleus among
/// them.
#[test]
fn the_sentry_starts() {
    let sentry = gvisor().join("sentry");
    let (code, out, _) = keep(&[sentry.to_str().unwrap(), "--version"]);
    assert!(out.starts_with("runsc version"), "{out}");
    assert_eq!(code, Some(0));
}

/// gVisor's kernel runs a program in a second sandbox, on the platform for
/// the nucleus, and the program prints what it prints when it runs in the
/// first sandbox by itself: assembly, C with and without a C library, and
/// Go with its threads, its garbage collector and its timers.
#[test]
fn gvisors_kernel_runs_programs() {
    for name in [
        "hello", "chello", "mtest", "malloc", "shared", "gohello", "gonil", "gotest",
    ] {
        let alone = guests().join("pages64").join(name);
        // Under gVisor's kernel the program's standard output and error
        // are one file. None of these programs writes to both.
        let (code, out, err) = keep(&[alone.to_str().unwrap()]);
        assert_eq!(code, Some(0), "{name} alone: {err}");
        assert!(out.is_empty() || err.is_empty(), "{name} alone");
        assert_eq!(
            under_gvisor(name),
            format!("{out}{err}keepboot: the program left with 0\n"),
            "{name}"
        );
    }
}

/// Under gVisor's kernel, too, a fault is a signal for the program, and an
/// instruction that faulted runs again when the handler has given the
/// memory. gVisor does not put the vector registers into a signal's frame.
#[test]
fn gvisors_kernel_hands_faults_to_the_program() {
    assert_eq!(
        under_gvisor("restart"),
        "47 of 47 instructions ran again after a fault, as if there had been none\n\
         the handler was not given the vector registers\n\
         keepboot: the program left with 0\n"
    );
    assert_eq!(
        under_gvisor("segv"),
        "a load at 0x18 faulted, and the handler jumped out\n\
         a load at 0x2000 faulted, and the handler made it give 77\n\
         keepboot: the program was ended by signal 11\n"
    );
}

/// Signals that the program sends itself are delivered by gVisor's kernel.
#[test]
fn gvisors_kernel_delivers_signals() {
    let alone = guests().join("pages64").join("signal");
    let (_, out, _) = keep(&[alone.to_str().unwrap()]);
    assert_eq!(
        under_gvisor("signal"),
        format!("{out}keepboot: the program was ended by signal 10\n")
    );
}
