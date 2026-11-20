//! gVisor's Sentry, built with the platform for the nucleus
//! (`gvisor/build.sh`), in the sandbox.

use std::path::PathBuf;
use std::process::Command;

/// Build the Sentry and give the path of the binary.
fn sentry() -> PathBuf {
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
    out.join("sentry")
}

/// The Sentry loads and gets through its start-up: the Go runtime and the
/// initialisation of all its packages, the platform for the nucleus among
/// them.
#[test]
fn the_sentry_starts() {
    let output = Command::new(env!("CARGO_BIN_EXE_keep"))
        .arg(sentry())
        .arg("--version")
        .output()
        .unwrap();
    let out = String::from_utf8(output.stdout).unwrap();
    assert!(out.starts_with("runsc version"), "{out}");
    assert_eq!(output.status.code(), Some(0));
}
