//! The machine this test runs on against the model of the CPU that the
//! proofs are about: words of every kind the checker's decoder reads are
//! run here, and `cpu_oracle` (the Arm64 verification engine's decoder
//! and semantics as a program, `sfi-arm64/CpuOracle.lean`) says whether
//! the model does the same with each. The test builds the oracle with
//! `lake build` first, so it needs Lean.

use std::path::Path;
use std::process::Command;

#[test]
fn this_cpu_does_what_the_model_says() {
    let (lines, none) = cpu::lines(1, 150);
    assert!(none.is_empty(), "no word could be made of: {none:?}");
    let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join("machine.txt");
    std::fs::write(&file, lines.join("\n") + "\n").unwrap();

    let model = Path::new(env!("CARGO_MANIFEST_DIR")).join("../sfi-arm64");
    let build = Command::new("lake")
        .args(["build", "cpu_oracle"])
        .current_dir(&model)
        .output()
        .expect("cannot run `lake`; the comparison with the model needs Lean installed");
    assert!(
        build.status.success(),
        "the oracle does not build: {}",
        String::from_utf8_lossy(&build.stderr)
    );
    let out = Command::new(model.join(".lake/build/bin/cpu_oracle"))
        .arg(&file)
        .output()
        .expect("cannot run the oracle");
    let said = String::from_utf8_lossy(&out.stdout);
    println!("{said}");
    assert!(out.status.success(), "the machine and the model differ:\n{said}");
}
