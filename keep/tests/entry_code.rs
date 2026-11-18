//! The entry code in the binary is the entry code of the proofs.
//!
//! `sfi-arm64/SfiArm64/EntryCode.lean` lists the instruction words that the
//! proofs about the entry code are about. This test reads that file and
//! compares the words with what the assembler made of `keep/src/tramp.rs`.

use keep::tramp;

#[test]
fn the_binary_has_the_entry_code_of_the_proofs() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../sfi-arm64/SfiArm64/EntryCode.lean"
    );
    let lean = std::fs::read_to_string(path).unwrap();
    // The words are the lines after `def entryCode`, up to the line with
    // the closing bracket alone.
    let list = lean.split("def entryCode").nth(1).expect("entryCode");
    let proven: Vec<u32> = list
        .lines()
        .skip(1)
        .take_while(|line| line.trim() != "]")
        .map(|line| {
            let hex = line.trim().strip_prefix("0x").expect("a word in hex");
            u32::from_str_radix(&hex[..8], 16).unwrap()
        })
        .collect();
    assert_eq!(proven.len(), 11, "the proofs are about eleven instructions");

    let blob = tramp::blob();
    let binary: Vec<u32> = blob
        .chunks_exact(4)
        .take(proven.len())
        .map(|b| u32::from_le_bytes(b.try_into().unwrap()))
        .collect();
    assert_eq!(
        binary
            .iter()
            .map(|w| format!("{w:08X}"))
            .collect::<Vec<_>>(),
        proven
            .iter()
            .map(|w| format!("{w:08X}"))
            .collect::<Vec<_>>()
    );
    // The way out of the sandbox starts right after them.
    assert_eq!(tramp::blob_exit_offset(), 4 * proven.len() as u64);
}
