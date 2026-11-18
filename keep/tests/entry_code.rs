//! The entry code and the start code in the binary are those of the proofs.
//!
//! `sfi-arm64/SfiArm64/EntryCode.lean` lists the instruction words that the
//! proofs in `sfi-arm64/SfiArm64/Entry.lean` are about. These tests read
//! that file and compare it with what the assembler made of
//! `keep/src/tramp.rs`, and with what the host layer puts into memory.

use keep::tramp;

fn lean() -> String {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../sfi-arm64/SfiArm64/EntryCode.lean"
    );
    std::fs::read_to_string(path).unwrap()
}

/// The words of the list `name`: the lines after its definition, up to the
/// line with the closing bracket alone.
fn list(name: &str) -> Vec<u32> {
    let lean = lean();
    let def = lean.split(&format!("def {name} ")).nth(1).expect(name);
    def.lines()
        .skip(1)
        .take_while(|line| line.trim() != "]")
        .map(|line| {
            let hex = line.trim().strip_prefix("0x").expect("a word in hex");
            u32::from_str_radix(&hex[..8], 16).unwrap()
        })
        .collect()
}

/// The number that `name` is defined as, in hex or in decimal.
fn number(name: &str) -> u64 {
    let lean = lean();
    let def = lean.split(&format!("def {name} ")).nth(1).expect(name);
    let value = def.split(":=").nth(1).expect(name).trim_start();
    match value.strip_prefix("0x") {
        Some(hex) => {
            let digits: String = hex.chars().take_while(|c| c.is_ascii_hexdigit()).collect();
            u64::from_str_radix(&digits, 16).unwrap()
        }
        None => {
            let digits: String = value.chars().take_while(|c| c.is_ascii_digit()).collect();
            digits.parse().unwrap()
        }
    }
}

fn words(bytes: &[u8]) -> Vec<String> {
    bytes
        .chunks_exact(4)
        .map(|b| format!("{:08X}", u32::from_le_bytes(b.try_into().unwrap())))
        .collect()
}

fn hex(words: &[u32]) -> Vec<String> {
    words.iter().map(|w| format!("{w:08X}")).collect()
}

#[test]
fn the_binary_has_the_entry_code_of_the_proofs() {
    let proven = list("entryCode");
    assert_eq!(proven.len(), 10, "the proofs are about ten instructions");
    let blob = tramp::blob_template();
    assert_eq!(words(&blob[..4 * proven.len()]), hex(&proven));
    // The way out of the sandbox starts right after them.
    assert_eq!(tramp::blob_exit_offset(), 4 * proven.len() as u64);
    // The handler's address is where the proofs read it, and it is the
    // handler's address that gets filled in.
    assert_eq!(tramp::blob_handler_offset(), number("handlerOffset"));
    extern "C" fn handler() -> u64 {
        0
    }
    let filled = tramp::blob(handler);
    let at = tramp::blob_handler_offset() as usize;
    assert_eq!(
        u64::from_le_bytes(filled[at..at + 8].try_into().unwrap()),
        handler as usize as u64
    );
    assert_eq!(filled[..at], blob[..at]);
}

#[test]
fn the_binary_has_the_start_code_of_the_proofs() {
    let proven = list("startCode");
    assert_eq!(proven.len(), 8, "the proofs are about eight instructions");
    assert_eq!(words(tramp::start_code()), hex(&proven));
}

#[test]
fn the_entry_slot_is_the_slot_of_the_proofs() {
    let host = keep::host::HostLayer::reserve(tramp::blob_template()).unwrap();
    let slot = unsafe { core::ptr::read(host.cache.code_base as *const u32) };
    assert_eq!(slot as u64, number("slotWord"));
    // The entry code starts where the slot jumps to.
    assert_eq!(
        host.cache.entry_code,
        host.cache.code_base.wrapping_add(number("slotOffset"))
    );
    // And it is in memory as it is in the binary.
    let blob = tramp::blob_template();
    let in_memory =
        unsafe { core::slice::from_raw_parts(host.cache.entry_code as *const u8, blob.len()) };
    assert_eq!(in_memory, blob);
}
