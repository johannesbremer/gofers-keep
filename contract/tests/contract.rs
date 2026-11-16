use std::{env, fs, path::Path};

use host_abi::{ARG_REGS, ArgKind, CALLS, DecodeError, Perms, contract_json, decode};

/// Same check Oxide runs on its OpenAPI documents: the checked-in contract is
/// what reviewers approve, so any change to it must show up as a diff.
#[test]
fn abi_json_matches_checked_in() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../abi/abi.json");
    let rendered = contract_json();
    if env::var_os("UPDATE_ABI").is_some() {
        fs::write(&path, &rendered).unwrap();
        return;
    }
    let checked_in =
        fs::read_to_string(&path).expect("abi/abi.json is missing; rerun with UPDATE_ABI=1");
    assert_eq!(
        checked_in, rendered,
        "the contract changed: review the diff, then rerun with UPDATE_ABI=1"
    );
}

fn valid(kind: ArgKind) -> u64 {
    match kind {
        ArgKind::VAddr => 0x7f00_0000_0000,
        ArgKind::Handle => 3,
        ArgKind::Perms => (Perms::R | Perms::W) as u64,
        ArgKind::Count { max } => max as u64,
        ArgKind::Lba => 1 << 20,
    }
}

fn valid_args(nr: u64) -> [u64; ARG_REGS] {
    let spec = CALLS.iter().find(|c| c.nr == nr).unwrap();
    let mut raw = [0; ARG_REGS];
    for (i, a) in spec.args.iter().enumerate() {
        raw[i] = valid(a.kind);
    }
    raw
}

#[test]
fn every_listed_call_decodes_to_its_own_number() {
    for spec in CALLS {
        let call = decode(spec.nr, valid_args(spec.nr)).unwrap();
        assert_eq!(call.nr(), spec.nr, "{}", spec.name);
    }
}

#[test]
fn call_numbers_are_unique() {
    for (i, a) in CALLS.iter().enumerate() {
        assert!(
            CALLS[i + 1..].iter().all(|b| b.nr != a.nr),
            "duplicate nr {}",
            a.nr
        );
    }
}

#[test]
fn rejects_malformed_arguments() {
    let map = |va: u64, frame: u64, perms: u64| decode(1, [va, frame, perms, 0, 0, 0]);
    assert_eq!(decode(0, [0; ARG_REGS]), Err(DecodeError::UnknownCall(0)));
    assert_eq!(decode(99, [0; ARG_REGS]), Err(DecodeError::UnknownCall(99)));
    assert_eq!(map(0x1001, 0, 1), Err(DecodeError::Misaligned));
    assert_eq!(map(1 << 48, 0, 1), Err(DecodeError::AddressOutOfRange));
    assert_eq!(map(0x1000, 1 << 32, 1), Err(DecodeError::HandleOutOfRange));
    assert_eq!(map(0x1000, 0, 0), Err(DecodeError::NoPerms));
    assert_eq!(map(0x1000, 0, 8), Err(DecodeError::UnknownPermBits));
    assert_eq!(
        map(0x1000, 0, (Perms::W | Perms::X) as u64),
        Err(DecodeError::WriteAndExecute)
    );
    assert_eq!(
        decode(1, [0x1000, 0, 1, 7, 0, 0]),
        Err(DecodeError::ReservedNonZero)
    );
    assert_eq!(
        decode(4, [0, 0, 0, 0, 0, 0]),
        Err(DecodeError::CountOutOfRange)
    );
    assert_eq!(
        decode(4, [0, 257, 0, 0, 0, 0]),
        Err(DecodeError::CountOutOfRange)
    );
    assert_eq!(
        decode(6, [0, u64::MAX, 1, 0x1000, 0, 0]),
        Err(DecodeError::LbaOverflow)
    );
}
