//! The two decisions of the host layer that are in the proven crate
//! (`checker/src/policy.rs`): what is one name, and where a tenant may
//! connect. The proofs say what the functions decide
//! (`refinement/CheckerProof/Policy.lean`); these are the same statements
//! tried on the compiled code, at the edges.

use checker::policy::{may_connect, one_name};

#[test]
fn one_name_is_one_name() {
    // Names.
    for name in [
        &b"a"[..],
        b"file.txt",
        b"...",
        b".a",
        b"a.",
        b".. ",
        b"..namedfork2",
        b"..namedfor",
        b".namedfork.",
        b"..n@medfork",
        b"..namedfor[",
        b"..namedfor`",
        b"..namedfor{",
        b"with space",
        b"\x01",
        b"\xff\xfe",
        b"0",
        b"..namedforK ",
    ] {
        assert!(one_name(name), "{name:?}");
    }
    assert!(one_name(&[b'n'; 255]));
    // No names: nothing, too long, more than one, the two that lead out
    // of a directory, and the one macOS reads as something else.
    for name in [
        &b""[..],
        b".",
        b"..",
        b"/",
        b"a/b",
        b"/a",
        b"a/",
        b"\0",
        b"a\0",
        b"\0a",
        b"a\0b",
        b"..namedfork",
        b"..NAMEDFORK",
        b"..NamedFork",
        b"..namedforK",
        b"..Namedfork",
        b"..nAmedfork",
    ] {
        assert!(!one_name(name), "{name:?}");
    }
    assert!(!one_name(&[b'n'; 256]));
    assert!(!one_name(&[b'n'; 4096]));
    // A `/` or a zero byte at any place of a name that is as long as a
    // name may be.
    for at in 0..255 {
        for bad in [b'/', 0] {
            let mut name = [b'n'; 255];
            name[at] = bad;
            assert!(!one_name(&name), "{bad} at {at}");
        }
    }
    // Every byte but those two is one name by itself, but for the dot.
    for b in 0..=255u8 {
        assert_eq!(one_name(&[b]), b != b'/' && b != 0 && b != b'.', "{b}");
    }
    // Every way to write `..namedfork` in small and capital letters.
    for capitals in 0..1u32 << 9 {
        let mut name = *b"..namedfork";
        for (i, b) in name[2..].iter_mut().enumerate() {
            if capitals & (1 << i) != 0 {
                *b = b.to_ascii_uppercase();
            }
        }
        assert!(!one_name(&name), "{name:?}");
        // One byte off at any place, and it is a name.
        for at in 0..11 {
            let mut near = name;
            near[at] = b'x';
            assert!(one_name(&near), "{near:?}");
        }
    }
}

#[test]
fn a_tenant_may_connect_where_it_may() {
    for first in 0..=255u8 {
        for rest in [[0, 0, 1], [255, 255, 255], [1, 2, 3]] {
            let address = [first, rest[0], rest[1], rest[2]];
            for loopback in [false, true] {
                // Without a network, nowhere.
                assert!(!may_connect(address, false, loopback), "{address:?}");
                let expected = first != 0 && first < 224 && (first != 127 || loopback);
                assert_eq!(
                    may_connect(address, true, loopback),
                    expected,
                    "{address:?} {loopback}"
                );
            }
        }
    }
    // The edges, said once more by themselves.
    assert!(may_connect([1, 0, 0, 0], true, false));
    assert!(may_connect([126, 255, 255, 255], true, false));
    assert!(!may_connect([127, 0, 0, 1], true, false));
    assert!(may_connect([127, 0, 0, 1], true, true));
    assert!(may_connect([128, 0, 0, 0], true, false));
    assert!(may_connect([223, 255, 255, 255], true, false));
    assert!(!may_connect([224, 0, 0, 1], true, true));
    assert!(!may_connect([0, 0, 0, 0], true, true));
}
