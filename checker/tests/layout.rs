//! The layout constructor: it accepts an ordinary layout and refuses each
//! way a layout can break what the proofs assume.

use checker::{ADDR_LIMIT, CODE_SIZE, DATA_SIZE, layout, may_install};

const BASE: u64 = 1 << 36;
const GUARD: u64 = 65536;
const CODE: u64 = 1 << 40;

#[test]
fn accepts_ordinary_layouts() {
    let l = layout(BASE, GUARD, CODE).expect("ordinary layout");
    assert_eq!((l.base, l.guard, l.code_base), (BASE, GUARD, CODE));
    // The smallest guard zone, and the code cache below the region.
    assert!(layout(BASE, 8, CODE).is_some());
    assert!(layout(CODE, GUARD, BASE).is_some());
    // The highest region and the highest code cache.
    assert!(layout(ADDR_LIMIT - DATA_SIZE - GUARD, GUARD, 4).is_some());
    assert!(layout(BASE, GUARD, ADDR_LIMIT - CODE_SIZE).is_some());
    // Region and code cache next to each other, either way round.
    assert!(layout(BASE, GUARD, BASE + DATA_SIZE + GUARD).is_some());
    assert!(layout(CODE + CODE_SIZE, GUARD, CODE).is_some());
}

#[test]
fn refuses_what_the_proofs_exclude() {
    // A guard zone smaller than an access.
    assert!(layout(BASE, 7, CODE).is_none());
    // A guard zone, a region or a code cache that reaches the address limit.
    assert!(layout(0, ADDR_LIMIT - DATA_SIZE + 1, 4).is_none());
    assert!(layout(ADDR_LIMIT - DATA_SIZE - GUARD + 1, GUARD, 4).is_none());
    assert!(layout(BASE, GUARD, ADDR_LIMIT - CODE_SIZE + 4).is_none());
    assert!(layout(BASE, GUARD, 0u64.wrapping_sub(CODE_SIZE)).is_none());
    // A code cache at address 0, or not at a multiple of 4.
    assert!(layout(1 << 40, GUARD, 0).is_none());
    assert!(layout(BASE, GUARD, CODE + 2).is_none());
    // The code cache inside the region, inside the guard zone, and around
    // the region.
    assert!(layout(BASE, GUARD, BASE + 4096).is_none());
    assert!(layout(BASE, GUARD, BASE + DATA_SIZE).is_none());
    assert!(layout(BASE, GUARD, BASE - CODE_SIZE + 4096).is_none());
    assert!(layout(BASE + 4096, GUARD, BASE).is_none());
}

#[test]
fn installs_only_into_the_code_cache() {
    let l = layout(BASE, GUARD, CODE).unwrap();
    // mov x0, x1
    let w = 0xAA0103E0;
    assert!(may_install(&l, CODE, w));
    assert!(may_install(&l, CODE + CODE_SIZE - 8, w));
    assert!(!may_install(&l, CODE - 4, w));
    assert!(!may_install(&l, CODE + 2, w));
    assert!(!may_install(&l, BASE, w));
    // mov x18, x1
    assert!(!may_install(&l, CODE, 0xAA0103F2));
}

#[test]
fn in_code_is_the_code_cache() {
    use checker::{CODE_SIZE, in_code, layout};
    let l = layout(1 << 36, 65536, 1 << 40).unwrap();
    assert!(in_code(&l, 1 << 40));
    assert!(in_code(&l, (1 << 40) + 2));
    assert!(in_code(&l, (1 << 40) + CODE_SIZE - 1));
    assert!(!in_code(&l, (1 << 40) - 1));
    assert!(!in_code(&l, (1 << 40) + CODE_SIZE));
    assert!(!in_code(&l, 1 << 36));
    assert!(!in_code(&l, 0));
    assert!(!in_code(&l, u64::MAX));
}
