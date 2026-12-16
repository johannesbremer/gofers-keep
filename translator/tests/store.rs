//! What a fault was about is told from the instruction that faulted: a
//! store asks for more than a load does.

use translator::is_store;

#[test]
fn loads_and_stores_are_told_apart() {
    for (w, store, what) in [
        (0xF900_0020u32, true, "str x0, [x1]"),
        (0xF940_0020, false, "ldr x0, [x1]"),
        (0x3900_0020, true, "strb w0, [x1]"),
        (0x3940_0020, false, "ldrb w0, [x1]"),
        (0xA900_07E0, true, "stp x0, x1, [sp]"),
        (0xA940_07E0, false, "ldp x0, x1, [sp]"),
        (0xC802_7C20, true, "stxr w2, x0, [x1]"),
        (0xC85F_7C20, false, "ldxr x0, [x1]"),
        (0xC89F_FC20, true, "stlr x0, [x1]"),
        (0xC8DF_FC20, false, "ldar x0, [x1]"),
        (0xF8BF_C020, false, "ldapr x0, [x1]"),
        (0x5800_0000, false, "ldr x0, a word near the code"),
        (0x3D80_0020, true, "str q0, [x1]"),
        (0x3DC0_0020, false, "ldr q0, [x1]"),
        (0x8B01_0000, false, "add x0, x0, x1"),
    ] {
        assert_eq!(is_store(w), store, "{what}");
    }
}

/// The atomic instructions of ARMv8.1 load and store in one. Whatever the
/// order they ask for, and whatever their size, a fault in one is about a
/// store: a page that may only be read has to become one that may be
/// written, or the instruction faults for ever.
#[test]
fn the_atomic_instructions_are_stores() {
    for (w, what) in [
        (0x08A0_7C41u32, "casb w0, w1, [x2]"),
        (0x3820_0041, "ldaddb w0, w1, [x2]"),
        (0x3820_1041, "ldclrb w0, w1, [x2]"),
        (0x3820_2041, "ldeorb w0, w1, [x2]"),
        (0x3820_3041, "ldsetb w0, w1, [x2]"),
        (0x3820_4041, "ldsmaxb w0, w1, [x2]"),
        (0x3820_5041, "ldsminb w0, w1, [x2]"),
        (0x3820_6041, "ldumaxb w0, w1, [x2]"),
        (0x3820_7041, "lduminb w0, w1, [x2]"),
        (0x3820_8041, "swpb w0, w1, [x2]"),
    ] {
        for size in 0..4u32 {
            // Neither, release, acquire, both.
            for order in 0..4u32 {
                let w = w | size << 30 | order << 22;
                assert!(
                    is_store(w),
                    "{what} in size {size} and order {order}: {w:#010x}"
                );
            }
        }
    }
    for (w, what) in [
        (0x0820_7C82u32, "casp w0, w1, w2, w3, [x4]"),
        (0x0820_FC82, "caspl"),
        (0x0860_7C82, "caspa"),
        (0x0860_FC82, "caspal"),
    ] {
        assert!(is_store(w), "{what}");
        assert!(is_store(w | 1 << 30), "{what} of 64 bits");
    }
}
