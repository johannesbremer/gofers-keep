//! The gate writes to the code cache only what the checker accepts,
//! whatever asks. This is the line a wrong or hostile translator cannot
//! cross.

use checker::gate::Gate;
use checker::layout;
use keep::host::{GUARD, HostLayer};
use keep::tramp;

#[test]
fn the_gate_refuses_what_the_checker_refuses() {
    let host = HostLayer::reserve(tramp::blob_template()).unwrap();
    let (base, code_base) = (host.region.base, host.cache.code_base);
    let l = layout(base, GUARD, code_base).unwrap();
    let mut gate = Gate::new(l, host);
    let a = code_base + 4096;
    let read = |addr: u64| unsafe { core::ptr::read(addr as *const u32) };

    // mov x0, x1
    assert!(gate.install(a, 0xAA0103E0));
    assert_eq!(read(a), 0xAA0103E0);

    let refused = [
        (0xAA0003FC, "mov x28, x0: moves the region's base"),
        (0xAA0003F2, "mov x18, x0: writes the platform's register"),
        (0x910043FF, "add sp, sp, #16: moves the stack pointer"),
        (
            0xF9000020,
            "str x0, [x1]: a store through an unguarded register",
        ),
        (0xF94003E0, "ldr x0, [sp]: a load through the stack pointer"),
        (0xD61F0020, "br x1: a jump through an unguarded register"),
        (0xD4000001, "svc #0: a system call"),
        (0xD53BD040, "mrs x0, tpidr_el0: a system register"),
        (
            0xD65F03C0 ^ 0x20,
            "ret x1: a return through an unguarded register",
        ),
        (0x00000000, "udf: not an instruction"),
    ];
    for (i, (w, what)) in refused.iter().enumerate() {
        let addr = a + 4 + 4 * i as u64;
        assert!(!gate.install(addr, *w), "accepted {what}");
        assert_eq!(read(addr), 0, "wrote {what}");
    }

    // An accepted word, but not at an address of the code cache.
    assert!(!gate.install(code_base - 4, 0xAA0103E0));
    assert!(!gate.install(a + 2, 0xAA0103E0));
    assert!(!gate.install(base, 0xAA0103E0));
}
