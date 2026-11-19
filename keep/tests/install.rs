//! The gate writes to the code cache only what the checker accepts,
//! whatever asks. This is the line a wrong or hostile translator cannot
//! cross.

use checker::gate::{Gate, PAGE, PAGE_SIZE, SLOT};
use keep::host::HostLayer;

fn read(addr: u64) -> u32 {
    unsafe { core::ptr::read(addr as *const u32) }
}

#[test]
fn the_gate_refuses_what_the_checker_refuses() {
    let mut gate = Gate::setup(HostLayer::new(), 0).unwrap();
    let (base, code_base) = (gate.layout().base, gate.layout().code_base);
    let a = code_base + 4096;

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
    // Nor over the entry slot.
    assert!(!gate.install(code_base, 0xAA0103E0));
    assert_eq!(read(code_base), SLOT);
}

/// What `Gate::setup` leaves in memory: the nucleus's page of machine code
/// as the gate's constants have it, with the handler's address at byte 96,
/// and the entry slot at the start of the code cache.
#[test]
fn setup_puts_the_nucleus_page_and_the_entry_slot_in_place() {
    let handler = 0x1122_3344_5566_7788;
    let gate = Gate::setup(HostLayer::new(), handler).unwrap();
    let code_base = gate.layout().code_base;
    let page = code_base - PAGE_SIZE;
    let mut words = PAGE;
    words[24] = handler as u32;
    words[25] = (handler >> 32) as u32;
    for (i, w) in words.iter().enumerate() {
        assert_eq!(read(page + 4 * i as u64), *w, "word {i} of the page");
    }
    assert_eq!(read(code_base), SLOT);
    // The rest of the code cache is empty.
    assert_eq!(read(code_base + 4), 0);
    assert_eq!(read(page + 180), 0);
}
