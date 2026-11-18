//! The gate, over a host layer that does nothing. Each test is about one
//! way untrusted code could try to get past the gate.

use checker::gate::{Gate, Host};
use checker::{CODE_SIZE, DATA_SIZE, layout};

const BASE: u64 = 1 << 36;
const GUARD: u64 = 65536;
const CODE: u64 = 1 << 40;

/// A host layer that says yes to everything, so that the gate's own
/// checks are what is tested. `read` gives back the host address it was
/// asked for, `output` the length.
struct Yes;

impl Host for Yes {
    fn write_code(&mut self, _addr: u64, _word: u32) {}
    fn read(&self, addr: u64) -> Option<u64> {
        Some(addr)
    }
    fn write(&mut self, _addr: u64, _value: u64) -> bool {
        true
    }
    fn output(&mut self, _fd: u32, _addr: u64, len: u64) -> u64 {
        len
    }
}

fn gate() -> Gate<Yes> {
    Gate::new(layout(BASE, GUARD, CODE).unwrap(), Yes)
}

#[test]
fn install_asks_the_checker() {
    let mut g = gate();
    // mov x0, x1
    assert!(g.install(CODE + 64, 0xAA0103E0));
    // mov x28, x0; svc #0; an accepted word outside the code cache
    assert!(!g.install(CODE + 64, 0xAA0003FC));
    assert!(!g.install(CODE + 64, 0xD4000001));
    assert!(!g.install(CODE - 4, 0xAA0103E0));
    assert!(!g.install(BASE, 0xAA0103E0));
}

#[test]
fn read_write_and_output_stay_in_the_region() {
    let mut g = gate();
    assert_eq!(g.read(0), Some(BASE));
    assert_eq!(g.read(DATA_SIZE - 8), Some(BASE + DATA_SIZE - 8));
    assert_eq!(g.read(DATA_SIZE - 7), None);
    assert_eq!(g.read(u64::MAX), None);

    assert!(g.write(0, 1));
    assert!(g.write(DATA_SIZE - 8, 1));
    assert!(!g.write(DATA_SIZE - 7, 1));
    assert!(!g.write(u64::MAX, 1));

    assert_eq!(g.output(1, 0x1000, 5), Some(5));
    assert_eq!(g.output(2, DATA_SIZE - 5, 5), Some(5));
    assert_eq!(g.output(1, DATA_SIZE - 5, 6), None);
    assert_eq!(g.output(1, DATA_SIZE + 1, 0), None);
    assert_eq!(g.output(1, 0, u64::MAX), None);
    // Only standard output and standard error.
    assert_eq!(g.output(0, 0x1000, 5), None);
    assert_eq!(g.output(3, 0x1000, 5), None);
}

#[test]
fn start_gives_the_registers_of_the_layout() {
    let g = gate();
    let r = g.start(0x8000, CODE + 64).unwrap();
    assert_eq!(
        (r.rt, r.rs, r.ra, r.rc, r.rb),
        (CODE + 64, BASE + 0x8000, BASE, CODE, BASE)
    );
    // A stack pointer outside the region, a start outside the code cache.
    assert!(g.start(DATA_SIZE, CODE + 64).is_none());
    assert!(g.start(0x8000, CODE - 4).is_none());
    assert!(g.start(0x8000, CODE + 66).is_none());
    assert!(g.start(0x8000, CODE + CODE_SIZE).is_none());
}

#[test]
fn resume_goes_on_only_in_the_code_cache() {
    let g = gate();
    assert_eq!(g.resume(CODE + 128), Some(CODE + 128));
    assert_eq!(g.resume(CODE + CODE_SIZE - 4), Some(CODE + CODE_SIZE - 4));
    assert_eq!(g.resume(BASE), None);
    assert_eq!(g.resume(CODE + 2), None);
    assert_eq!(g.resume(CODE - 4), None);
    assert_eq!(g.resume(CODE + CODE_SIZE), None);
    assert_eq!(g.resume(0), None);
}
