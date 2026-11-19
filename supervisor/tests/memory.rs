//! The guest's address space, over a host layer that only notes which pages
//! are mapped.

use checker::gate::{Gate, Host, PAGE_SIZE};
use std::collections::HashSet;
use supervisor::Memory;

const BASE: u64 = 1 << 36;
const CODE: u64 = 1 << 40;
const PAGE: u64 = 16384;
/// What the loader left free.
const LO: u64 = 0x50_0000;
const HI: u64 = 0xE000_0000;
/// Where the arena for `mmap` starts: after a quarter of the free space, at
/// most 1 GiB, for `brk`.
const ARENA: u64 = LO + (HI - LO) / 4 / PAGE * PAGE;

const ENOMEM: u64 = -12i64 as u64;
const EINVAL: u64 = -22i64 as u64;
const RW: u64 = 3;
const ANON: u64 = 0x22;

/// A host layer that notes which pages are mapped. `read` says whether the
/// page of an address is.
#[derive(Default)]
struct Pages(HashSet<u64>);

impl Host for Pages {
    fn reserve_region(&mut self, _len: u64) -> Option<u64> {
        Some(BASE)
    }
    fn reserve_code(&mut self, _len: u64) -> Option<u64> {
        Some(CODE - PAGE_SIZE)
    }
    fn write_page(&mut self, _addr: u64, _words: &[u32; 45]) {}
    fn write_addr(&mut self, _addr: u64, _value: u64) {}
    fn write_code(&mut self, _addr: u64, _word: u32) {}
    fn read(&self, addr: u64) -> Option<u64> {
        self.0.contains(&(addr / PAGE)).then_some(0)
    }
    fn write(&mut self, _addr: u64, _value: u64) -> bool {
        false
    }
    fn output(&mut self, _fd: u32, _addr: u64, _len: u64) -> u64 {
        0
    }
    fn map(&mut self, addr: u64, len: u64) -> bool {
        if len == 0 || addr % PAGE != 0 || len % PAGE != 0 {
            return false;
        }
        self.0.extend(addr / PAGE..(addr + len) / PAGE);
        true
    }
    fn unmap(&mut self, addr: u64, len: u64) -> bool {
        if len == 0 || addr % PAGE != 0 || len % PAGE != 0 {
            return false;
        }
        for p in addr / PAGE..(addr + len) / PAGE {
            self.0.remove(&p);
        }
        true
    }
}

fn setup() -> (Gate<Pages>, Memory) {
    (
        Gate::setup(Pages::default(), 0).unwrap(),
        Memory::new(PAGE, LO, HI),
    )
}

fn has(g: &Gate<Pages>, addr: u64) -> bool {
    g.read(addr).is_some()
}

#[test]
fn mmap_gives_memory_in_the_arena() {
    let (mut g, mut m) = setup();
    let a = m.mmap(&mut g, 0, 100, RW, ANON);
    let b = m.mmap(&mut g, 0, 3 * PAGE, RW, ANON);
    assert_eq!((a, b), (ARENA, ARENA + PAGE));
    assert!(has(&g, a) && has(&g, b) && has(&g, b + 3 * PAGE - 8));
    assert!(!has(&g, b + 3 * PAGE));
    // A hint is not followed.
    assert_eq!(
        m.mmap(&mut g, 0x1234_0000, PAGE, RW, ANON),
        ARENA + 4 * PAGE
    );
    // Files, shared memory, nothing at all, more than there is.
    assert_eq!(m.mmap(&mut g, 0, PAGE, RW, 0x02), EINVAL);
    assert_eq!(m.mmap(&mut g, 0, PAGE, RW, 0x21), EINVAL);
    assert_eq!(m.mmap(&mut g, 0, 0, RW, ANON), EINVAL);
    assert_eq!(m.mmap(&mut g, 0, HI - ARENA + 1, RW, ANON), ENOMEM);
    assert_eq!(m.mmap(&mut g, 0, u64::MAX, RW, ANON), ENOMEM);
}

#[test]
fn munmap_takes_memory_away_and_it_is_used_again() {
    let (mut g, mut m) = setup();
    let a = m.mmap(&mut g, 0, 4 * PAGE, RW, ANON);
    let b = m.mmap(&mut g, 0, PAGE, RW, ANON);
    // The two pages in the middle.
    assert_eq!(m.munmap(&mut g, a + PAGE, 2 * PAGE), 0);
    assert!(has(&g, a) && !has(&g, a + PAGE) && !has(&g, a + 2 * PAGE) && has(&g, a + 3 * PAGE));
    assert!(has(&g, b));
    // Too large for the hole, then one that fits.
    assert_eq!(m.mmap(&mut g, 0, 3 * PAGE, RW, ANON), b + PAGE);
    assert_eq!(m.mmap(&mut g, 0, 2 * PAGE, RW, ANON), a + PAGE);
    // Not a page, nothing, not in the arena.
    assert_eq!(m.munmap(&mut g, a + 8, PAGE), EINVAL);
    assert_eq!(m.munmap(&mut g, a, 0), EINVAL);
    assert_eq!(m.munmap(&mut g, LO, PAGE), EINVAL);
    assert_eq!(m.munmap(&mut g, 0x4000, PAGE), EINVAL);
    assert_eq!(m.munmap(&mut g, HI - PAGE, 2 * PAGE), EINVAL);
}

#[test]
fn memory_without_access_comes_with_mprotect() {
    let (mut g, mut m) = setup();
    let a = m.mmap(&mut g, 0, 4 * PAGE, 0, ANON);
    assert_eq!(a, ARENA);
    assert!(!has(&g, a));
    // Nothing else is placed there.
    assert_eq!(m.mmap(&mut g, 0, PAGE, RW, ANON), a + 4 * PAGE);
    assert_eq!(m.mprotect(&mut g, a + PAGE, 2 * PAGE, RW), 0);
    assert!(!has(&g, a) && has(&g, a + PAGE) && has(&g, a + 2 * PAGE) && !has(&g, a + 3 * PAGE));
    // Free pages cannot be protected; the loader's memory is left alone.
    assert_eq!(m.mprotect(&mut g, a + 5 * PAGE, PAGE, RW), ENOMEM);
    assert_eq!(m.mprotect(&mut g, 0x40_0000, PAGE, 1), 0);
    assert_eq!(m.mprotect(&mut g, a + 1, PAGE, RW), EINVAL);
}

#[test]
fn a_fixed_address_has_to_be_in_the_arena() {
    let (mut g, mut m) = setup();
    let fixed = ANON | 0x10;
    assert_eq!(
        m.mmap(&mut g, ARENA + 8 * PAGE, PAGE, RW, fixed),
        ARENA + 8 * PAGE
    );
    assert!(has(&g, ARENA + 8 * PAGE));
    // Over the context block, the program, the stack, the space for brk.
    for addr in [0x4000, 0x40_0000, 0xEFF0_0000, LO] {
        assert_eq!(m.mmap(&mut g, addr, PAGE, RW, fixed), ENOMEM);
        assert!(!has(&g, addr));
    }
    // An address that is not a page's: not valid, as Linux says inside
    // the address space, and no memory beyond the 2^39 bytes the guest is
    // told of. gVisor asks this to find the size.
    assert_eq!(m.mmap(&mut g, ARENA + 8, PAGE, RW, fixed), EINVAL);
    assert_eq!(m.mmap(&mut g, (1 << 39) - PAGE - 1, 512, 0, fixed), EINVAL);
    assert_eq!(m.mmap(&mut g, (1 << 48) - PAGE - 1, 512, 0, fixed), ENOMEM);
    // Without replacing what is there.
    let noreplace = ANON | 0x10_0000;
    assert_eq!(
        m.mmap(&mut g, ARENA + 8 * PAGE, PAGE, RW, noreplace),
        -17i64 as u64
    );
    assert_eq!(
        m.mmap(&mut g, ARENA + 9 * PAGE, PAGE, RW, noreplace),
        ARENA + 9 * PAGE
    );
}

#[test]
fn brk_moves_in_its_space() {
    let (mut g, mut m) = setup();
    assert_eq!(m.brk(&mut g, 0), LO);
    assert_eq!(m.brk(&mut g, LO + 100), LO + 100);
    assert!(has(&g, LO) && !has(&g, LO + PAGE));
    assert_eq!(m.brk(&mut g, LO + 3 * PAGE), LO + 3 * PAGE);
    assert!(has(&g, LO + 2 * PAGE) && !has(&g, LO + 3 * PAGE));
    assert_eq!(m.brk(&mut g, LO + PAGE), LO + PAGE);
    assert!(has(&g, LO) && !has(&g, LO + PAGE));
    // Below the start and past the end: the break stays.
    assert_eq!(m.brk(&mut g, LO - 1), LO + PAGE);
    assert_eq!(m.brk(&mut g, ARENA + 1), LO + PAGE);
    assert_eq!(m.brk(&mut g, ARENA), ARENA);
    assert_eq!(m.mmap(&mut g, 0, PAGE, RW, ANON), ARENA);
}
