//! The guest's address space, over a host layer that only notes which pages
//! are mapped.

use checker::account::Account;
use checker::gate::{Gate, Host, PAGE_SIZE};
use std::collections::{HashMap, HashSet};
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

thread_local! {
    /// How many pages this thread's host layer has given as fresh memory.
    static FRESH: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

fn fresh() -> u64 {
    FRESH.with(|n| n.get())
}

/// A host layer that notes which pages are mapped. `read` says whether the
/// page of an address is. For a page of a memory object it gives the
/// object's number, the page of the object, and whether it is writable, as
/// `object << 32 | page << 1 | writable`.
#[derive(Default)]
struct Pages(HashSet<u64>, HashMap<u64, u64>, u64, Free);

/// An account without a limit: these tests are not about the count of
/// memory.
struct Free(Account);

impl Default for Free {
    fn default() -> Free {
        Free(Account::new(u64::MAX))
    }
}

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
        let page = addr / PAGE;
        self.0
            .contains(&page)
            .then(|| self.1.get(&page).copied().unwrap_or(0))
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
        for p in addr / PAGE..(addr + len) / PAGE {
            self.0.insert(p);
            self.1.remove(&p);
            FRESH.with(|n| n.set(n.get() + 1));
        }
        true
    }
    fn unmap(&mut self, addr: u64, len: u64) -> bool {
        if len == 0 || addr % PAGE != 0 || len % PAGE != 0 {
            return false;
        }
        for p in addr / PAGE..(addr + len) / PAGE {
            self.0.remove(&p);
            self.1.remove(&p);
        }
        true
    }
    fn new_object(&mut self) -> Option<u64> {
        self.2 += 1;
        Some(self.2)
    }
    fn map_object(
        &mut self,
        addr: u64,
        len: u64,
        object: u64,
        offset: u64,
        writable: bool,
    ) -> bool {
        if len == 0 || addr % PAGE != 0 || len % PAGE != 0 || offset % PAGE != 0 {
            return false;
        }
        if object == 0 || object > self.2 {
            return false;
        }
        for (i, p) in (addr / PAGE..(addr + len) / PAGE).enumerate() {
            self.0.insert(p);
            let at = offset / PAGE + i as u64;
            self.1.insert(p, object << 32 | at << 1 | writable as u64);
        }
        true
    }
    fn image_size(&self) -> u64 {
        0
    }
    fn read_image(&mut self, _addr: u64, _len: u64, _offset: u64) -> u64 {
        0
    }
    fn clock(&self, _which: u32) -> u64 {
        0
    }
    fn input(&mut self, _addr: u64, _len: u64) -> u64 {
        0
    }
    fn wait(&mut self, _ns: u64, _what: u32) {}
    fn terminal(&self) -> u64 {
        0
    }
    fn signals(&mut self) -> u64 {
        0
    }
    fn random(&mut self, _addr: u64, _len: u64) -> bool {
        false
    }
    fn file(&mut self, _op: u32, _handle: u64, _addr: u64, _len: u64, _arg: u64) -> u64 {
        0
    }
    fn net(&mut self, _op: u32, _handle: u64, _addr: u64, _len: u64, _arg: u64) -> u64 {
        0
    }
    fn named(
        &mut self,
        _op: u32,
        _handle: u64,
        _name: &[u8],
        _other: &[u8],
        _addr: u64,
        _len: u64,
        _arg: u64,
    ) -> u64 {
        0
    }
    fn network(&self) -> bool {
        false
    }
    fn loopback(&self) -> bool {
        false
    }
    fn connect(&mut self, _address: [u8; 4], _port: u16, _kind: u64) -> u64 {
        0
    }
    fn account(&mut self) -> &mut Account {
        &mut self.3.0
    }
    fn over(&mut self) {}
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
    assert_eq!(m.mmap(&mut g, 0, HI - LO + 1, RW, ANON), ENOMEM);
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

/// When the arena is full, it takes the space `brk` has not used, and the
/// break stays where it is: as on Linux, where the two meet.
#[test]
fn a_full_arena_takes_what_brk_has_not_used() {
    let (mut g, mut m) = setup();
    assert_eq!(m.brk(&mut g, LO + 3 * PAGE), LO + 3 * PAGE);
    let a = m.mmap(&mut g, 0, HI - ARENA, RW, ANON);
    assert_eq!(a, ARENA);
    // Nothing is taken until the arena is full; then the rest of brk's.
    let b = m.mmap(&mut g, 0, 2 * PAGE, RW, ANON);
    assert_eq!(b, LO + 3 * PAGE);
    assert!(has(&g, b) && has(&g, b + PAGE) && has(&g, LO + 2 * PAGE));
    // The break can go down and up again, but not into the arena.
    assert_eq!(m.brk(&mut g, LO + PAGE), LO + PAGE);
    assert_eq!(m.brk(&mut g, LO + 3 * PAGE), LO + 3 * PAGE);
    assert_eq!(m.brk(&mut g, LO + 4 * PAGE), LO + 3 * PAGE);
    // What it took is the arena's: it can be unmapped and used again.
    assert_eq!(m.munmap(&mut g, b, 2 * PAGE), 0);
    assert!(!has(&g, b));
    assert_eq!(m.mmap(&mut g, 0, PAGE, RW, ANON), b);
    assert_eq!(m.mmap(&mut g, 0, (ARENA - LO) - 3 * PAGE, RW, ANON), ENOMEM);
    assert_eq!(
        m.mmap(&mut g, 0, (ARENA - LO) - 4 * PAGE, RW, ANON),
        b + PAGE
    );
}

/// Memory the guest says it does not need any more is given anew where it
/// is the guest's own, and nowhere else: not where there is address space
/// only, and not where a memory object is mapped.
#[test]
fn memory_that_is_not_needed_is_fresh_memory() {
    let (mut g, mut m) = setup();
    let a = m.mmap(&mut g, 0, 2 * PAGE, RW, ANON);
    let reserved = m.mmap(&mut g, 0, PAGE, 0, ANON);
    let made = g.new_object().unwrap();
    let object = m.mmap_object(&mut g, 0, PAGE, RW, 0x01, made, 3 * PAGE);
    assert_eq!(m.brk(&mut g, LO + 2 * PAGE), LO + 2 * PAGE);
    let before = fresh();
    // Everything from the start of `brk`'s space to behind the object.
    assert_eq!(m.discard(&mut g, LO, object + PAGE - LO), 0);
    // Two pages of `brk` and two of `mmap` were mapped anew.
    assert_eq!(fresh() - before, 4);
    assert!(has(&g, LO) && has(&g, LO + PAGE) && !has(&g, LO + 2 * PAGE));
    assert!(has(&g, a) && has(&g, a + PAGE));
    assert!(!has(&g, reserved));
    assert_eq!(g.read(object), shared(made, 3, true));
    // Part of a page counts as the page.
    let before = fresh();
    assert_eq!(m.discard(&mut g, a, 1), 0);
    assert_eq!(fresh() - before, 1);
    // Not a page's address, and a range that wraps around.
    assert_eq!(m.discard(&mut g, a + 8, PAGE), EINVAL);
    assert_eq!(m.discard(&mut g, a, u64::MAX), EINVAL);
    // Memory the loader set up, and no memory at all: nothing happens.
    let before = fresh();
    assert_eq!(m.discard(&mut g, 0x4000, PAGE), 0);
    assert_eq!(m.discard(&mut g, HI, PAGE), 0);
    assert_eq!(fresh(), before);
}

/// What the fake host layer says of a page of a memory object.
fn shared(object: u64, at: u64, writable: bool) -> Option<u64> {
    Some(object << 32 | at << 1 | writable as u64)
}

#[test]
fn a_memory_object_is_mapped_where_and_how_the_guest_asks() {
    const SHARED: u64 = 0x01;
    const FIXED: u64 = 0x10;
    let (mut g, mut m) = setup();
    let o = g.new_object().unwrap();
    // Two pages from the object's page 3 on, writable.
    let a = m.mmap_object(&mut g, 0, 2 * PAGE, RW, SHARED, o, 3 * PAGE);
    assert_eq!(a, ARENA);
    assert_eq!(g.read(a), shared(o, 3, true));
    assert_eq!(g.read(a + PAGE), shared(o, 4, true));
    assert!(!has(&g, a + 2 * PAGE));
    // The same pages again, somewhere else, to read only.
    let b = m.mmap_object(&mut g, 0, 2 * PAGE, 1, SHARED, o, 3 * PAGE);
    assert_eq!(b, ARENA + 2 * PAGE);
    assert_eq!(g.read(b + PAGE), shared(o, 4, false));
    // `mprotect` makes one page of it writable, and read-only again.
    assert_eq!(m.mprotect(&mut g, b + PAGE, PAGE, RW), 0);
    assert_eq!(g.read(b), shared(o, 3, false));
    assert_eq!(g.read(b + PAGE), shared(o, 4, true));
    assert_eq!(m.mprotect(&mut g, b + PAGE, PAGE, 1), 0);
    assert_eq!(g.read(b + PAGE), shared(o, 4, false));
    // At a fixed address, over what is there.
    assert_eq!(m.mmap_object(&mut g, a, PAGE, RW, SHARED | FIXED, o, 0), a);
    assert_eq!(g.read(a), shared(o, 0, true));
    assert_eq!(g.read(a + PAGE), shared(o, 4, true));
    // Plain memory over it is plain memory.
    assert_eq!(m.mmap(&mut g, a, PAGE, RW, ANON | FIXED), a);
    assert_eq!(g.read(a), Some(0));
    // `munmap` takes it away, and the pages are free again.
    assert_eq!(m.munmap(&mut g, a, 4 * PAGE), 0);
    assert!(!has(&g, a + PAGE) && !has(&g, b));
    assert_eq!(m.mmap(&mut g, 0, PAGE, RW, ANON), a);
}

#[test]
fn a_memory_object_is_not_mapped_in_other_ways() {
    const SHARED: u64 = 0x01;
    const PRIVATE: u64 = 0x02;
    let (mut g, mut m) = setup();
    let o = g.new_object().unwrap();
    // Not private, not without access, not from the middle of a page, and
    // not an object that does not exist.
    assert_eq!(m.mmap_object(&mut g, 0, PAGE, RW, PRIVATE, o, 0), EINVAL);
    assert_eq!(m.mmap_object(&mut g, 0, PAGE, 0, SHARED, o, 0), EINVAL);
    assert_eq!(m.mmap_object(&mut g, 0, PAGE, RW, SHARED, o, 4096), EINVAL);
    assert_eq!(m.mmap_object(&mut g, 0, PAGE, RW, SHARED, o + 1, 0), ENOMEM);
    assert_eq!(m.mmap_object(&mut g, 0, 0, RW, SHARED, o, 0), EINVAL);
    // Nothing was taken.
    assert_eq!(m.mmap(&mut g, 0, PAGE, RW, ANON), ARENA);
}
