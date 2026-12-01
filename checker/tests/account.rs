//! The count of a tenant's memory, which the gate keeps on the tenant's
//! account: what `map`, `unmap`, `map_object`, `install` and `setup` take
//! and give back, and that nothing is given beyond the limit. The proofs
//! are in `refinement/CheckerProof/Account.lean` and `Gate.lean`; these
//! are the same statements tried on the compiled code, and one long run
//! against a count that is kept the simple way.

use checker::DATA_SIZE;
use checker::account::{Account, OBJECTS, SANDBOXES};
use checker::gate::{Gate, Host, PAGE_SIZE};
use std::collections::{BTreeMap, BTreeSet};

const PAGE: u64 = PAGE_SIZE;
/// A word the checker accepts anywhere in the code cache: `mov x0, x1`.
const WORD: u32 = 0xAA0103E0;

/// What the gates of one tenant share: the account, and what the test
/// wants to know of the host layer.
struct World {
    account: Account,
    /// How often the gate said that the limit would be passed.
    over: u32,
    /// How often the host was asked to map or unmap, and to write code.
    mapped: u32,
    written: u32,
    /// The host refuses to map from now on.
    refuse: bool,
}

/// A host layer for one sandbox of a tenant. It maps nothing; it says yes
/// unless it is told to refuse, and counts what it is asked.
struct Counting {
    world: *mut World,
    region: u64,
    code: u64,
}

impl Counting {
    fn world(&mut self) -> &mut World {
        // One thread, and no reference is kept across a call.
        unsafe { &mut *self.world }
    }
}

impl Host for Counting {
    fn reserve_region(&mut self, _len: u64) -> Option<u64> {
        Some(self.region)
    }
    fn reserve_code(&mut self, _len: u64) -> Option<u64> {
        Some(self.code - PAGE_SIZE)
    }
    fn write_page(&mut self, _addr: u64, _words: &[u32; 45]) {}
    fn write_addr(&mut self, _addr: u64, _value: u64) {}
    fn write_code(&mut self, _addr: u64, _word: u32) {
        self.world().written += 1;
    }
    fn read(&self, _addr: u64) -> Option<u64> {
        None
    }
    fn write(&mut self, _addr: u64, _value: u64) -> bool {
        true
    }
    fn output(&mut self, _fd: u32, _addr: u64, len: u64) -> u64 {
        len
    }
    fn map(&mut self, _addr: u64, _len: u64) -> bool {
        self.world().mapped += 1;
        !self.world().refuse
    }
    fn unmap(&mut self, _addr: u64, _len: u64) -> bool {
        self.world().mapped += 1;
        !self.world().refuse
    }
    fn new_object(&mut self) -> Option<u64> {
        Some(0)
    }
    fn map_object(&mut self, _addr: u64, _len: u64, _o: u64, _off: u64, _w: bool) -> bool {
        self.world().mapped += 1;
        !self.world().refuse
    }
    fn image_size(&self) -> u64 {
        0
    }
    fn read_image(&mut self, _addr: u64, len: u64, _offset: u64) -> u64 {
        len
    }
    fn clock(&self, _which: u32) -> u64 {
        0
    }
    fn input(&mut self, _addr: u64, len: u64) -> u64 {
        len
    }
    fn wait(&mut self, _ns: u64, _what: u32) {}
    fn terminal(&self) -> u64 {
        0
    }
    fn signals(&mut self) -> u64 {
        0
    }
    fn random(&mut self, _addr: u64, _len: u64) -> bool {
        true
    }
    fn file(&mut self, _op: u32, _handle: u64, _addr: u64, len: u64, _arg: u64) -> u64 {
        len
    }
    fn net(&mut self, _op: u32, _handle: u64, _addr: u64, len: u64, _arg: u64) -> u64 {
        len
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
        &mut self.world().account
    }
    fn over(&mut self) {
        self.world().over += 1;
    }
}

/// A tenant that may have `limit` pages, without a sandbox yet.
fn tenant(limit: u64) -> *mut World {
    Box::leak(Box::new(World {
        account: Account::new(limit),
        over: 0,
        mapped: 0,
        written: 0,
        refuse: false,
    }))
}

/// The `n`th sandbox of the tenant, if it gets one.
fn sandbox(world: *mut World, n: u64) -> Option<Gate<Counting>> {
    let host = Counting {
        world,
        region: (1 << 36) + n * (1 << 35),
        code: (1 << 42) + n * (1 << 36),
    };
    Gate::setup(host, 0)
}

fn used(world: *mut World) -> u64 {
    unsafe { (*world).account.used() }
}

fn over(world: *mut World) -> u32 {
    unsafe { (*world).over }
}

fn asked(world: *mut World) -> u32 {
    unsafe { (*world).mapped }
}

fn written(world: *mut World) -> u32 {
    unsafe { (*world).written }
}

fn refuse(world: *mut World, refuse: bool) {
    unsafe { (*world).refuse = refuse }
}

#[test]
fn a_sandbox_is_two_pages_of_code_memory() {
    let w = tenant(5);
    assert_eq!(used(w), 0);
    assert!(sandbox(w, 0).is_some());
    assert_eq!(used(w), 2);
    assert!(sandbox(w, 1).is_some());
    assert_eq!(used(w), 4);
    // There is one page left, and a sandbox is two.
    assert!(sandbox(w, 2).is_none());
    assert_eq!((used(w), over(w)), (4, 1));
    assert_eq!(unsafe { (*w).account.limit() }, 5);
}

/// A sandbox of the tenant with its region at `region` and its code
/// cache at `code`, if it gets one.
fn sandbox_at(world: *mut World, region: u64, code: u64) -> Option<Gate<Counting>> {
    Gate::setup(
        Counting {
            world,
            region,
            code,
        },
        0,
    )
}

fn sandboxes(world: *mut World) -> usize {
    unsafe { (*world).account.sandboxes() }
}

/// `setup` gives no sandbox that shares a byte with another one of the
/// tenant: the account notes where they lie, and nobody else has to ask.
#[test]
fn a_sandbox_that_shares_a_byte_with_another_is_not_given() {
    const REGION: u64 = 1 << 36;
    const CODE: u64 = 1 << 42;
    // What a sandbox takes: its region with the guard zone, and the
    // nucleus's page with the code cache.
    let data = DATA_SIZE + checker::gate::GUARD;
    let code = PAGE_SIZE + checker::CODE_SIZE;
    let w = tenant(100);
    assert!(sandbox_at(w, REGION, CODE).is_some());
    assert_eq!((sandboxes(w), used(w)), (1, 2));
    // The same place again.
    assert!(sandbox_at(w, REGION, CODE).is_none());
    // The region one byte into the first one's guard zone, from below and
    // from above.
    assert!(sandbox_at(w, REGION + data - 1, CODE + (1 << 40)).is_none());
    assert!(sandbox_at(w, REGION - data + 1, CODE + (1 << 40)).is_none());
    // The code cache one word into the first one's, and the nucleus's
    // page one word into the first one's code cache.
    assert!(sandbox_at(w, REGION + (1 << 38), CODE - code + 4).is_none());
    assert!(sandbox_at(w, REGION + (1 << 38), CODE + code - 4).is_none());
    // The region in the first one's code cache, and the code cache over
    // the first one's region.
    assert!(sandbox_at(w, CODE + PAGE, CODE + (1 << 40)).is_none());
    assert!(sandbox_at(w, REGION + (1 << 38), REGION + PAGE).is_none());
    // None of these was noted, none took memory, and none was over the
    // limit.
    assert_eq!((sandboxes(w), used(w), over(w)), (1, 2, 0));
    // Right behind the first one, and right before it.
    assert!(sandbox_at(w, REGION + data, CODE + code).is_some());
    assert!(sandbox_at(w, REGION - data, CODE - code).is_some());
    assert_eq!((sandboxes(w), used(w), over(w)), (3, 6, 0));
    // Each of the three is in the way now.
    assert!(sandbox_at(w, REGION + data, CODE + (1 << 40)).is_none());
    assert!(sandbox_at(w, REGION + (1 << 38), CODE - code).is_none());
    assert_eq!((sandboxes(w), used(w), over(w)), (3, 6, 0));
}

/// Two tenants have two accounts, and neither knows the other's
/// sandboxes: that they share no memory is the host's to see to.
#[test]
fn an_account_notes_its_own_tenants_sandboxes_only() {
    let (v, w) = (tenant(100), tenant(100));
    assert!(sandbox(v, 0).is_some());
    assert!(sandbox(w, 0).is_some());
    assert!(sandbox(v, 0).is_none());
    assert_eq!((sandboxes(v), sandboxes(w)), (1, 1));
}

#[test]
fn a_tenant_has_no_more_sandboxes_than_the_account_notes() {
    let w = tenant(u64::MAX);
    for n in 0..SANDBOXES as u64 {
        assert!(sandbox(w, n).is_some(), "sandbox {n}");
    }
    assert_eq!(sandboxes(w), SANDBOXES);
    assert!(sandbox(w, SANDBOXES as u64).is_none());
    assert_eq!(
        (sandboxes(w), used(w), over(w)),
        (SANDBOXES, 2 * SANDBOXES as u64, 0)
    );
}

#[test]
fn mapping_takes_the_pages_that_were_not_the_tenants_own() {
    let w = tenant(100);
    let mut g = sandbox(w, 0).unwrap();
    assert!(g.map(4 * PAGE, 3 * PAGE));
    assert_eq!(used(w), 2 + 3);
    // The same pages again are no more memory.
    assert!(g.map(4 * PAGE, 3 * PAGE));
    assert!(g.map(5 * PAGE, PAGE));
    assert_eq!(used(w), 2 + 3);
    // Two of these five are new.
    assert!(g.map(2 * PAGE, 5 * PAGE));
    assert_eq!(used(w), 2 + 5);
    // The first and the last page of a region.
    assert!(g.map(0, PAGE));
    assert!(g.map(DATA_SIZE - PAGE, PAGE));
    assert_eq!(used(w), 2 + 7);
    // Nothing, and what is no range of whole pages, takes nothing.
    assert!(g.map(64 * PAGE, 0));
    assert!(!g.map(64 * PAGE + 1, PAGE));
    assert!(!g.map(64 * PAGE, PAGE + 1));
    assert!(!g.map(64 * PAGE, PAGE - 1));
    assert!(!g.map(64 * PAGE + PAGE / 2, PAGE));
    assert!(!g.map(64 * PAGE, PAGE / 2));
    assert!(!g.map(DATA_SIZE, PAGE));
    assert!(!g.map(DATA_SIZE - PAGE, 2 * PAGE));
    // Whole pages at the end of all addresses are no range of a region.
    assert!(!g.map(u64::MAX - PAGE + 1, PAGE));
    assert!(!g.map(u64::MAX - 2 * PAGE + 1, PAGE));
    assert_eq!((used(w), over(w)), (2 + 7, 0));
}

#[test]
fn unmapping_gives_back_the_pages_that_were_the_tenants_own() {
    let w = tenant(100);
    let mut g = sandbox(w, 0).unwrap();
    assert!(g.map(4 * PAGE, 4 * PAGE));
    assert_eq!(used(w), 2 + 4);
    // Two of these four were mapped.
    assert!(g.unmap(6 * PAGE, 4 * PAGE));
    assert_eq!(used(w), 2 + 2);
    // None of these.
    assert!(g.unmap(6 * PAGE, 4 * PAGE));
    assert!(g.unmap(100 * PAGE, 50 * PAGE));
    assert_eq!(used(w), 2 + 2);
    // What is no range of whole pages gives nothing back, and the host is
    // not asked.
    let before = asked(w);
    assert!(!g.unmap(4 * PAGE + 8, PAGE));
    assert!(!g.unmap(4 * PAGE, PAGE + 8));
    assert!(!g.unmap(4 * PAGE + PAGE / 2, PAGE));
    assert!(!g.unmap(4 * PAGE, PAGE / 2));
    assert!(!g.unmap(u64::MAX - PAGE + 1, PAGE));
    assert!(!g.unmap(u64::MAX - 2 * PAGE + 1, PAGE));
    assert_eq!((used(w), asked(w)), (2 + 2, before));
    assert!(g.unmap(0, DATA_SIZE));
    assert_eq!(used(w), 2);
    // Mapped anew, the pages are taken anew.
    assert!(g.map(4 * PAGE, 4 * PAGE));
    assert_eq!(used(w), 2 + 4);
    // Whatever the host says of an unmapping, the pages are gone.
    refuse(w, true);
    assert!(!g.unmap(4 * PAGE, 2 * PAGE));
    assert_eq!(used(w), 2 + 2);
}

#[test]
fn nothing_is_mapped_beyond_the_limit() {
    let w = tenant(10);
    let mut g = sandbox(w, 0).unwrap();
    assert!(g.map(0, 8 * PAGE));
    assert_eq!(used(w), 10);
    let before = asked(w);
    // One page more: the gate says no, tells the host layer, and does not
    // ask it to map.
    assert!(!g.map(8 * PAGE, PAGE));
    assert_eq!((used(w), over(w), asked(w)), (10, 1, before));
    // Seven pages that the tenant has and one that it has not.
    assert!(!g.map(PAGE, 8 * PAGE));
    assert_eq!((used(w), over(w), asked(w)), (10, 2, before));
    // What it has, it may map again.
    assert!(g.map(0, 8 * PAGE));
    assert_eq!((used(w), over(w)), (10, 2));
    // With a page given back there is room for one.
    assert!(g.unmap(0, PAGE));
    assert!(g.map(8 * PAGE, PAGE));
    assert!(!g.map(9 * PAGE, PAGE));
    assert_eq!((used(w), over(w)), (10, 3));
    // The limit is the tenant's, not the sandbox's.
    assert!(sandbox(w, 1).is_none());
    assert!(g.unmap(1 * PAGE, 2 * PAGE));
    let mut h = sandbox(w, 1).unwrap();
    assert!(!h.map(0, PAGE));
    assert!(g.unmap(3 * PAGE, PAGE));
    assert!(h.map(0, PAGE));
    assert!(!g.map(0, PAGE));
    assert_eq!(used(w), 10);
}

#[test]
fn what_the_host_layer_holds_counts_against_the_limit() {
    let w = tenant(10);
    let mut g = sandbox(w, 0).unwrap();
    unsafe { (*w).account.set_rest(5) };
    assert_eq!(unsafe { (*w).account.rest() }, 5);
    assert!(g.map(0, 3 * PAGE));
    assert!(!g.map(3 * PAGE, PAGE));
    assert_eq!((used(w), over(w)), (5, 1));
    unsafe { (*w).account.set_rest(4) };
    assert!(g.map(3 * PAGE, PAGE));
    // More than the limit by itself: nothing more is given, not even
    // nothing.
    unsafe { (*w).account.set_rest(11) };
    assert!(!g.map(3 * PAGE, PAGE));
    assert!(!g.map(64 * PAGE, 0));
    assert!(g.unmap(0, PAGE));
    assert_eq!(used(w), 5);
    unsafe { (*w).account.set_rest(u64::MAX) };
    assert!(!g.map(0, PAGE));
    assert_eq!(used(w), 5);
}

#[test]
fn a_mapping_the_host_refuses_leaves_nothing_counted() {
    let w = tenant(100);
    let mut g = sandbox(w, 0).unwrap();
    assert!(g.map(4 * PAGE, 2 * PAGE));
    assert_eq!(used(w), 2 + 2);
    refuse(w, true);
    // Four new pages: none of them is the tenant's afterwards.
    assert!(!g.map(10 * PAGE, 4 * PAGE));
    assert_eq!((used(w), over(w)), (2 + 2, 0));
    // One page that was the tenant's own and one that was not: there is
    // no memory at either now.
    assert!(!g.map(5 * PAGE, 2 * PAGE));
    assert_eq!(used(w), 2 + 1);
    refuse(w, false);
    assert!(g.map(4 * PAGE, 3 * PAGE));
    assert_eq!(used(w), 2 + 3);
}

#[test]
fn a_memory_object_is_counted_once_up_to_its_highest_page() {
    let w = tenant(100);
    let mut g = sandbox(w, 0).unwrap();
    let mut h = sandbox(w, 1).unwrap();
    assert_eq!(used(w), 4);
    // Pages 2 and 3 of object 7: counted up to page 4.
    assert!(g.map_object(0, 2 * PAGE, 7, 2 * PAGE, true));
    assert_eq!(used(w), 4 + 4);
    // The same pages elsewhere, in this sandbox and in another, and pages
    // below them: no more memory.
    assert!(g.map_object(8 * PAGE, 2 * PAGE, 7, 2 * PAGE, false));
    assert!(h.map_object(0, 2 * PAGE, 7, 2 * PAGE, true));
    assert!(h.map_object(4 * PAGE, 4 * PAGE, 7, 0, true));
    assert_eq!(used(w), 4 + 4);
    // One page further.
    assert!(h.map_object(16 * PAGE, 2 * PAGE, 7, 3 * PAGE, true));
    assert_eq!(used(w), 4 + 5);
    // Another object is counted by itself.
    assert!(g.map_object(16 * PAGE, PAGE, 0, 0, true));
    assert!(g.map_object(17 * PAGE, PAGE, OBJECTS - 1, 9 * PAGE, false));
    assert_eq!(used(w), 4 + 5 + 1 + 10);
    // An object the account does not count is not mapped, and the host is
    // not asked.
    let before = asked(w);
    assert!(!g.map_object(32 * PAGE, PAGE, OBJECTS, 0, true));
    assert!(!g.map_object(32 * PAGE, PAGE, u64::MAX, 0, true));
    // Neither is what is not whole pages, or reaches past all numbers.
    assert!(!g.map_object(32 * PAGE + 4, PAGE, 7, 0, true));
    assert!(!g.map_object(32 * PAGE, PAGE + 4, 7, 0, true));
    assert!(!g.map_object(32 * PAGE, PAGE, 7, 4, true));
    assert!(!g.map_object(32 * PAGE, PAGE, 7, u64::MAX - PAGE + 1, true));
    assert!(!g.map_object(32 * PAGE + PAGE / 2, PAGE, 7, 0, true));
    assert!(!g.map_object(32 * PAGE, PAGE / 2, 7, 0, true));
    assert!(!g.map_object(32 * PAGE, PAGE, 7, PAGE / 2, true));
    assert!(!g.map_object(u64::MAX - PAGE + 1, PAGE, 7, 0, true));
    assert!(!g.map_object(u64::MAX - 2 * PAGE + 1, PAGE, 7, 0, true));
    assert_eq!((used(w), over(w), asked(w)), (4 + 16, 0, before));
}

#[test]
fn a_memory_object_takes_the_place_of_the_tenants_own_pages() {
    let w = tenant(100);
    let mut g = sandbox(w, 0).unwrap();
    assert!(g.map(0, 4 * PAGE));
    assert_eq!(used(w), 2 + 4);
    // Two of the tenant's own pages make way for two pages of an object,
    // which is counted for two pages.
    assert!(g.map_object(PAGE, 2 * PAGE, 3, 0, true));
    assert_eq!(used(w), 2 + 2 + 2);
    // A page of an object is not the tenant's own: unmapping it gives
    // nothing back, and mapping the tenant's own memory there takes.
    assert!(g.unmap(PAGE, PAGE));
    assert_eq!(used(w), 2 + 2 + 2);
    assert!(g.map(PAGE, 2 * PAGE));
    assert_eq!(used(w), 2 + 4 + 2);
    // If the host refuses, the tenant's own pages there are gone all the
    // same, and the object stays counted as far as was asked.
    refuse(w, true);
    assert!(!g.map_object(0, 2 * PAGE, 3, 6 * PAGE, true));
    assert_eq!(used(w), 2 + 2 + 8);
}

#[test]
fn no_memory_object_is_mapped_beyond_the_limit() {
    let w = tenant(10);
    let mut g = sandbox(w, 0).unwrap();
    assert!(g.map(0, 4 * PAGE));
    assert!(g.map_object(8 * PAGE, 4 * PAGE, 1, 0, true));
    assert_eq!(used(w), 10);
    let before = asked(w);
    assert!(!g.map_object(16 * PAGE, PAGE, 1, 4 * PAGE, true));
    assert!(!g.map_object(16 * PAGE, PAGE, 2, 0, true));
    // Not even over the tenant's own pages, which would make room: the
    // object is counted first.
    assert!(!g.map_object(0, PAGE, 2, 0, true));
    assert_eq!((used(w), over(w), asked(w)), (10, 3, before));
    // What is counted already can be mapped anywhere.
    assert!(g.map_object(16 * PAGE, 4 * PAGE, 1, 0, false));
    assert!(g.map_object(0, 2 * PAGE, 1, 2 * PAGE, false));
    assert_eq!(used(w), 8);
    assert!(g.map_object(32 * PAGE, PAGE, 2, PAGE, true));
    assert_eq!(used(w), 10);
}

#[test]
fn translated_code_is_counted_by_the_page() {
    let w = tenant(8);
    let mut g = sandbox(w, 0).unwrap();
    let code = g.layout().code_base;
    assert_eq!(used(w), 2);
    // The first page of the code cache is counted since the sandbox is.
    assert!(g.install(code + 4, WORD));
    assert!(g.install(code + PAGE - 4, WORD));
    assert_eq!((used(w), written(w)), (2, 3));
    // The second page, and then the fourth with the third.
    assert!(g.install(code + PAGE, WORD));
    assert_eq!(used(w), 3);
    assert!(g.install(code + 3 * PAGE + 8, WORD));
    assert_eq!(used(w), 5);
    // Pages that are counted are written without more.
    assert!(g.install(code + 2 * PAGE, WORD));
    assert!(g.install(code + 4, WORD));
    assert_eq!(used(w), 5);
    // What the checker refuses takes nothing.
    assert!(!g.install(code + 6 * PAGE, 0xD4000001));
    assert!(!g.install(code, WORD));
    assert_eq!((used(w), over(w)), (5, 0));
    // The seventh page would be nine pages of code memory: one too many.
    // Nothing is written.
    let before = written(w);
    assert!(!g.install(code + 7 * PAGE, WORD));
    assert_eq!((used(w), over(w), written(w)), (5, 1, before));
    assert!(g.install(code + 6 * PAGE, WORD));
    assert_eq!(used(w), 8);
    assert!(!g.install(code + 7 * PAGE, WORD));
    // Pages of a region count against the same limit.
    assert!(!g.map(0, PAGE));
    assert_eq!((used(w), over(w)), (8, 3));
}

#[test]
fn calls_that_map_nothing_take_nothing() {
    let w = tenant(100);
    let mut g = sandbox(w, 0).unwrap();
    assert!(g.map(0, 4 * PAGE));
    let before = used(w);
    assert_eq!(g.read(0), None);
    assert!(g.write(8, 1));
    assert_eq!(g.output(1, 0, 16), Some(16));
    assert_eq!(g.new_object(), Some(0));
    assert_eq!(g.read_image(0, 16, 0), Some(16));
    assert_eq!(g.input(0, 16), Some(16));
    assert!(g.random(0, 16));
    assert_eq!(g.file(1, 0, 0, 16, 0), Some(16));
    assert_eq!(g.net(1, 0, 0, 16, 0), Some(16));
    g.wait(0, 0);
    g.signals();
    g.terminal();
    g.clock(0);
    g.image_size();
    assert_eq!((used(w), over(w)), (before, 0));
}

/// A host layer that does not keep the account as it should: it hands
/// out one of two accounts, whichever the test says.
struct Fickle {
    accounts: *mut [Account; 2],
    which: *mut usize,
}

impl Host for Fickle {
    fn reserve_region(&mut self, _len: u64) -> Option<u64> {
        Some(1 << 36)
    }
    fn reserve_code(&mut self, _len: u64) -> Option<u64> {
        Some((1 << 42) - PAGE_SIZE)
    }
    fn write_page(&mut self, _addr: u64, _words: &[u32; 45]) {}
    fn write_addr(&mut self, _addr: u64, _value: u64) {}
    fn write_code(&mut self, _addr: u64, _word: u32) {}
    fn read(&self, _addr: u64) -> Option<u64> {
        None
    }
    fn write(&mut self, _addr: u64, _value: u64) -> bool {
        false
    }
    fn output(&mut self, _fd: u32, _addr: u64, _len: u64) -> u64 {
        0
    }
    fn map(&mut self, _addr: u64, _len: u64) -> bool {
        true
    }
    fn unmap(&mut self, _addr: u64, _len: u64) -> bool {
        true
    }
    fn new_object(&mut self) -> Option<u64> {
        None
    }
    fn map_object(&mut self, _addr: u64, _len: u64, _o: u64, _off: u64, _w: bool) -> bool {
        false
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
        // One thread, and no reference is kept across a call.
        unsafe { &mut (*self.accounts)[*self.which] }
    }
    fn over(&mut self) {}
}

/// The proofs assume that the host layer keeps the account. With one that
/// does not, the count is wrong, but an account never has less than
/// nothing: pages given back to an account that they were not taken from
/// leave it empty.
#[test]
fn an_account_never_has_less_than_nothing() {
    let accounts: *mut [Account; 2] = Box::leak(Box::new([Account::new(100), Account::new(100)]));
    let which: *mut usize = Box::leak(Box::new(0));
    let used = |n: usize| unsafe { (*accounts)[n].used() };
    let mut g = Gate::setup(Fickle { accounts, which }, 0).unwrap();
    assert!(g.map(0, 4 * PAGE));
    assert_eq!((used(0), used(1)), (6, 0));
    // The pages go back to an account that never had them.
    unsafe { *which = 1 };
    assert!(g.unmap(0, 3 * PAGE));
    assert_eq!((used(0), used(1)), (6, 0));
    // It is an account like any other afterwards.
    assert!(g.map(0, 2 * PAGE));
    assert_eq!((used(0), used(1)), (6, 2));
    // Three pages are the tenant's own by the gate's table, and two are
    // on this account.
    assert!(g.unmap(0, 4 * PAGE));
    assert_eq!((used(0), used(1)), (6, 0));
}

/// Random numbers that are the same at every run.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// Three sandboxes of one tenant, mapped and unmapped at random, with a
/// host that refuses now and then, against a count kept the simple way:
/// the set of each sandbox's own pages, the highest page of each object,
/// and the highest page of each code cache. After every call the account
/// says what the simple count says, and never more than the limit.
#[test]
fn the_account_is_the_sum_of_what_the_sandboxes_hold() {
    const LIMIT: u64 = 400;
    let w = tenant(LIMIT);
    let mut gates: Vec<Gate<Counting>> = (0..3).map(|n| sandbox(w, n).unwrap()).collect();
    let mut own: Vec<BTreeSet<u64>> = vec![BTreeSet::new(); 3];
    let mut code: Vec<u64> = vec![2; 3];
    let mut marks: BTreeMap<u64, u64> = BTreeMap::new();
    let mut random = Random(0x9E37_79B9_7F4A_7C15);
    let (mut refused, mut over_limit) = (0, 0);
    for step in 0..40_000 {
        let n = random.below(3) as usize;
        let lo = random.below(96);
        let pages = random.below(24);
        let range = lo..lo + pages;
        let says_no = random.below(16) == 0;
        refuse(w, says_no);
        let sum = |own: &Vec<BTreeSet<u64>>, code: &Vec<u64>, marks: &BTreeMap<u64, u64>| {
            own.iter().map(|s| s.len() as u64).sum::<u64>()
                + code.iter().sum::<u64>()
                + marks.values().sum::<u64>()
        };
        let before = sum(&own, &code, &marks);
        let overs = over(w);
        match random.below(8) {
            0..=2 => {
                let more = range.clone().filter(|p| !own[n].contains(p)).count() as u64;
                let fits = before + more <= LIMIT;
                let did = gates[n].map(lo * PAGE, pages * PAGE);
                assert_eq!(did, fits && !says_no, "step {step}");
                if !fits {
                    assert_eq!(over(w), overs + 1, "step {step}");
                    over_limit += 1;
                } else if says_no {
                    range.for_each(|p| {
                        own[n].remove(&p);
                    });
                } else {
                    own[n].extend(range);
                }
            }
            3 | 4 => {
                assert_eq!(gates[n].unmap(lo * PAGE, pages * PAGE), !says_no);
                range.for_each(|p| {
                    own[n].remove(&p);
                });
            }
            5 | 6 => {
                let object = random.below(4);
                let offset = random.below(64);
                let mark = marks.get(&object).copied().unwrap_or(0);
                let more = (offset + pages).saturating_sub(mark);
                let fits = before + more <= LIMIT;
                let did = gates[n].map_object(lo * PAGE, pages * PAGE, object, offset * PAGE, true);
                assert_eq!(did, fits && !says_no, "step {step}");
                if fits {
                    marks.insert(object, mark.max(offset + pages));
                    range.for_each(|p| {
                        own[n].remove(&p);
                    });
                } else {
                    assert_eq!(over(w), overs + 1, "step {step}");
                    over_limit += 1;
                }
            }
            _ => {
                let page = random.below(12);
                let more = (page + 2).saturating_sub(code[n]);
                let fits = before + more <= LIMIT;
                let at = gates[n].layout().code_base + page * PAGE + 4 * (1 + random.below(64));
                assert_eq!(gates[n].install(at, WORD), fits, "step {step}");
                if fits {
                    code[n] = code[n].max(page + 2);
                } else {
                    assert_eq!(over(w), overs + 1, "step {step}");
                    over_limit += 1;
                }
            }
        }
        if says_no {
            refused += 1;
        }
        assert_eq!(used(w), sum(&own, &code, &marks), "step {step}");
        assert!(used(w) <= LIMIT, "step {step}");
    }
    // The run came to the limit, and the host said no, often enough to
    // mean something.
    assert!(over_limit > 1000, "{over_limit}");
    assert!(refused > 1000, "{refused}");
}
