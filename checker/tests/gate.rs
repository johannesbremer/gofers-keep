//! The gate, over a host layer that does nothing. Each test is about one
//! way untrusted code could try to get past the gate.

use checker::account::Account;
use checker::gate::{GUARD, Gate, Host, PAGE, PAGE_SIZE, SLOT, apart};
use checker::{ADDR_LIMIT, CODE_SIZE, DATA_SIZE, Layout, layout};
use std::cell::RefCell;
use std::rc::Rc;

const BASE: u64 = 1 << 36;
const CODE: u64 = 1 << 40;

/// A host layer that says yes to everything, so that the gate's own
/// checks are what is tested. `read` gives back the host address it was
/// asked for, `output` the length.
struct Yes(Account);

/// An account without a limit: these tests are not about the count of
/// memory (`tests/account.rs` is).
fn free() -> Account {
    Account::new(u64::MAX)
}

impl Host for Yes {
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
        Some(addr)
    }
    fn write(&mut self, _addr: u64, _value: u64) -> bool {
        true
    }
    fn output(&mut self, _fd: u32, _addr: u64, len: u64) -> u64 {
        len
    }
    fn map(&mut self, _addr: u64, _len: u64) -> bool {
        true
    }
    fn unmap(&mut self, _addr: u64, _len: u64) -> bool {
        true
    }
    fn new_object(&mut self) -> Option<u64> {
        Some(7)
    }
    fn map_object(&mut self, _addr: u64, _len: u64, _o: u64, _off: u64, _w: bool) -> bool {
        true
    }
    fn image_size(&self) -> u64 {
        1000
    }
    fn read_image(&mut self, _addr: u64, len: u64, _offset: u64) -> u64 {
        len
    }
    fn clock(&self, which: u32) -> u64 {
        1000 + which as u64
    }
    fn input(&mut self, _addr: u64, len: u64) -> u64 {
        len
    }
    fn wait(&mut self, _ns: u64, _what: u32) {}
    fn terminal(&self) -> u64 {
        24 << 16 | 80
    }
    fn signals(&mut self) -> u64 {
        1 << 1
    }
    fn random(&mut self, _addr: u64, _len: u64) -> bool {
        true
    }
    fn file(&mut self, op: u32, handle: u64, _addr: u64, len: u64, arg: u64) -> u64 {
        op as u64 + handle + len + arg
    }
    fn net(&mut self, op: u32, handle: u64, _addr: u64, len: u64, arg: u64) -> u64 {
        op as u64 + handle + len + arg + 1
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
        &mut self.0
    }
    fn over(&mut self) {}
}

/// A host layer that says yes to one range of memory only: `0x4000` bytes
/// at guest address `0x8000`, as a host address.
struct Only(Account);

impl Host for Only {
    fn reserve_region(&mut self, _len: u64) -> Option<u64> {
        Some(BASE)
    }
    fn reserve_code(&mut self, _len: u64) -> Option<u64> {
        Some(CODE - PAGE_SIZE)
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
    fn map(&mut self, addr: u64, len: u64) -> bool {
        addr == BASE + 0x8000 && len == 0x4000
    }
    fn unmap(&mut self, addr: u64, len: u64) -> bool {
        addr == BASE + 0x8000 && len == 0x4000
    }
    fn new_object(&mut self) -> Option<u64> {
        None
    }
    fn map_object(
        &mut self,
        addr: u64,
        len: u64,
        object: u64,
        offset: u64,
        writable: bool,
    ) -> bool {
        addr == BASE + 0x8000 && len == 0x4000 && object == 7 && offset == 0xC000 && !writable
    }
    fn image_size(&self) -> u64 {
        0
    }
    fn read_image(&mut self, addr: u64, len: u64, offset: u64) -> u64 {
        (addr == BASE + 0x8000 && len == 0x4000 && offset == 77) as u64
    }
    fn clock(&self, _which: u32) -> u64 {
        0
    }
    fn input(&mut self, addr: u64, len: u64) -> u64 {
        (addr == BASE + 0x8000 && len == 0x4000) as u64
    }
    fn wait(&mut self, _ns: u64, _what: u32) {}
    fn terminal(&self) -> u64 {
        0
    }
    fn signals(&mut self) -> u64 {
        0
    }
    fn random(&mut self, addr: u64, len: u64) -> bool {
        addr == BASE + 0x8000 && len == 0x4000
    }
    fn file(&mut self, op: u32, handle: u64, addr: u64, len: u64, arg: u64) -> u64 {
        (op == 3 && handle == 5 && addr == BASE + 0x8000 && len == 0x4000 && arg == 77) as u64
    }
    fn net(&mut self, op: u32, handle: u64, addr: u64, len: u64, arg: u64) -> u64 {
        (op == 2 && handle == 9 && addr == BASE + 0xC000 && len == 0x8000 && arg == 55) as u64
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
        &mut self.0
    }
    fn over(&mut self) {}
}

fn gate() -> Gate<Yes> {
    Gate::setup(Yes(free()), 0).unwrap()
}

/// What `setup` asked of the host.
#[derive(Default)]
struct Asked {
    region: Vec<u64>,
    code: Vec<u64>,
    page: Vec<(u64, Vec<u32>)>,
    addr: Vec<(u64, u64)>,
    words: Vec<(u64, u32)>,
}

/// A host layer that hands out the addresses it is given and notes what
/// it is asked.
struct Places {
    region: Option<u64>,
    code: Option<u64>,
    asked: Rc<RefCell<Asked>>,
    account: Account,
}

impl Host for Places {
    fn reserve_region(&mut self, len: u64) -> Option<u64> {
        self.asked.borrow_mut().region.push(len);
        self.region
    }
    fn reserve_code(&mut self, len: u64) -> Option<u64> {
        self.asked.borrow_mut().code.push(len);
        self.code
    }
    fn write_page(&mut self, addr: u64, words: &[u32; 45]) {
        self.asked.borrow_mut().page.push((addr, words.to_vec()));
    }
    fn write_addr(&mut self, addr: u64, value: u64) {
        self.asked.borrow_mut().addr.push((addr, value));
    }
    fn write_code(&mut self, addr: u64, word: u32) {
        self.asked.borrow_mut().words.push((addr, word));
    }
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
        false
    }
    fn unmap(&mut self, _addr: u64, _len: u64) -> bool {
        false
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
        &mut self.account
    }
    fn over(&mut self) {}
}

/// Set up with a region at `region` and the nucleus's page at `code`.
fn setup(region: Option<u64>, code: Option<u64>) -> (Option<Gate<Places>>, Rc<RefCell<Asked>>) {
    let asked = Rc::new(RefCell::new(Asked::default()));
    let host = Places {
        region,
        code,
        asked: asked.clone(),
        account: free(),
    };
    (Gate::setup(host, 0x1122_3344_5566_7788), asked)
}

#[test]
fn setup_reserves_checks_and_writes_the_nucleus_page() {
    let (g, asked) = setup(Some(BASE), Some(CODE - PAGE_SIZE));
    let l = g.unwrap().layout();
    assert_eq!((l.base, l.guard, l.code_base), (BASE, GUARD, CODE));
    let asked = asked.borrow();
    assert_eq!(asked.region, [DATA_SIZE + GUARD]);
    assert_eq!(asked.code, [PAGE_SIZE + CODE_SIZE]);
    // The page, the handler's address at byte 96 of it, and the entry slot.
    assert_eq!(asked.page, [(CODE - PAGE_SIZE, PAGE.to_vec())]);
    assert_eq!(asked.addr, [(CODE - PAGE_SIZE + 96, 0x1122_3344_5566_7788)]);
    assert_eq!(asked.words, [(CODE, SLOT)]);
}

#[test]
fn the_entry_slot_branches_one_page_back() {
    // `b` with a 26-bit offset in words: opcode 000101, then the offset.
    let words_back = -((PAGE_SIZE / 4) as i64);
    assert_eq!(SLOT, 0x1400_0000 | (words_back as u32 & 0x03FF_FFFF));
}

#[test]
fn setup_refuses_memory_in_the_wrong_place() {
    let refused = |region, code| {
        let (g, asked) = setup(region, code);
        // Nothing is written anywhere.
        let asked = asked.borrow();
        g.is_none() && asked.page.is_empty() && asked.addr.is_empty() && asked.words.is_empty()
    };
    // No memory.
    assert!(refused(None, Some(CODE - PAGE_SIZE)));
    assert!(refused(Some(BASE), None));
    // The code cache in the region, or reaching into it from below.
    assert!(refused(Some(BASE), Some(BASE + (1 << 20))));
    assert!(refused(Some(CODE), Some(CODE - PAGE_SIZE)));
    assert!(refused(
        Some(CODE + CODE_SIZE - 4096),
        Some(CODE - PAGE_SIZE)
    ));
    // The code cache right behind the guard zone: its page would lie in
    // the guard zone.
    assert!(refused(
        Some(BASE),
        Some(BASE + DATA_SIZE + GUARD - PAGE_SIZE)
    ));
    assert!(refused(Some(BASE), Some(BASE + DATA_SIZE + GUARD - 4)));
    // One page further it is fine, and so is a region right behind the
    // code cache.
    assert!(!refused(Some(BASE), Some(BASE + DATA_SIZE + GUARD)));
    assert!(!refused(Some(CODE + CODE_SIZE), Some(CODE - PAGE_SIZE)));
    // Not a multiple of 4, too high, around the end of the address space.
    assert!(refused(Some(BASE), Some(CODE - PAGE_SIZE + 2)));
    assert!(refused(Some(BASE), Some(1 << 47)));
    assert!(refused(Some(1 << 47), Some(CODE - PAGE_SIZE)));
    assert!(refused(Some(BASE), Some(u64::MAX - 4095)));
    assert!(refused(Some(u64::MAX - 4095), Some(CODE - PAGE_SIZE)));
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
    // The entry slot, and the nucleus's page.
    assert!(!g.install(CODE, 0xAA0103E0));
    assert!(g.install(CODE + 4, 0xAA0103E0));
    assert!(!g.install(CODE - PAGE_SIZE, 0xAA0103E0));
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
fn map_and_unmap_stay_in_the_region() {
    let mut g = gate();
    assert!(g.map(0, 0x4000));
    assert!(g.map(DATA_SIZE - 0x4000, 0x4000));
    assert!(g.map(0, DATA_SIZE));
    assert!(g.map(DATA_SIZE, 0));
    // Into the guard zone, past it, and around the end of the address space.
    assert!(!g.map(DATA_SIZE - 0x4000, 0x8000));
    assert!(!g.map(DATA_SIZE, 0x4000));
    assert!(!g.map(DATA_SIZE + 0x4000, 0));
    assert!(!g.map(0, DATA_SIZE + 1));
    assert!(!g.map(0x4000, u64::MAX));
    assert!(!g.map(u64::MAX, 0x4000));
    // To where the code cache lies, as a guest address.
    assert!(!g.map(CODE - BASE, 0x4000));

    assert!(g.unmap(0, 0x4000));
    assert!(g.unmap(DATA_SIZE - 0x4000, 0x4000));
    assert!(g.unmap(0, DATA_SIZE));
    assert!(!g.unmap(DATA_SIZE - 0x4000, 0x8000));
    assert!(!g.unmap(DATA_SIZE, 0x4000));
    assert!(!g.unmap(0, DATA_SIZE + 1));
    assert!(!g.unmap(0x4000, u64::MAX));
    assert!(!g.unmap(u64::MAX, 0x4000));
    assert!(!g.unmap(CODE - BASE, 0x4000));
}

#[test]
fn map_and_unmap_reach_the_host_at_the_region() {
    let mut g = Gate::setup(Only(free()), 0).unwrap();
    assert!(g.map(0x8000, 0x4000));
    assert!(!g.map(0xC000, 0x4000));
    assert!(g.unmap(0x8000, 0x4000));
    assert!(!g.unmap(0x8000, 0x8000));
}

#[test]
fn objects_are_mapped_in_the_region_only() {
    let mut g = gate();
    assert_eq!(g.new_object(), Some(7));
    assert!(g.map_object(0, 0x4000, 7, 0, true));
    assert!(g.map_object(DATA_SIZE - 0x4000, 0x4000, 7, 0x8000, false));
    assert!(g.map_object(0, DATA_SIZE, 7, 0, true));
    // Into the guard zone, past it, and around the end of the address space.
    assert!(!g.map_object(DATA_SIZE - 0x4000, 0x8000, 7, 0, true));
    assert!(!g.map_object(DATA_SIZE, 0x4000, 7, 0, true));
    assert!(!g.map_object(0, DATA_SIZE + 1, 7, 0, true));
    assert!(!g.map_object(0x4000, u64::MAX, 7, 0, true));
    assert!(!g.map_object(u64::MAX, 0x4000, 7, 0, true));
    // To where the code cache lies, as a guest address.
    assert!(!g.map_object(CODE - BASE, 0x4000, 7, 0, true));
}

#[test]
fn the_image_is_read_into_the_region_only() {
    let mut g = gate();
    assert_eq!(g.image_size(), 1000);
    assert_eq!(g.read_image(0, 0x4000, 0), Some(0x4000));
    assert_eq!(g.read_image(DATA_SIZE - 5, 5, 123), Some(5));
    assert_eq!(g.read_image(DATA_SIZE, 0, 0), Some(0));
    // Into the guard zone, past it, and around the end of the address space.
    assert_eq!(g.read_image(DATA_SIZE - 5, 6, 0), None);
    assert_eq!(g.read_image(DATA_SIZE + 1, 0, 0), None);
    assert_eq!(g.read_image(0, DATA_SIZE + 1, 0), None);
    assert_eq!(g.read_image(0x4000, u64::MAX, 0), None);
    assert_eq!(g.read_image(u64::MAX, 0x4000, 0), None);
    // To where the code cache lies, as a guest address.
    assert_eq!(g.read_image(CODE - BASE, 0x4000, 0), None);
}

#[test]
fn read_image_reaches_the_host_with_what_was_asked() {
    let mut g = Gate::setup(Only(free()), 0).unwrap();
    assert_eq!(g.image_size(), 0);
    assert_eq!(g.read_image(0x8000, 0x4000, 77), Some(1));
    // Another address, length or offset.
    assert_eq!(g.read_image(0xC000, 0x4000, 77), Some(0));
    assert_eq!(g.read_image(0x8000, 0x8000, 77), Some(0));
    assert_eq!(g.read_image(0x8000, 0x4000, 78), Some(0));
}

#[test]
fn input_goes_into_the_region_only() {
    let mut g = gate();
    assert_eq!((g.clock(0), g.clock(1)), (1000, 1001));
    g.wait(5, checker::gate::WAIT_INPUT | checker::gate::WAIT_NETWORK);
    assert_eq!((g.terminal(), g.signals()), (24 << 16 | 80, 1 << 1));
    assert_eq!(g.input(0, 0x4000), Some(0x4000));
    assert_eq!(g.input(DATA_SIZE - 5, 5), Some(5));
    assert_eq!(g.input(DATA_SIZE, 0), Some(0));
    // Into the guard zone, past it, and around the end of the address space.
    assert_eq!(g.input(DATA_SIZE - 5, 6), None);
    assert_eq!(g.input(DATA_SIZE + 1, 0), None);
    assert_eq!(g.input(0, DATA_SIZE + 1), None);
    assert_eq!(g.input(0x4000, u64::MAX), None);
    assert_eq!(g.input(u64::MAX, 0x4000), None);
    // To where the code cache lies, as a guest address.
    assert_eq!(g.input(CODE - BASE, 0x4000), None);
}

#[test]
fn random_bytes_go_into_the_region_only() {
    let mut g = gate();
    assert!(g.random(0, 0x4000));
    assert!(g.random(DATA_SIZE - 5, 5));
    assert!(g.random(DATA_SIZE, 0));
    // Into the guard zone, past it, and around the end of the address space.
    assert!(!g.random(DATA_SIZE - 5, 6));
    assert!(!g.random(DATA_SIZE + 1, 0));
    assert!(!g.random(0, DATA_SIZE + 1));
    assert!(!g.random(0x4000, u64::MAX));
    assert!(!g.random(u64::MAX, 0x4000));
    // To where the code cache lies, as a guest address.
    assert!(!g.random(CODE - BASE, 0x4000));

    let mut g = Gate::setup(Only(free()), 0).unwrap();
    assert!(g.random(0x8000, 0x4000));
    assert!(!g.random(0xC000, 0x4000));
    assert!(!g.random(0x8000, 0x8000));
}

#[test]
fn a_network_call_has_its_memory_in_the_region_only() {
    let mut g = gate();
    assert_eq!(g.net(1, 2, 0, 0x4000, 3), Some(1 + 2 + 0x4000 + 3 + 1));
    assert_eq!(g.net(1, 2, DATA_SIZE - 5, 5, 3), Some(12));
    assert_eq!(g.net(0, 0, DATA_SIZE, 0, 0), Some(1));
    // Into the guard zone, past it, and around the end of the address space.
    assert_eq!(g.net(1, 2, DATA_SIZE - 5, 6, 3), None);
    assert_eq!(g.net(1, 2, DATA_SIZE + 1, 0, 3), None);
    assert_eq!(g.net(1, 2, 0, DATA_SIZE + 1, 3), None);
    assert_eq!(g.net(1, 2, 0x4000, u64::MAX, 3), None);
    assert_eq!(g.net(1, 2, u64::MAX, 0x4000, 3), None);
    // To where the code cache lies, as a guest address.
    assert_eq!(g.net(1, 2, CODE - BASE, 0x4000, 3), None);

    // The host gets what was asked, with the address in the region.
    let mut g = Gate::setup(Only(free()), 0).unwrap();
    assert_eq!(g.net(2, 9, 0xC000, 0x8000, 55), Some(1));
    assert_eq!(g.net(3, 9, 0xC000, 0x8000, 55), Some(0));
    assert_eq!(g.net(2, 8, 0xC000, 0x8000, 55), Some(0));
    assert_eq!(g.net(2, 9, 0x8000, 0x8000, 55), Some(0));
    assert_eq!(g.net(2, 9, 0xC000, 0x4000, 55), Some(0));
    assert_eq!(g.net(2, 9, 0xC000, 0x8000, 56), Some(0));
}

#[test]
fn a_file_call_has_its_memory_in_the_region_only() {
    let mut g = gate();
    assert_eq!(g.file(1, 2, 0, 0x4000, 3), Some(1 + 2 + 0x4000 + 3));
    assert_eq!(g.file(1, 2, DATA_SIZE - 5, 5, 3), Some(11));
    assert_eq!(g.file(0, 0, DATA_SIZE, 0, 0), Some(0));
    // Into the guard zone, past it, and around the end of the address space.
    assert_eq!(g.file(1, 2, DATA_SIZE - 5, 6, 3), None);
    assert_eq!(g.file(1, 2, DATA_SIZE + 1, 0, 3), None);
    assert_eq!(g.file(1, 2, 0, DATA_SIZE + 1, 3), None);
    assert_eq!(g.file(1, 2, 0x4000, u64::MAX, 3), None);
    assert_eq!(g.file(1, 2, u64::MAX, 0x4000, 3), None);
    // To where the code cache lies, as a guest address.
    assert_eq!(g.file(1, 2, CODE - BASE, 0x4000, 3), None);

    // The host gets what was asked, with the address in the region.
    let mut g = Gate::setup(Only(free()), 0).unwrap();
    assert_eq!(g.file(3, 5, 0x8000, 0x4000, 77), Some(1));
    assert_eq!(g.file(4, 5, 0x8000, 0x4000, 77), Some(0));
    assert_eq!(g.file(3, 6, 0x8000, 0x4000, 77), Some(0));
    assert_eq!(g.file(3, 5, 0xC000, 0x4000, 77), Some(0));
    assert_eq!(g.file(3, 5, 0x8000, 0x8000, 77), Some(0));
    assert_eq!(g.file(3, 5, 0x8000, 0x4000, 78), Some(0));
}

/// What the gate asked of the host layer by name or by address.
#[derive(Default)]
struct Noted {
    named: Vec<(u32, u64, Vec<u8>, Vec<u8>, u64, u64, u64)>,
    connected: Vec<([u8; 4], u16, u64)>,
}

/// A host layer that notes the names and the addresses the gate gives
/// it, with a network or without.
struct Notes {
    account: Account,
    noted: Rc<RefCell<Noted>>,
    network: bool,
    loopback: bool,
}

impl Host for Notes {
    fn reserve_region(&mut self, _len: u64) -> Option<u64> {
        Some(BASE)
    }
    fn reserve_code(&mut self, _len: u64) -> Option<u64> {
        Some(CODE - PAGE_SIZE)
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
        false
    }
    fn unmap(&mut self, _addr: u64, _len: u64) -> bool {
        false
    }
    fn new_object(&mut self) -> Option<u64> {
        None
    }
    fn map_object(&mut self, _a: u64, _l: u64, _o: u64, _f: u64, _w: bool) -> bool {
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
        op: u32,
        handle: u64,
        name: &[u8],
        other: &[u8],
        addr: u64,
        len: u64,
        arg: u64,
    ) -> u64 {
        let mut noted = self.noted.borrow_mut();
        noted
            .named
            .push((op, handle, name.to_vec(), other.to_vec(), addr, len, arg));
        noted.named.len() as u64
    }
    fn network(&self) -> bool {
        self.network
    }
    fn loopback(&self) -> bool {
        self.loopback
    }
    fn connect(&mut self, address: [u8; 4], port: u16, kind: u64) -> u64 {
        let mut noted = self.noted.borrow_mut();
        noted.connected.push((address, port, kind));
        noted.connected.len() as u64
    }
    fn account(&mut self) -> &mut Account {
        &mut self.account
    }
    fn over(&mut self) {}
}

/// A gate over a host layer that notes names and addresses.
fn noting(network: bool, loopback: bool) -> (Gate<Notes>, Rc<RefCell<Noted>>) {
    let noted = Rc::new(RefCell::new(Noted::default()));
    let host = Notes {
        account: free(),
        noted: noted.clone(),
        network,
        loopback,
    };
    (Gate::setup(host, 0).unwrap(), noted)
}

/// The host layer gets a name only from `named`, and only one that is
/// one name: nothing that leads out of a directory.
#[test]
fn the_host_gets_no_name_that_is_not_one_name() {
    let (mut g, noted) = noting(false, false);
    let long = [b'a'; 256];
    let bad: [&[u8]; 12] = [
        b"",
        b".",
        b"..",
        b"a/b",
        b"/",
        b"/etc",
        b"../x",
        b"a\0b",
        b"..namedfork",
        b"..NamedFork",
        b"..NAMEDFORK",
        &long,
    ];
    for name in bad {
        // As the name, and as the second name.
        assert_eq!(g.named(1, 0, name, b"", 0, 0, 0), None, "{name:?}");
        if !name.is_empty() {
            assert_eq!(g.named(10, 0, b"fine", name, 0, 0, 0), None, "{name:?}");
        }
        assert_eq!(g.named(10, 0, name, b"fine", 0, 0, 0), None, "{name:?}");
    }
    // The host was asked nothing.
    assert!(noted.borrow().named.is_empty());

    // A name, and a name with a second one, reach the host as they are,
    // with the address in the region.
    assert_eq!(g.named(1, 3, b"file", b"", 0x8000, 0x4000, 7), Some(1));
    assert_eq!(g.named(10, 4, b"..a", b"...", 0, 0, 9), Some(2));
    assert_eq!(g.named(9, 0, &long[..255], b"", DATA_SIZE, 0, 0), Some(3));
    assert_eq!(
        noted.borrow().named,
        vec![
            (1, 3, b"file".to_vec(), vec![], BASE + 0x8000, 0x4000, 7),
            (10, 4, b"..a".to_vec(), b"...".to_vec(), BASE, 0, 9),
            (9, 0, long[..255].to_vec(), vec![], BASE + DATA_SIZE, 0, 0),
        ]
    );

    // The memory of such a call is in the region only.
    assert_eq!(g.named(1, 0, b"file", b"", DATA_SIZE - 5, 6, 0), None);
    assert_eq!(g.named(1, 0, b"file", b"", DATA_SIZE + 1, 0, 0), None);
    assert_eq!(g.named(1, 0, b"file", b"", 0x4000, u64::MAX, 0), None);
    assert_eq!(g.named(1, 0, b"file", b"", u64::MAX, 0x4000, 0), None);
    assert_eq!(g.named(1, 0, b"file", b"", CODE - BASE, 0x4000, 0), None);
    assert_eq!(noted.borrow().named.len(), 3);
}

/// The host layer is asked to connect only where the tenant may connect.
#[test]
fn the_host_connects_only_where_the_tenant_may() {
    // Without a network, nowhere.
    let (mut g, noted) = noting(false, true);
    for first in 0..=255 {
        assert_eq!(g.connect([first, 0, 0, 1], 80, 1), None, "{first}");
    }
    assert!(noted.borrow().connected.is_empty());

    // With one, to addresses for one machine that is not this one.
    let (mut g, noted) = noting(true, false);
    let mut asked = 0;
    for first in 0..=255 {
        let may = first != 0 && first != 127 && first < 224;
        let got = g.connect([first, 2, 3, 4], 443, 2);
        if may {
            asked += 1;
            assert_eq!(got, Some(asked), "{first}");
            assert_eq!(
                noted.borrow().connected.last(),
                Some(&([first, 2, 3, 4], 443, 2))
            );
        } else {
            assert_eq!(got, None, "{first}");
        }
    }
    assert_eq!(noted.borrow().connected.len(), 222);

    // To this machine's own loopback only if that was allowed too.
    let (mut g, noted) = noting(true, true);
    assert_eq!(g.connect([127, 0, 0, 1], 8080, 1), Some(1));
    assert_eq!(g.connect([0, 0, 0, 0], 8080, 1), None);
    assert_eq!(g.connect([224, 0, 0, 1], 8080, 1), None);
    assert_eq!(g.connect([255, 255, 255, 255], 8080, 1), None);
    assert_eq!(noted.borrow().connected, vec![([127, 0, 0, 1], 8080, 1)]);
}

#[test]
fn input_reaches_the_host_with_what_was_asked() {
    let mut g = Gate::setup(Only(free()), 0).unwrap();
    assert_eq!(g.input(0x8000, 0x4000), Some(1));
    // Another address or length.
    assert_eq!(g.input(0xC000, 0x4000), Some(0));
    assert_eq!(g.input(0x8000, 0x8000), Some(0));
}

#[test]
fn map_object_reaches_the_host_with_what_was_asked() {
    let mut g = Gate::setup(Only(free()), 0).unwrap();
    assert_eq!(g.new_object(), None);
    assert!(g.map_object(0x8000, 0x4000, 7, 0xC000, false));
    // Another address, length, object, offset, or writable.
    assert!(!g.map_object(0xC000, 0x4000, 7, 0xC000, false));
    assert!(!g.map_object(0x8000, 0x8000, 7, 0xC000, false));
    assert!(!g.map_object(0x8000, 0x4000, 8, 0xC000, false));
    assert!(!g.map_object(0x8000, 0x4000, 7, 0x8000, false));
    assert!(!g.map_object(0x8000, 0x4000, 7, 0xC000, true));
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

/// The layout of a sandbox with its region at `base` and its code cache at
/// `code`.
fn at(base: u64, code: u64) -> Layout {
    layout(base, GUARD, code).unwrap()
}

#[test]
fn sandboxes_lie_apart_only_if_they_share_no_byte() {
    let a = at(BASE, CODE);
    // What `a` takes: its region with the guard zone, and the nucleus's
    // page with the code cache.
    let (region_end, page) = (BASE + DATA_SIZE + GUARD, CODE - PAGE_SIZE);
    let code_end = CODE + CODE_SIZE;
    let both = |b: &Layout| (apart(&a, b), apart(b, &a));
    // Itself.
    assert_eq!(both(&a), (false, false));
    // Right behind it on both sides, and one step too near on either.
    let behind = at(region_end, code_end + PAGE_SIZE);
    assert_eq!(both(&behind), (true, true));
    assert_eq!(
        both(&at(region_end - 8, code_end + PAGE_SIZE)),
        (false, false)
    );
    assert_eq!(
        both(&at(region_end, code_end + PAGE_SIZE - 4)),
        (false, false)
    );
    // Right before it, and one step too near.
    let far = code_end + (1 << 36);
    assert_eq!(both(&at(BASE - DATA_SIZE - GUARD, far)), (true, true));
    assert_eq!(both(&at(BASE - DATA_SIZE - GUARD + 8, far)), (false, false));
    // The other's region up to the nucleus's page, and onto it.
    assert_eq!(both(&at(page - DATA_SIZE - GUARD, far)), (true, true));
    assert_eq!(both(&at(page - DATA_SIZE - GUARD + 8, far)), (false, false));
    // The other's region in the code cache, and right behind it.
    assert_eq!(both(&at(CODE + 4096, far)), (false, false));
    assert_eq!(both(&at(code_end, far)), (true, true));
    // The other's code cache over the region: its page reaches the first
    // byte, or its last word the guard zone.
    let far_region = far + CODE_SIZE + (1 << 36);
    assert_eq!(both(&at(far_region, region_end + PAGE_SIZE)), (true, true));
    assert_eq!(
        both(&at(far_region, region_end + PAGE_SIZE - 4)),
        (false, false)
    );
    assert_eq!(both(&at(far_region, BASE - CODE_SIZE)), (true, true));
    assert_eq!(both(&at(far_region, BASE - CODE_SIZE + 4)), (false, false));
}

#[test]
fn a_layout_that_no_gate_has_lies_apart_from_nothing() {
    let a = at(BASE, CODE);
    let far = Layout {
        base: 1 << 44,
        guard: GUARD,
        code_base: 1 << 45,
    };
    assert!(apart(&a, &far));
    // No room for the nucleus's page before the code cache.
    let b = Layout {
        code_base: PAGE_SIZE - 4,
        ..far
    };
    assert!(!apart(&a, &b) && !apart(&b, &a));
    // Past the addresses the proofs apply to.
    let b = Layout {
        base: ADDR_LIMIT - DATA_SIZE,
        ..far
    };
    assert!(!apart(&a, &b) && !apart(&b, &a));
    let b = Layout {
        guard: u64::MAX,
        ..far
    };
    assert!(!apart(&a, &b) && !apart(&b, &a));
    let b = Layout {
        code_base: ADDR_LIMIT - CODE_SIZE + 4,
        ..far
    };
    assert!(!apart(&a, &b) && !apart(&b, &a));
}
