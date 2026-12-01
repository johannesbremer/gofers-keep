//! The gate: everything the nucleus does for sandboxed code goes through
//! here.
//!
//! The parts of the nucleus that are complicated (translating code, finding
//! the block for a guest address, emulating system calls) are untrusted.
//! They hold a [`Gate`] and can act on the system only through its methods:
//!
//! * [`Gate::setup`] is the only way to make a gate. It reserves the
//!   tenant's region and the code cache, checks where the host put them,
//!   and writes the nucleus's own machine code onto the page before the
//!   code cache: the entry code, the way out, the prologue and the start
//!   code. The words are constants of this module, and the proofs are about
//!   these constants;
//! * [`Gate::install`] is the only way to write to the code cache after
//!   that. It asks the checker first, and it does not touch the entry slot;
//! * [`Gate::start`] gives the registers with which sandboxed code starts,
//!   and [`Gate::resume`] the address at which it goes on; nothing else
//!   reaches the registers the sandbox relies on;
//! * [`Gate::read`], [`Gate::write`] and [`Gate::output`] reach the
//!   tenant's region and nothing else;
//! * [`Gate::map`] and [`Gate::unmap`] give the tenant memory and take it
//!   away, in the tenant's region and nowhere else;
//! * [`Gate::new_object`] makes memory that has no address, and
//!   [`Gate::map_object`] gives it one, in the tenant's region and nowhere
//!   else. Memory that is mapped in two places is the same in both.
//!
//! * [`Gate::read_image`] copies bytes of the container's image, one file
//!   that the host opened to read, into the tenant's region and nowhere
//!   else. It is the only thing of the host's file system that a tenant
//!   gets.
//!
//! * [`Gate::input`] copies what there is to read on standard input into
//!   the tenant's region and nowhere else. [`Gate::clock`] says what time
//!   it is, and [`Gate::wait`] lets time pass. Neither of the two touches
//!   memory. [`Gate::random`] fills memory of the region with random
//!   bytes of the host.
//!
//! * [`Gate::file`] and [`Gate::named`] are every call on the files of
//!   the one directory of the host that a tenant may be given. What such
//!   a call reads or writes of memory is in the tenant's region and
//!   nowhere else. A call that goes by a name goes through `named`, which
//!   gives the host layer a name only if it is one name
//!   ([`crate::policy::one_name`]).
//!
//! * [`Gate::net`] and [`Gate::connect`] are every call on a tenant's
//!   sockets. `connect` asks the host layer to connect only to an address
//!   that a tenant may connect to ([`crate::policy::may_connect`]).
//!
//! A tenant can have several sandboxes, each with a gate of its own.
//! [`apart`] says whether two of them share no memory. [`Gate::setup`]
//! asks it for the new sandbox and every sandbox that the tenant's
//! account has noted, and gives no gate for a sandbox that shares a byte
//! with one of them.
//!
//! The gate counts the memory it gives, on the one [`Account`] of the
//! tenant that the host layer keeps: the pages that [`Gate::map`] makes
//! the tenant's own, the pages of memory objects that
//! [`Gate::map_object`] gives addresses, and the pages of code memory
//! that [`Gate::setup`] and [`Gate::install`] write. Which pages of a
//! region are the tenant's own, the gate notes for itself. Beyond the
//! account's limit it gives nothing.
//!
//! The fields of a `Gate` are private, and this crate and its users outside
//! the host layer have no `unsafe`, so Rust's rules keep untrusted code to
//! these methods. `refinement/CheckerProof/Gate.lean` proves that whatever
//! is called here, in any order and with any arguments, the invariant of
//! the sandbox proof holds afterwards.
//!
//! The host layer behind [`Host`] is trusted and assumed.

use crate::account::{Account, OBJECTS};
use crate::policy::{may_connect, one_name};
use crate::{ADDR_LIMIT, CODE_SIZE, DATA_SIZE, Layout, layout, may_install, valid_pc};
use alloc::vec;
use alloc::vec::Vec;

/// Size of the guard zone behind the tenant's region.
pub const GUARD: u64 = 65536;

/// From the nucleus's page to the code cache, in bytes. The entry slot
/// jumps this far back.
pub const PAGE_SIZE: u64 = 16384;

/// How many pages the tenant's region has.
pub const PAGES: usize = 262144;

/// The entry slot, the first word of the code cache: `b` to the start of
/// the nucleus's page, `PAGE_SIZE` bytes back.
pub const SLOT: u32 = 0x17FF_F000;

/// Where the way out starts on the nucleus's page, in bytes. A thread that
/// faulted in sandboxed code continues here.
pub const EXIT_OFFSET: u64 = 40;

/// Where the handler's address lies on the nucleus's page, in bytes.
pub const HANDLER_OFFSET: u64 = 96;

/// Where the prologue starts on the nucleus's page, in bytes. The host
/// calls it as a function of five arguments, the values of [`Start`].
pub const ENTER_OFFSET: u64 = 104;

/// The nucleus's page of machine code. `sfi-arm64/SfiArm64/EntryCode.lean`
/// has the same words, and `refinement/CheckerProof/Setup.lean` proves that
/// they are the same.
///
/// While sandboxed code runs, `sp` points at 16 bytes of the nucleus's
/// stack, with the host's registers saved in the 160 bytes above. Sandboxed
/// code cannot change `sp` and cannot address memory through it. `x18` is
/// never written here.
pub const PAGE: [u32; 45] = [
    // The entry code, at byte 0. Sandboxed code comes here through the
    // entry slot. It keeps the flags, calls the handler and, if the handler
    // returns an address, goes on there.
    0xD53B_4211, // mrs  x17, nzcv
    0xF900_03F1, // str  x17, [sp]
    0x5800_02D1, // ldr  x17, handler
    0xD63F_0220, // blr  x17
    0xF940_03F1, // ldr  x17, [sp]
    0xD51B_4211, // msr  nzcv, x17
    0xB400_0080, // cbz  x0, exit
    0xAA00_03F8, // mov  x24, x0
    0xAA00_03FE, // mov  x30, x0
    0xD61F_0300, // br   x24
    // The way out, at byte 40: load the host's registers and return to
    // the caller of the prologue.
    0x9100_43FF, // add  sp, sp, #16
    0xA940_53F3, // ldp  x19, x20, [sp]
    0xA941_5BF5, // ldp  x21, x22, [sp, #16]
    0xA942_63F7, // ldp  x23, x24, [sp, #32]
    0xA943_6BF9, // ldp  x25, x26, [sp, #48]
    0xA944_73FB, // ldp  x27, x28, [sp, #64]
    0xA945_7BFD, // ldp  x29, x30, [sp, #80]
    0x6D46_27E8, // ldp  d8, d9, [sp, #96]
    0x6D47_2FEA, // ldp  d10, d11, [sp, #112]
    0x6D48_37EC, // ldp  d12, d13, [sp, #128]
    0x6D49_3FEE, // ldp  d14, d15, [sp, #144]
    0x9102_83FF, // add  sp, sp, #160
    0xD65F_03C0, // ret
    // Padding, and at byte 96 the eight bytes for the address of the
    // handler, which `setup` writes.
    0,
    0,
    0,
    // The prologue, at byte 104: save the host's registers.
    0xD102_83FF, // sub  sp, sp, #160
    0xA900_53F3, // stp  x19, x20, [sp]
    0xA901_5BF5, // stp  x21, x22, [sp, #16]
    0xA902_63F7, // stp  x23, x24, [sp, #32]
    0xA903_6BF9, // stp  x25, x26, [sp, #48]
    0xA904_73FB, // stp  x27, x28, [sp, #64]
    0xA905_7BFD, // stp  x29, x30, [sp, #80]
    0x6D06_27E8, // stp  d8, d9, [sp, #96]
    0x6D07_2FEA, // stp  d10, d11, [sp, #112]
    0x6D08_37EC, // stp  d12, d13, [sp, #128]
    0x6D09_3FEE, // stp  d14, d15, [sp, #144]
    // The start code, at byte 148: the five arguments go into the
    // registers the sandbox relies on, and execution to the first.
    0xD100_43FF, // sub  sp, sp, #16
    0xAA00_03F8, // mov  x24, x0
    0xAA01_03F9, // mov  x25, x1
    0xAA02_03FA, // mov  x26, x2
    0xAA03_03FB, // mov  x27, x3
    0xAA04_03FC, // mov  x28, x4
    0xAA00_03FE, // mov  x30, x0
    0xD61F_0300, // br   x24
];

/// The host layer, as far as the gate uses it. What its methods do is an
/// assumption of the proofs.
pub trait Host {
    /// Reserve `len` bytes of address space that nothing can read, write
    /// or execute. Returns the address, or `None` if there is none.
    fn reserve_region(&mut self, len: u64) -> Option<u64>;
    /// Reserve `len` bytes of memory for code: filled with zeros,
    /// executable, and written only by `write_page` and `write_code`.
    /// Returns the address, or `None` if there is none.
    fn reserve_code(&mut self, len: u64) -> Option<u64>;
    /// Write `words` at host address `addr` and make the CPU see them. The
    /// gate calls this once, for the nucleus's page.
    fn write_page(&mut self, addr: u64, words: &[u32; 45]);
    /// Write the eight bytes of `value` at host address `addr` of the code
    /// memory. The gate calls this once, for the handler's address on the
    /// nucleus's page.
    fn write_addr(&mut self, addr: u64, value: u64);
    /// Write the instruction word `word` at host address `addr` and make
    /// the CPU see it. The gate calls this only for addresses of the code
    /// cache.
    fn write_code(&mut self, addr: u64, word: u32);
    /// The eight bytes at host address `addr`, or `None` if they are not
    /// all mapped. The gate calls this only for addresses of the region.
    fn read(&self, addr: u64) -> Option<u64>;
    /// Write eight bytes at host address `addr`, if they are all mapped.
    /// Returns whether it did. The gate calls this only for addresses of
    /// the region.
    fn write(&mut self, addr: u64, value: u64) -> bool;
    /// Write the `len` bytes at host address `addr` to the output stream
    /// `fd` (1 or 2). The result is what Linux's `write` would return. The
    /// gate calls this only for ranges of the region.
    fn output(&mut self, fd: u32, addr: u64, len: u64) -> u64;
    /// Put fresh memory at the `len` bytes at host address `addr`:
    /// readable, writable, not executable, filled with zeros. What was
    /// there before is gone. Returns whether it did. If it did not, there
    /// is no memory at the range any more: every access there faults. The
    /// gate calls this only for ranges of the region that are whole pages.
    fn map(&mut self, addr: u64, len: u64) -> bool;
    /// Take away the memory at the `len` bytes at host address `addr`, so
    /// that every access there faults. Returns whether it did. Whatever it
    /// returns, there is no memory at the range afterwards. The gate calls
    /// this only for ranges of the region that are whole pages.
    fn unmap(&mut self, addr: u64, len: u64) -> bool;
    /// Make a memory object: memory without an address, filled with zeros.
    /// It gets addresses through `map_object`, and nothing else reaches
    /// it. Returns its number, or `None` if there is none to be had.
    fn new_object(&mut self) -> Option<u64>;
    /// Put the `len` bytes at `offset` of the memory object `object` at
    /// host address `addr`: readable, writable if `writable` says so, not
    /// executable. What was there before is gone. The same bytes of the
    /// object can be at other addresses too; a store through one of them
    /// shows at all. Returns whether it did: not if there is no such
    /// object or it is too small. If it did not, there is no memory at the
    /// range any more. The gate calls this only for ranges of the region
    /// that are whole pages, and offsets that are.
    fn map_object(&mut self, addr: u64, len: u64, object: u64, offset: u64, writable: bool)
    -> bool;
    /// The size of the container's image in bytes: one file that the host
    /// opened to read before the tenant started. 0 if there is none.
    fn image_size(&self) -> u64;
    /// Copy up to `len` bytes of the image, from its byte `offset` on, to
    /// host address `addr`. The result is what Linux's `pread` would
    /// return: how many bytes were copied, which is fewer than asked for at
    /// the end of the image, or an error if the memory is not all mapped
    /// and writable. Nothing but the `len` bytes at `addr` is written. The
    /// gate calls this only for ranges of the region.
    fn read_image(&mut self, addr: u64, len: u64, offset: u64) -> u64;
    /// The time in nanoseconds. For `which` 0 it is counted from some
    /// moment that stays the same and never goes back; for anything else
    /// it is the time of day, counted from the start of 1970.
    fn clock(&self, which: u32) -> u64;
    /// Copy up to `len` bytes that are there to be read on standard input
    /// to host address `addr`, without waiting. The result is what Linux's
    /// `read` would return for a descriptor that does not wait: how many
    /// bytes were copied, 0 at the end of the input, or an error, which is
    /// `EAGAIN` if there is nothing to read now. Nothing but the `len`
    /// bytes at `addr` is written. The gate calls this only for ranges of
    /// the region.
    fn input(&mut self, addr: u64, len: u64) -> u64;
    /// Let up to `ns` nanoseconds pass. Come back earlier for what `what`
    /// names: with `WAIT_INPUT`, when standard input has something to read
    /// or is at its end; with `WAIT_NETWORK`, when one of the tenant's
    /// sockets is as the tenant last asked to wait for. Changes no memory.
    fn wait(&mut self, ns: u64, what: u32);
    /// The size of the terminal that the tenant's standard streams are:
    /// its rows times 65536 plus its columns. 0 if they are no terminal
    /// for the tenant.
    fn terminal(&self) -> u64;
    /// The signals that came for the tenant from outside since this was
    /// last asked, as a set: bit `n - 1` for Linux's signal `n`. Each is
    /// told once. Changes no memory.
    fn signals(&mut self) -> u64;
    /// Fill the `len` bytes at host address `addr` with random bytes of
    /// the host. Returns whether it did: not if the memory is not all
    /// mapped and writable. Nothing but those bytes is written. The gate
    /// calls this only for ranges of the region.
    fn random(&mut self, addr: u64, len: u64) -> bool;
    /// A call on a file or directory of the tenant's directory, which the
    /// host opened before the tenant started. `handle` names a file or
    /// directory that an earlier call opened, 0 the directory itself. The
    /// call is on what `handle` names and on nothing else: it takes no
    /// name. What `op` and `arg` mean is the host layer's to say. The
    /// memory the call reads or writes is the `len` bytes at host address
    /// `addr`: the bytes of a file, or what is said of one. The result is
    /// what Linux would return: a number that is not negative, or an
    /// error. Nothing but those bytes is written. The gate calls this only
    /// for ranges of the region.
    fn file(&mut self, op: u32, handle: u64, addr: u64, len: u64, arg: u64) -> u64;
    /// A call on what has the name `name` in the directory `handle` of
    /// the tenant's directory. `other` is a second name, for a call that
    /// takes two, or empty. These are the only names of files that the
    /// host layer gets, and it looks for each in one directory that an
    /// earlier call opened. The gate calls this only with a `name` that
    /// is one name, and an `other` that is one name or empty
    /// ([`crate::policy::one_name`]). The rest is as for `file`.
    #[allow(clippy::too_many_arguments)]
    fn named(
        &mut self,
        op: u32,
        handle: u64,
        name: &[u8],
        other: &[u8],
        addr: u64,
        len: u64,
        arg: u64,
    ) -> u64;
    /// A call on a socket of the tenant: a connection to another machine,
    /// or a port of the host that the tenant was given before it started.
    /// `handle` names a socket that an earlier call made. The call
    /// connects to nothing: that is `connect`. What `op` and `arg` mean
    /// is the host layer's to say. The memory the call reads or writes is
    /// the `len` bytes at host address `addr`: bytes that are sent or
    /// received. The result is what Linux would return: a number that is
    /// not negative, or an error. Nothing but those bytes is written. The
    /// gate calls this only for ranges of the region.
    fn net(&mut self, op: u32, handle: u64, addr: u64, len: u64, arg: u64) -> u64;
    /// Whether the tenant has a network, as whoever started it said.
    fn network(&self) -> bool;
    /// Whether the tenant may connect to this machine's own loopback, as
    /// whoever started it said.
    fn loopback(&self) -> bool;
    /// Connect to the port `port` at the address `address` of the
    /// Internet protocol, version 4, and to nothing else. What `kind`
    /// means is the host layer's to say. The result is what Linux would
    /// return: the handle of the new socket, or an error. Changes no
    /// memory. The gate calls this only for an address that a tenant may
    /// connect to ([`crate::policy::may_connect`]), with what `network`
    /// and `loopback` say.
    fn connect(&mut self, address: [u8; 4], port: u16, kind: u64) -> u64;
    /// The tenant's account of memory: one for all sandboxes of the
    /// tenant, and the same one at every call. The host layer keeps it,
    /// and changes nothing in it but what it holds for the tenant itself
    /// ([`Account::set_rest`]). Changes no memory.
    fn account(&mut self) -> &mut Account;
    /// The gate did not give memory that was asked for, because the
    /// tenant would have more than it may. The host layer may end the
    /// tenant here. Changes no memory.
    fn over(&mut self);
}

/// `wait`: come back when standard input has something to read.
pub const WAIT_INPUT: u32 = 1;
/// `wait`: come back when a socket is as the tenant asked to wait for.
pub const WAIT_NETWORK: u32 = 2;

/// The layout and the host layer, behind the gate's methods, and what the
/// gate has counted of this sandbox.
pub struct Gate<H: Host> {
    layout: Layout,
    host: H,
    /// Which pages of the region are memory of the tenant's own: a byte
    /// for each page, 1 if it is and 0 if not. A page of a memory object
    /// is not: the account counts it with its object.
    own: Vec<u8>,
    /// How many pages of code memory are counted: the nucleus's page, and
    /// the pages of the code cache up to the last that was written.
    code: u64,
}

/// Is `x` whole pages of the host?
fn whole(x: u64) -> bool {
    x % PAGE_SIZE == 0
}

/// How many of the pages `i..to` of a region are the tenant's own.
fn held(own: &Vec<u8>, mut i: usize, to: usize) -> u64 {
    let mut n = 0;
    while i < to {
        if own[i] != 0 {
            n += 1;
        }
        i += 1;
    }
    n
}

/// Note of the pages `i..to` of a region that they are the tenant's own
/// (`is` 1), or are not (`is` 0).
fn note(own: &mut Vec<u8>, mut i: usize, to: usize, is: u8) {
    while i < to {
        own[i] = is;
        i += 1;
    }
}

/// The registers the sandbox relies on, for its first entry.
#[derive(Clone, Copy)]
pub struct Start {
    /// `x24` and `x30`: where sandboxed code starts.
    pub rt: u64,
    /// `x25`: the guest's stack pointer, as a host address.
    pub rs: u64,
    /// `x26`: an address in the region.
    pub ra: u64,
    /// `x27`: the base of the code cache.
    pub rc: u64,
    /// `x28`: the base of the region.
    pub rb: u64,
}

/// The layout for a region at `base` and the nucleus's page at `page`,
/// with the code cache right behind the page. `None` if the host put them
/// where no layout is possible.
fn placed(base: u64, page: u64) -> Option<Layout> {
    if page > u64::MAX - PAGE_SIZE {
        return None;
    }
    let code_base = page + PAGE_SIZE;
    let Some(l) = layout(base, GUARD, code_base) else {
        return None;
    };
    // `layout` has checked that the code cache lies apart from the region
    // and its guard zone. The nucleus's page has to as well.
    if base + DATA_SIZE + GUARD > page && code_base + CODE_SIZE > base {
        None
    } else {
        Some(l)
    }
}

/// Does the sandbox with the layout `l` lie where the proofs apply, with
/// room for the nucleus's page before its code cache? The layout of every
/// gate does: `setup` has checked it.
fn bounded(l: &Layout) -> bool {
    l.guard <= ADDR_LIMIT - DATA_SIZE
        && l.base <= ADDR_LIMIT - DATA_SIZE - l.guard
        && l.code_base >= PAGE_SIZE
        && l.code_base <= ADDR_LIMIT - CODE_SIZE
}

/// Do the `n` bytes at `x` and the `m` bytes at `y` share no byte? For
/// stretches that end below [`ADDR_LIMIT`].
fn disjoint(x: u64, n: u64, y: u64, m: u64) -> bool {
    x + n <= y || y + m <= x
}

/// Do the sandboxes with the layouts `a` and `b` lie apart? A sandbox
/// takes two stretches of memory: its region with the guard zone behind
/// it, and the nucleus's page with the code cache behind it. No byte of
/// the one sandbox may be a byte of the other.
pub fn apart(a: &Layout, b: &Layout) -> bool {
    if !bounded(a) || !bounded(b) {
        return false;
    }
    let an = DATA_SIZE + a.guard;
    let bn = DATA_SIZE + b.guard;
    let ac = a.code_base - PAGE_SIZE;
    let bc = b.code_base - PAGE_SIZE;
    let cn = PAGE_SIZE + CODE_SIZE;
    disjoint(a.base, an, b.base, bn)
        && disjoint(a.base, an, bc, cn)
        && disjoint(ac, cn, b.base, bn)
        && disjoint(ac, cn, bc, cn)
}

impl<H: Host> Gate<H> {
    /// Set up the memory of a sandbox and give the gate to it: the
    /// tenant's region with its guard zone, and the code cache with the
    /// nucleus's page before it and the entry slot at its start. `handler`
    /// is the address of the function the entry code calls. `None` if the
    /// host has no memory, or put it where no layout is possible, or where
    /// it shares a byte with another sandbox of the tenant.
    pub fn setup(mut host: H, handler: u64) -> Option<Gate<H>> {
        let Some(base) = host.reserve_region(DATA_SIZE + GUARD) else {
            return None;
        };
        let Some(page) = host.reserve_code(PAGE_SIZE + CODE_SIZE) else {
            return None;
        };
        let Some(l) = placed(base, page) else {
            return None;
        };
        // The nucleus's page and the first page of the code cache are
        // written now: memory the tenant has.
        if !host.account().take(2) {
            host.over();
            return None;
        }
        // Only a sandbox that lies apart from every other one of the
        // tenant: the account notes where they lie, and notes this one
        // if it is given.
        if !host.account().place(&l) {
            host.account().give(2);
            return None;
        }
        host.write_page(page, &PAGE);
        host.write_addr(page + HANDLER_OFFSET, handler);
        host.write_code(l.code_base, SLOT);
        Some(Gate {
            layout: l,
            host,
            own: vec![0; PAGES],
            code: 2,
        })
    }

    /// Where the region and the code cache lie.
    pub fn layout(&self) -> Layout {
        self.layout
    }

    /// Write the instruction word `word` at address `addr` of the code
    /// cache, if the checker accepts it there. Returns whether it did. The
    /// entry slot, the first word of the code cache, is not to be written.
    /// A page of the code cache that is written for the first time is
    /// more memory for the tenant, and so is every page before it: if the
    /// tenant may not have that much, nothing is written.
    pub fn install(&mut self, addr: u64, word: u32) -> bool {
        if addr != self.layout.code_base && may_install(&self.layout, addr, word) {
            // How many pages of code memory there are up to this word's:
            // the nucleus's page, and those of the code cache.
            let pages = (addr - self.layout.code_base) / PAGE_SIZE + 2;
            if pages > self.code {
                if !self.host.account().take(pages - self.code) {
                    self.host.over();
                    return false;
                }
                self.code = pages;
            }
            self.host.write_code(addr, word);
            true
        } else {
            false
        }
    }

    /// The eight bytes at guest address `g`, if the tenant has them.
    pub fn read(&self, g: u64) -> Option<u64> {
        if g <= DATA_SIZE - 8 {
            self.host.read(self.layout.base + g)
        } else {
            None
        }
    }

    /// Write eight bytes at guest address `g`, if the tenant has them.
    /// Returns whether it did.
    pub fn write(&mut self, g: u64, value: u64) -> bool {
        if g <= DATA_SIZE - 8 {
            self.host.write(self.layout.base + g, value)
        } else {
            false
        }
    }

    /// Write the `len` bytes at guest address `g` to standard output
    /// (`fd` 1) or standard error (`fd` 2). `None` if the stream or the
    /// range is not the tenant's to use.
    pub fn output(&mut self, fd: u32, g: u64, len: u64) -> Option<u64> {
        if (fd == 1 || fd == 2) && g <= DATA_SIZE && len <= DATA_SIZE - g {
            Some(self.host.output(fd, self.layout.base + g, len))
        } else {
            None
        }
    }

    /// Give the tenant fresh memory at guest addresses `g..g + len`:
    /// readable, writable, filled with zeros. What was there before is
    /// gone. Returns whether it did: not if the range is not the tenant's,
    /// or not whole pages of the host, or the tenant would have more
    /// memory than it may. The pages of the range that were not the
    /// tenant's own before are taken from its account.
    pub fn map(&mut self, g: u64, len: u64) -> bool {
        if g <= DATA_SIZE && len <= DATA_SIZE - g && whole(g) && whole(len) {
            let lo = (g / PAGE_SIZE) as usize;
            let hi = ((g + len) / PAGE_SIZE) as usize;
            if hi > self.own.len() {
                return false;
            }
            let pages = len / PAGE_SIZE;
            let had = held(&self.own, lo, hi);
            if !self.host.account().take(pages - had) {
                self.host.over();
                return false;
            }
            if self.host.map(self.layout.base + g, len) {
                note(&mut self.own, lo, hi, 1);
                true
            } else {
                // There is no memory at the range now.
                self.host.account().give(pages);
                note(&mut self.own, lo, hi, 0);
                false
            }
        } else {
            false
        }
    }

    /// Take the memory at guest addresses `g..g + len` away from the
    /// tenant. Returns whether it did: not if the range is not the
    /// tenant's, or not whole pages of the host. The pages of the range
    /// that were the tenant's own are given back to its account.
    pub fn unmap(&mut self, g: u64, len: u64) -> bool {
        if g <= DATA_SIZE && len <= DATA_SIZE - g && whole(g) && whole(len) {
            let lo = (g / PAGE_SIZE) as usize;
            let hi = ((g + len) / PAGE_SIZE) as usize;
            if hi > self.own.len() {
                return false;
            }
            let had = held(&self.own, lo, hi);
            let did = self.host.unmap(self.layout.base + g, len);
            // Whatever the host says, there is no memory there now.
            self.host.account().give(had);
            note(&mut self.own, lo, hi, 0);
            did
        } else {
            false
        }
    }

    /// Make a memory object: memory without an address, to be given
    /// addresses with `map_object`. Returns its number.
    pub fn new_object(&mut self) -> Option<u64> {
        self.host.new_object()
    }

    /// Put the `len` bytes at `offset` of the memory object `object` at
    /// guest addresses `g..g + len`, readable, and writable if `writable`
    /// says so. What was there before is gone. Returns whether it did: not
    /// if the range is not the tenant's, the range or the offset is not
    /// whole pages of the host, the object's number is not one the account
    /// counts, the tenant would have more memory than it may, or the host
    /// refused. The object is counted up to the last page that is asked
    /// for here, and the pages of the range that were the tenant's own
    /// are given back to its account.
    pub fn map_object(
        &mut self,
        g: u64,
        len: u64,
        object: u64,
        offset: u64,
        writable: bool,
    ) -> bool {
        if g <= DATA_SIZE
            && len <= DATA_SIZE - g
            && whole(g)
            && whole(len)
            && whole(offset)
            && object < OBJECTS
            && len <= u64::MAX - offset
        {
            let lo = (g / PAGE_SIZE) as usize;
            let hi = ((g + len) / PAGE_SIZE) as usize;
            if hi > self.own.len() {
                return false;
            }
            if !self
                .host
                .account()
                .reach(object, (offset + len) / PAGE_SIZE)
            {
                self.host.over();
                return false;
            }
            let had = held(&self.own, lo, hi);
            let did = self
                .host
                .map_object(self.layout.base + g, len, object, offset, writable);
            // Mapped or not, what was the tenant's own there is gone.
            self.host.account().give(had);
            note(&mut self.own, lo, hi, 0);
            did
        } else {
            false
        }
    }

    /// The size of the container's image in bytes, or 0 if there is none.
    pub fn image_size(&self) -> u64 {
        self.host.image_size()
    }

    /// Copy up to `len` bytes of the container's image, from its byte
    /// `offset` on, to guest address `g`. The result is what Linux's
    /// `pread` would return. `None` if the range is not the tenant's.
    pub fn read_image(&mut self, g: u64, len: u64, offset: u64) -> Option<u64> {
        if g <= DATA_SIZE && len <= DATA_SIZE - g {
            Some(self.host.read_image(self.layout.base + g, len, offset))
        } else {
            None
        }
    }

    /// The host's time in nanoseconds: since a fixed moment for `which` 0,
    /// since the start of 1970 otherwise.
    pub fn clock(&self, which: u32) -> u64 {
        self.host.clock(which)
    }

    /// Copy up to `len` bytes that are there to be read on standard input
    /// to guest address `g`, without waiting. The result is what Linux's
    /// `read` would return. `None` if the range is not the tenant's.
    pub fn input(&mut self, g: u64, len: u64) -> Option<u64> {
        if g <= DATA_SIZE && len <= DATA_SIZE - g {
            Some(self.host.input(self.layout.base + g, len))
        } else {
            None
        }
    }

    /// Fill the `len` bytes at guest address `g` with random bytes of the
    /// host. Returns whether it did: not if the range is not the tenant's,
    /// or not memory it can write.
    pub fn random(&mut self, g: u64, len: u64) -> bool {
        if g <= DATA_SIZE && len <= DATA_SIZE - g {
            self.host.random(self.layout.base + g, len)
        } else {
            false
        }
    }

    /// A call on a file or directory of the tenant's directory of the
    /// host that takes no name, with the `len` bytes at guest address `g`
    /// as its memory. The result is what Linux would return. `None` if
    /// the range is not the tenant's.
    pub fn file(&mut self, op: u32, handle: u64, g: u64, len: u64, arg: u64) -> Option<u64> {
        if g <= DATA_SIZE && len <= DATA_SIZE - g {
            Some(self.host.file(op, handle, self.layout.base + g, len, arg))
        } else {
            None
        }
    }

    /// A call on what has the name `name` in a directory of the tenant's
    /// directory of the host, with `other` as a second name if the call
    /// takes two, and the `len` bytes at guest address `g` as its memory.
    /// The result is what Linux would return. `None` if `name` is not one
    /// name, `other` is neither empty nor one name, or the range is not
    /// the tenant's: the host layer is not asked then.
    #[allow(clippy::too_many_arguments)]
    pub fn named(
        &mut self,
        op: u32,
        handle: u64,
        name: &[u8],
        other: &[u8],
        g: u64,
        len: u64,
        arg: u64,
    ) -> Option<u64> {
        if g <= DATA_SIZE
            && len <= DATA_SIZE - g
            && one_name(name)
            && (other.len() == 0 || one_name(other))
        {
            Some(
                self.host
                    .named(op, handle, name, other, self.layout.base + g, len, arg),
            )
        } else {
            None
        }
    }

    /// Connect to the port `port` at the address `address`. The result is
    /// what Linux would return. `None` if the address is not one the
    /// tenant may connect to: the host layer is not asked to connect
    /// then.
    pub fn connect(&mut self, address: [u8; 4], port: u16, kind: u64) -> Option<u64> {
        let network = self.host.network();
        let loopback = self.host.loopback();
        if may_connect(address, network, loopback) {
            Some(self.host.connect(address, port, kind))
        } else {
            None
        }
    }

    /// A call on a socket of the tenant that connects to nothing, with
    /// the `len` bytes at guest address `g` as its memory. The result is
    /// what Linux would return. `None` if the range is not the tenant's.
    pub fn net(&mut self, op: u32, handle: u64, g: u64, len: u64, arg: u64) -> Option<u64> {
        if g <= DATA_SIZE && len <= DATA_SIZE - g {
            Some(self.host.net(op, handle, self.layout.base + g, len, arg))
        } else {
            None
        }
    }

    /// Let up to `ns` nanoseconds pass, or fewer if what `what` names
    /// comes first: input (`WAIT_INPUT`), or what the tenant waits for on
    /// its sockets (`WAIT_NETWORK`).
    pub fn wait(&mut self, ns: u64, what: u32) {
        self.host.wait(ns, what)
    }

    /// The size of the terminal that the tenant's standard streams are:
    /// its rows times 65536 plus its columns, or 0 if they are none.
    pub fn terminal(&self) -> u64 {
        self.host.terminal()
    }

    /// The signals that came for the tenant from outside since this was
    /// last asked: bit `n - 1` for Linux's signal `n`.
    pub fn signals(&mut self) -> u64 {
        self.host.signals()
    }

    /// The registers for the first entry into the sandbox: the guest's
    /// stack pointer at guest address `sp`, execution at code-cache address
    /// `target`. `None` if either is not what it has to be.
    pub fn start(&self, sp: u64, target: u64) -> Option<Start> {
        if sp < DATA_SIZE && valid_pc(&self.layout, target) {
            Some(Start {
                rt: target,
                rs: self.layout.base + sp,
                ra: self.layout.base,
                rc: self.layout.code_base,
                rb: self.layout.base,
            })
        } else {
            None
        }
    }

    /// The address at which sandboxed code goes on after it entered the
    /// nucleus: `target`, if it is an address of the code cache. The entry
    /// code jumps to nothing that did not come from here.
    pub fn resume(&self, target: u64) -> Option<u64> {
        if valid_pc(&self.layout, target) {
            Some(target)
        } else {
            None
        }
    }
}
