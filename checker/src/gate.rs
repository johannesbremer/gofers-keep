//! The gate: everything the nucleus does for sandboxed code goes through
//! here.
//!
//! The parts of the nucleus that are complicated (translating code, finding
//! the block for a guest address, emulating system calls) are untrusted.
//! They hold a [`Gate`] and can act on the system only through its methods:
//!
//! * [`Gate::install`] is the only way to write to the code cache, and it
//!   asks the checker first;
//! * [`Gate::start`] gives the registers with which sandboxed code starts,
//!   and [`Gate::resume`] the address at which it goes on; nothing else
//!   reaches the registers the sandbox relies on;
//! * [`Gate::read`], [`Gate::write`] and [`Gate::output`] reach the
//!   tenant's region and nothing else;
//! * [`Gate::map`] and [`Gate::unmap`] give the tenant memory and take it
//!   away, in the tenant's region and nowhere else.
//!
//! The fields of a `Gate` are private, and this crate and its users outside
//! the host layer have no `unsafe`, so Rust's rules keep untrusted code to
//! these methods. `refinement/CheckerProof/Gate.lean` proves that whatever
//! is called here, in any order and with any arguments, the invariant of
//! the sandbox proof holds afterwards.
//!
//! The host layer behind [`Host`] is trusted and assumed.

use crate::{DATA_SIZE, Layout, may_install, valid_pc};

/// The host layer, as far as the gate uses it. What its methods do is an
/// assumption of the proofs.
pub trait Host {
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
    /// there before is gone. Returns whether it did; it does nothing if the
    /// range is not whole pages. The gate calls this only for ranges of the
    /// region.
    fn map(&mut self, addr: u64, len: u64) -> bool;
    /// Take away the memory at the `len` bytes at host address `addr`, so
    /// that every access there faults. Returns whether it did; it does
    /// nothing if the range is not whole pages. The gate calls this only
    /// for ranges of the region.
    fn unmap(&mut self, addr: u64, len: u64) -> bool;
}

/// The layout and the host layer, behind the gate's methods.
pub struct Gate<H: Host> {
    layout: Layout,
    host: H,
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

impl<H: Host> Gate<H> {
    /// A gate for a layout from [`crate::layout`].
    pub fn new(layout: Layout, host: H) -> Gate<H> {
        Gate { layout, host }
    }

    /// Where the region and the code cache lie.
    pub fn layout(&self) -> Layout {
        self.layout
    }

    /// Write the instruction word `word` at address `addr` of the code
    /// cache, if the checker accepts it there. Returns whether it did.
    pub fn install(&mut self, addr: u64, word: u32) -> bool {
        if may_install(&self.layout, addr, word) {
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
    /// or not whole pages of the host.
    pub fn map(&mut self, g: u64, len: u64) -> bool {
        if g <= DATA_SIZE && len <= DATA_SIZE - g {
            self.host.map(self.layout.base + g, len)
        } else {
            false
        }
    }

    /// Take the memory at guest addresses `g..g + len` away from the
    /// tenant. Returns whether it did: not if the range is not the
    /// tenant's, or not whole pages of the host.
    pub fn unmap(&mut self, g: u64, len: u64) -> bool {
        if g <= DATA_SIZE && len <= DATA_SIZE - g {
            self.host.unmap(self.layout.base + g, len)
        } else {
            false
        }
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
