//! The guest's address space: `brk`, `mmap`, `munmap` and `mprotect`.
//!
//! Untrusted, like the rest of the supervisor. It decides where in the
//! tenant's region memory comes and goes. The gate's `map` and `unmap` do
//! it, and they refuse every range that is not in the region. A bug here
//! gives the guest the wrong memory and does nothing else.
//!
//! Two parts of the region are managed here, both between the end of the
//! program and its stack: first the space for `brk`, then the arena for
//! `mmap`. Memory the loader set up (the program, the stack, the context
//! block) is outside both and can neither be mapped over nor unmapped.
//!
//! Protection is not kept: memory the guest has is readable and writable,
//! whatever it asked for, except that memory mapped with `PROT_NONE` is
//! address space only until `mprotect` asks for access.

use alloc::vec;
use alloc::vec::Vec;
use checker::gate::{Gate, Host};

const ENOMEM: u64 = 12;
const EEXIST: u64 = 17;
const EINVAL: u64 = 22;

/// The size of the address space, as far as the guest can find out. This
/// is the smallest size Linux has on arm64, and gVisor expects one of
/// Linux's. Memory is to be had in the first 4 GiB of it only.
const ADDRESS_SPACE: u64 = 1 << 39;

const MAP_PRIVATE: u64 = 0x02;
const MAP_FIXED: u64 = 0x10;
const MAP_ANONYMOUS: u64 = 0x20;
const MAP_FIXED_NOREPLACE: u64 = 0x10_0000;

/// What the guest has at a page of the arena.
#[derive(Clone, Copy, PartialEq)]
enum Page {
    /// Nothing.
    Free,
    /// Address space without memory (`PROT_NONE`).
    Reserved,
    /// Memory.
    Mapped,
}

pub struct Memory {
    /// The host's page size. All memory comes in pages of this size.
    page: u64,
    /// The space for `brk`, and where the break is. Guest addresses.
    brk_lo: u64,
    brk: u64,
    brk_hi: u64,
    /// Guest address of the arena for `mmap`, and what is at its pages.
    arena: u64,
    pages: Vec<Page>,
    /// No page before this one is free: the search for free pages starts
    /// here.
    next: usize,
}

fn err(errno: u64) -> u64 {
    errno.wrapping_neg()
}

impl Memory {
    /// Guest addresses `lo..hi` are free for the guest's memory: nothing
    /// is mapped there. `page` is the host's page size.
    pub fn new(page: u64, lo: u64, hi: u64) -> Memory {
        let lo = lo.next_multiple_of(page);
        let hi = (hi / page * page).max(lo);
        // A quarter for `brk`, at most 1 GiB.
        let brk_size = ((hi - lo) / 4).min(1 << 30) / page * page;
        let arena = lo + brk_size;
        Memory {
            page,
            brk_lo: lo,
            brk: lo,
            brk_hi: arena,
            arena,
            pages: vec![Page::Free; ((hi - arena) / page) as usize],
            next: 0,
        }
    }

    /// The pages of the arena that hold guest addresses `addr..addr + len`,
    /// if `addr` is the address of a page and all of them are in the arena.
    fn range(&self, addr: u64, len: u64) -> Option<(usize, usize)> {
        if addr % self.page != 0 || addr < self.arena {
            return None;
        }
        let end = addr.checked_add(len)?.checked_next_multiple_of(self.page)?;
        let lo = (addr - self.arena) / self.page;
        let hi = (end - self.arena) / self.page;
        (hi <= self.pages.len() as u64).then_some((lo as usize, hi as usize))
    }

    /// Guest address of page `i` of the arena.
    fn addr(&self, i: usize) -> u64 {
        self.arena + i as u64 * self.page
    }

    /// The first `n` free pages in a row.
    fn find(&self, n: usize) -> Option<usize> {
        let mut run = 0;
        for i in self.next..self.pages.len() {
            if self.pages[i] == Page::Free {
                run += 1;
                if run == n {
                    return Some(i + 1 - n);
                }
            } else {
                run = 0;
            }
        }
        None
    }

    /// The stretches of pages in `lo..hi` that are `what`.
    fn runs(&self, lo: usize, hi: usize, what: Page) -> Vec<(usize, usize)> {
        let mut runs = Vec::new();
        let mut start = None;
        for i in lo..hi {
            match (self.pages[i] == what, start) {
                (true, None) => start = Some(i),
                (false, Some(s)) => {
                    runs.push((s, i));
                    start = None;
                }
                _ => {}
            }
        }
        if let Some(s) = start {
            runs.push((s, hi));
        }
        runs
    }

    /// Take the memory of the mapped pages in `lo..hi` away.
    fn release<H: Host>(&mut self, gate: &mut Gate<H>, lo: usize, hi: usize) {
        for (a, b) in self.runs(lo, hi, Page::Mapped) {
            gate.unmap(self.addr(a), (b - a) as u64 * self.page);
        }
    }

    /// `brk(addr)`: move the break to `addr` if that is in the space for
    /// it. The result is where the break is afterwards.
    pub fn brk<H: Host>(&mut self, gate: &mut Gate<H>, addr: u64) -> u64 {
        if addr < self.brk_lo || addr > self.brk_hi {
            return self.brk;
        }
        let old = self.brk.next_multiple_of(self.page);
        let new = addr.next_multiple_of(self.page);
        if new > old {
            if !gate.map(old, new - old) {
                return self.brk;
            }
        } else if new < old {
            gate.unmap(new, old - new);
        }
        self.brk = addr;
        addr
    }

    /// `mmap(addr, len, prot, flags, ...)`: memory that is not a file's and
    /// not shared. The address is the supervisor's choice unless the guest
    /// asks for a fixed one, and then it has to be in the arena.
    pub fn mmap<H: Host>(
        &mut self,
        gate: &mut Gate<H>,
        addr: u64,
        len: u64,
        prot: u64,
        flags: u64,
    ) -> u64 {
        if flags & MAP_ANONYMOUS == 0 || flags & MAP_PRIVATE == 0 || len == 0 {
            return err(EINVAL);
        }
        let Some(n) = len
            .checked_next_multiple_of(self.page)
            .map(|l| l / self.page)
            .filter(|n| *n <= self.pages.len() as u64)
        else {
            return err(ENOMEM);
        };
        let n = n as usize;
        let lo = if flags & (MAP_FIXED | MAP_FIXED_NOREPLACE) != 0 {
            // Linux says of an address that is not a page's: not valid, if
            // it lies in the address space, and no memory, if beyond it.
            // gVisor finds the size of the address space that way.
            if addr % self.page != 0 && addr.checked_add(len).is_some_and(|e| e <= ADDRESS_SPACE) {
                return err(EINVAL);
            }
            let Some((lo, hi)) = self.range(addr, len) else {
                return err(ENOMEM);
            };
            if flags & MAP_FIXED_NOREPLACE != 0
                && self.pages[lo..hi].iter().any(|p| *p != Page::Free)
            {
                return err(EEXIST);
            }
            lo
        } else {
            let Some(lo) = self.find(n) else {
                return err(ENOMEM);
            };
            lo
        };
        let hi = lo + n;
        if prot & 7 != 0 {
            // Fresh memory, also where there was some.
            if !gate.map(self.addr(lo), n as u64 * self.page) {
                return err(ENOMEM);
            }
            self.pages[lo..hi].fill(Page::Mapped);
        } else {
            self.release(gate, lo, hi);
            self.pages[lo..hi].fill(Page::Reserved);
        }
        while self.pages.get(self.next).is_some_and(|p| *p != Page::Free) {
            self.next += 1;
        }
        self.addr(lo)
    }

    /// `munmap(addr, len)`, for memory of the arena.
    pub fn munmap<H: Host>(&mut self, gate: &mut Gate<H>, addr: u64, len: u64) -> u64 {
        let Some((lo, hi)) = self.range(addr, len).filter(|_| len != 0) else {
            return err(EINVAL);
        };
        self.release(gate, lo, hi);
        self.pages[lo..hi].fill(Page::Free);
        self.next = self.next.min(lo);
        0
    }

    /// `mprotect(addr, len, prot)`. In the arena, address space without
    /// memory gets memory when the guest asks for access. Everything else
    /// stays as it is.
    pub fn mprotect<H: Host>(&mut self, gate: &mut Gate<H>, addr: u64, len: u64, prot: u64) -> u64 {
        if addr % self.page != 0 {
            return err(EINVAL);
        }
        // Outside the arena is the memory the loader set up, and `brk`'s.
        let Some((lo, hi)) = self.range(addr, len) else {
            return 0;
        };
        if self.pages[lo..hi].contains(&Page::Free) {
            return err(ENOMEM);
        }
        if prot & 7 != 0 {
            for (a, b) in self.runs(lo, hi, Page::Reserved) {
                if !gate.map(self.addr(a), (b - a) as u64 * self.page) {
                    return err(ENOMEM);
                }
                self.pages[a..b].fill(Page::Mapped);
            }
        }
        0
    }
}
