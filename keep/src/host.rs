//! The host layer for macOS on Apple Silicon: the tenant's region and the
//! code cache as memory of this process. Trusted.

use checker::gate::Host;
use checker::{CODE_SIZE, DATA_SIZE};
use std::io;

/// The host's page size.
pub const PAGE: u64 = 16384;
/// Size of the guard zone after the region.
pub const GUARD: u64 = 65536;

fn mmap(len: u64, prot: i32, flags: i32) -> io::Result<u64> {
    let p = unsafe { libc::mmap(core::ptr::null_mut(), len as usize, prot, flags, -1, 0) };
    if p == libc::MAP_FAILED {
        Err(io::Error::last_os_error())
    } else {
        Ok(p as u64)
    }
}

/// The tenant's region: `DATA_SIZE` bytes of address space followed by the
/// guard zone. Nothing is accessible until it is committed. Never
/// executable.
pub struct Region {
    pub base: u64,
}

impl Region {
    pub fn reserve() -> io::Result<Region> {
        let base = mmap(
            DATA_SIZE + GUARD,
            libc::PROT_NONE,
            libc::MAP_PRIVATE | libc::MAP_ANON,
        )?;
        Ok(Region { base })
    }

    /// Make the pages that hold guest addresses `g..g + len` readable and
    /// writable. Returns the range of whole pages.
    pub fn commit(&self, g: u64, len: u64) -> io::Result<(u64, u64)> {
        let start = g / PAGE * PAGE;
        let end = g
            .checked_add(len)
            .and_then(|e| e.checked_next_multiple_of(PAGE))
            .filter(|e| *e <= DATA_SIZE)
            .ok_or_else(|| io::Error::other("range outside the region"))?;
        let r = unsafe {
            libc::mprotect(
                (self.base + start) as *mut libc::c_void,
                (end - start) as usize,
                libc::PROT_READ | libc::PROT_WRITE,
            )
        };
        if r != 0 {
            return Err(io::Error::last_os_error());
        }
        Ok((start, end))
    }
}

/// The code cache, with one page for the nucleus's entry code before it.
/// Sandboxed threads can execute it and not write it: the mapping is
/// `MAP_JIT`, which a thread can write only after switching itself to
/// writing, and no accepted instruction does that.
pub struct Cache {
    /// Address of the entry code.
    pub entry_code: u64,
    /// Address of the code cache.
    pub code_base: u64,
}

impl Cache {
    pub fn reserve() -> io::Result<Cache> {
        let map = mmap(
            PAGE + CODE_SIZE,
            libc::PROT_READ | libc::PROT_WRITE | libc::PROT_EXEC,
            libc::MAP_PRIVATE | libc::MAP_ANON | libc::MAP_JIT,
        )?;
        Ok(Cache {
            entry_code: map,
            code_base: map + PAGE,
        })
    }

    /// Write bytes at `addr`, which the caller knows to be inside this
    /// mapping, and make the CPU see them.
    unsafe fn write(&self, addr: u64, bytes: &[u8]) {
        unsafe {
            libc::pthread_jit_write_protect_np(0);
            core::ptr::copy_nonoverlapping(bytes.as_ptr(), addr as *mut u8, bytes.len());
            libc::pthread_jit_write_protect_np(1);
            sys_icache_invalidate(addr as *mut libc::c_void, bytes.len());
        }
    }

    /// Put the nucleus's entry code on its page and the entry slot at the
    /// start of the code cache: one `b` to the entry code. This is the only
    /// code that enters the mapping without the checker.
    pub fn write_entry(&self, blob: &[u8]) {
        assert!(blob.len() as u64 <= PAGE);
        unsafe { self.write(self.entry_code, blob) };
        let off = ((self.entry_code as i64 - self.code_base as i64) / 4) as u32 & 0x03FF_FFFF;
        unsafe { self.write(self.code_base, &(0x1400_0000 | off).to_le_bytes()) };
    }
}

/// The host layer behind the gate: the region, the code cache, and which
/// guest memory is committed.
pub struct HostLayer {
    pub region: Region,
    pub cache: Cache,
    /// Which pages of the region the guest has: one bit for each page.
    mapped: Vec<u64>,
}

impl HostLayer {
    /// Reserve a region and a code cache, and put the entry code and the
    /// entry slot in place.
    pub fn reserve(blob: &[u8]) -> io::Result<HostLayer> {
        let region = Region::reserve()?;
        let cache = Cache::reserve()?;
        cache.write_entry(blob);
        Ok(HostLayer {
            region,
            cache,
            mapped: vec![0; (DATA_SIZE / PAGE / 64) as usize],
        })
    }

    /// Note that the guest has the pages at guest addresses `lo..hi`, or
    /// has them no longer. Both are multiples of the page size.
    fn mark(&mut self, lo: u64, hi: u64, has: bool) {
        for page in lo / PAGE..hi / PAGE {
            let (word, bit) = ((page / 64) as usize, 1u64 << (page % 64));
            if has {
                self.mapped[word] |= bit;
            } else {
                self.mapped[word] &= !bit;
            }
        }
    }

    /// Give the guest memory at guest addresses `g..g + len`. For the
    /// loader.
    pub fn commit(&mut self, g: u64, len: u64) -> io::Result<()> {
        let (lo, hi) = self.region.commit(g, len)?;
        self.mark(lo, hi, true);
        Ok(())
    }

    /// The `len` bytes at host address `addr` are committed guest memory.
    fn committed(&self, addr: u64, len: u64) -> bool {
        let g = addr.wrapping_sub(self.region.base);
        match g.checked_add(len) {
            Some(end) if end <= DATA_SIZE => (g / PAGE..end.div_ceil(PAGE))
                .all(|page| self.mapped[(page / 64) as usize] & (1 << (page % 64)) != 0),
            _ => false,
        }
    }

    /// Map fresh memory with protection `prot` over the `len` bytes at host
    /// address `addr`, which the caller knows to lie in the region. Only
    /// whole pages, and never executable.
    fn remap(&mut self, addr: u64, len: u64, prot: i32) -> bool {
        if len == 0 || addr % PAGE != 0 || len % PAGE != 0 {
            return false;
        }
        let p = unsafe {
            libc::mmap(
                addr as *mut libc::c_void,
                len as usize,
                prot,
                libc::MAP_PRIVATE | libc::MAP_ANON | libc::MAP_FIXED,
                -1,
                0,
            )
        };
        if p == libc::MAP_FAILED {
            return false;
        }
        let g = addr - self.region.base;
        self.mark(g, g + len, prot != libc::PROT_NONE);
        true
    }

    /// Copy `bytes` to guest address `g`. For the loader.
    pub fn load(&mut self, g: u64, bytes: &[u8]) -> Option<()> {
        let addr = self.region.base.checked_add(g)?;
        if !self.committed(addr, bytes.len() as u64) {
            return None;
        }
        unsafe { core::ptr::copy_nonoverlapping(bytes.as_ptr(), addr as *mut u8, bytes.len()) };
        Some(())
    }
}

impl Host for HostLayer {
    fn write_code(&mut self, addr: u64, word: u32) {
        // The gate has checked that `addr` is an address of the code cache.
        unsafe { self.cache.write(addr, &word.to_le_bytes()) };
    }

    fn read(&self, addr: u64) -> Option<u64> {
        if self.committed(addr, 8) {
            Some(unsafe { core::ptr::read_unaligned(addr as *const u64) })
        } else {
            None
        }
    }

    fn write(&mut self, addr: u64, value: u64) -> bool {
        if self.committed(addr, 8) {
            unsafe { core::ptr::write_unaligned(addr as *mut u64, value) };
            true
        } else {
            false
        }
    }

    fn output(&mut self, fd: u32, addr: u64, len: u64) -> u64 {
        const EFAULT: u64 = 14;
        const EIO: u64 = 5;
        if !self.committed(addr, len) {
            return EFAULT.wrapping_neg();
        }
        let n = unsafe { libc::write(fd as i32, addr as *const libc::c_void, len as usize) };
        if n < 0 {
            let errno = io::Error::last_os_error()
                .raw_os_error()
                .unwrap_or(EIO as i32);
            (errno as u64).wrapping_neg()
        } else {
            n as u64
        }
    }

    fn map(&mut self, addr: u64, len: u64) -> bool {
        // The gate has checked that the range lies in the region.
        self.remap(addr, len, libc::PROT_READ | libc::PROT_WRITE)
    }

    fn unmap(&mut self, addr: u64, len: u64) -> bool {
        // The gate has checked that the range lies in the region. The
        // address space stays reserved: nothing else can come to lie there.
        self.remap(addr, len, libc::PROT_NONE)
    }
}

unsafe extern "C" {
    fn sys_icache_invalidate(start: *mut libc::c_void, len: usize);
}
