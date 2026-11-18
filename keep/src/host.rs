//! The host layer for macOS on Apple Silicon: the tenant's region and the
//! code cache as memory of this process. Trusted.

use checker::{CODE_SIZE, DATA_SIZE, Layout, may_install};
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

/// The refusal of the checker.
#[derive(Debug)]
pub struct Refused {
    pub addr: u64,
    pub word: u32,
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

    /// Put the nucleus's entry code on its page and the entry slots at the
    /// start of the code cache. This is the only code that enters the
    /// mapping without the checker.
    pub fn write_entries(&self, blob: &[u8], entries: u64) {
        assert!(blob.len() as u64 <= PAGE && entries * 4 <= PAGE);
        unsafe { self.write(self.entry_code, blob) };
        for i in 0..entries {
            // Slot i: `b` to entry i of the entry code, 8 bytes apart.
            let slot = self.code_base + 4 * i;
            let target = self.entry_code + 8 * i;
            let off = ((target as i64 - slot as i64) / 4) as u32 & 0x03FF_FFFF;
            unsafe { self.write(slot, &(0x1400_0000 | off).to_le_bytes()) };
        }
    }

    /// Write one instruction word into the code cache, if the checker
    /// accepts it there. Every word that sandboxed code can run, apart from
    /// the entry slots, gets in through here.
    pub fn install(&self, l: &Layout, addr: u64, word: u32) -> Result<(), Refused> {
        assert_eq!(l.code_base, self.code_base);
        if !may_install(l, addr, word) {
            return Err(Refused { addr, word });
        }
        unsafe { self.write(addr, &word.to_le_bytes()) };
        Ok(())
    }
}

unsafe extern "C" {
    fn sys_icache_invalidate(start: *mut libc::c_void, len: usize);
}
