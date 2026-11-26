//! The host layer for macOS on Apple Silicon: the tenant's region and the
//! code cache as memory of this process. Trusted, and what the proofs
//! assume of it is `HostOk` and `SetupOk` in `refinement/CheckerProof/`.
//!
//! It decides nothing. The gate says what to reserve and where to write,
//! and has checked the addresses.

use checker::DATA_SIZE;
use checker::gate::Host;
use std::ffi::CString;
use std::io;
use std::sync::Mutex;

/// The memory objects of this process: memory without an address, as
/// POSIX shared memory that has no name any more. An object's number is its
/// place here. All of them are `OBJECT_SIZE` bytes long, which costs
/// nothing until pages are touched. They are never given back.
static OBJECTS: Mutex<Vec<i32>> = Mutex::new(Vec::new());

/// The container's image: one file of the host, opened to read before the
/// tenant starts. Its bytes are all of the host's file system that a
/// tenant can get, and only as copies in its region.
static IMAGE: Mutex<Option<std::fs::File>> = Mutex::new(None);

/// Make `file` the container's image.
pub fn set_image(file: std::fs::File) {
    if let Ok(mut image) = IMAGE.lock() {
        *image = Some(file);
    }
}

/// The size of a memory object. macOS sets the size of shared memory once.
const OBJECT_SIZE: u64 = DATA_SIZE;

/// How many memory objects there can be.
const MAX_OBJECTS: usize = 256;

/// The host's page size.
pub const PAGE: u64 = 16384;

fn mmap(addr: u64, len: u64, prot: i32, flags: i32) -> Option<u64> {
    let p = unsafe {
        libc::mmap(
            addr as *mut libc::c_void,
            len as usize,
            prot,
            libc::MAP_PRIVATE | libc::MAP_ANON | flags,
            -1,
            0,
        )
    };
    (p != libc::MAP_FAILED).then_some(p as u64)
}

/// Write bytes at `addr`, which the caller knows to be code memory of
/// this process, and make the CPU see them. The memory is `MAP_JIT`: a
/// thread can write it only after switching itself to writing, and no
/// accepted instruction does that.
unsafe fn write_jit(addr: u64, bytes: &[u8]) {
    unsafe {
        libc::pthread_jit_write_protect_np(0);
        core::ptr::copy_nonoverlapping(bytes.as_ptr(), addr as *mut u8, bytes.len());
        libc::pthread_jit_write_protect_np(1);
        sys_icache_invalidate(addr as *mut libc::c_void, bytes.len());
    }
}

/// The host layer behind the gate.
#[derive(Default)]
pub struct HostLayer {
    /// Address of the tenant's region, once it is reserved.
    region: Option<u64>,
    /// Whether the code cache is reserved.
    code: bool,
    /// Which pages of the region the guest has: one bit for each page.
    mapped: Vec<u64>,
    /// Which of them it can write.
    writable: Vec<u64>,
}

impl HostLayer {
    /// A host layer that has reserved nothing yet. `Gate::setup` does that.
    pub fn new() -> HostLayer {
        HostLayer::default()
    }

    /// Note that the guest has the pages at guest addresses `lo..hi`, or
    /// has them no longer, and whether it can write them. Both addresses
    /// are multiples of the page size.
    fn mark(&mut self, lo: u64, hi: u64, has: bool, writable: bool) {
        for page in lo / PAGE..hi / PAGE {
            let (word, bit) = ((page / 64) as usize, 1u64 << (page % 64));
            for (bits, set) in [
                (&mut self.mapped, has),
                (&mut self.writable, has && writable),
            ] {
                if set {
                    bits[word] |= bit;
                } else {
                    bits[word] &= !bit;
                }
            }
        }
    }

    /// The `len` bytes at host address `addr` are memory the guest has,
    /// and can write if `write` asks for that.
    fn committed(&self, addr: u64, len: u64, write: bool) -> bool {
        let Some(base) = self.region else {
            return false;
        };
        let bits = if write { &self.writable } else { &self.mapped };
        let g = addr.wrapping_sub(base);
        match g.checked_add(len) {
            Some(end) if end <= DATA_SIZE => (g / PAGE..end.div_ceil(PAGE))
                .all(|page| bits[(page / 64) as usize] & (1 << (page % 64)) != 0),
            _ => false,
        }
    }

    /// Map fresh memory with protection `prot` over the `len` bytes at host
    /// address `addr`, which the caller knows to lie in the region. Only
    /// whole pages, and never executable.
    fn remap(&mut self, addr: u64, len: u64, prot: i32) -> bool {
        let Some(base) = self.region else {
            return false;
        };
        if len == 0 || addr % PAGE != 0 || len % PAGE != 0 {
            return false;
        }
        if mmap(addr, len, prot, libc::MAP_FIXED).is_none() {
            return false;
        }
        let g = addr - base;
        let has = prot != libc::PROT_NONE;
        self.mark(g, g + len, has, has);
        true
    }
}

impl Host for HostLayer {
    fn reserve_region(&mut self, len: u64) -> Option<u64> {
        if self.region.is_some() {
            return None;
        }
        // Address space only: nothing is accessible until the gate maps it.
        let base = mmap(0, len, libc::PROT_NONE, 0)?;
        self.region = Some(base);
        self.mapped = vec![0; (DATA_SIZE / PAGE / 64) as usize];
        self.writable = self.mapped.clone();
        Some(base)
    }

    fn reserve_code(&mut self, len: u64) -> Option<u64> {
        if self.code {
            return None;
        }
        let addr = mmap(
            0,
            len,
            libc::PROT_READ | libc::PROT_WRITE | libc::PROT_EXEC,
            libc::MAP_JIT,
        )?;
        self.code = true;
        Some(addr)
    }

    fn write_page(&mut self, addr: u64, words: &[u32; 45]) {
        // The gate passes the address `reserve_code` gave.
        let mut bytes = [0u8; 180];
        for (i, w) in words.iter().enumerate() {
            bytes[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
        }
        unsafe { write_jit(addr, &bytes) };
    }

    fn write_addr(&mut self, addr: u64, value: u64) {
        // The gate passes an address on the page it wrote before.
        unsafe { write_jit(addr, &value.to_le_bytes()) };
    }

    fn write_code(&mut self, addr: u64, word: u32) {
        // The gate has checked that `addr` is an address of the code cache.
        unsafe { write_jit(addr, &word.to_le_bytes()) };
    }

    fn read(&self, addr: u64) -> Option<u64> {
        if self.committed(addr, 8, false) {
            Some(unsafe { core::ptr::read_unaligned(addr as *const u64) })
        } else {
            None
        }
    }

    fn write(&mut self, addr: u64, value: u64) -> bool {
        if self.committed(addr, 8, true) {
            unsafe { core::ptr::write_unaligned(addr as *mut u64, value) };
            true
        } else {
            false
        }
    }

    fn output(&mut self, fd: u32, addr: u64, len: u64) -> u64 {
        const EFAULT: u64 = 14;
        const EIO: u64 = 5;
        if !self.committed(addr, len, false) {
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

    fn new_object(&mut self) -> Option<u64> {
        let mut objects = OBJECTS.lock().ok()?;
        if objects.len() >= MAX_OBJECTS {
            return None;
        }
        // Shared memory under a name of this process, which is taken away
        // at once: nothing else can open it.
        let name = format!("/keep-{}-{}", unsafe { libc::getpid() }, objects.len());
        let name = CString::new(name).ok()?;
        let fd = unsafe {
            libc::shm_open(
                name.as_ptr(),
                libc::O_RDWR | libc::O_CREAT | libc::O_EXCL,
                0o600,
            )
        };
        if fd < 0 {
            return None;
        }
        unsafe { libc::shm_unlink(name.as_ptr()) };
        if unsafe { libc::ftruncate(fd, OBJECT_SIZE as i64) } != 0 {
            unsafe { libc::close(fd) };
            return None;
        }
        objects.push(fd);
        Some(objects.len() as u64 - 1)
    }

    fn map_object(
        &mut self,
        addr: u64,
        len: u64,
        object: u64,
        offset: u64,
        writable: bool,
    ) -> bool {
        // The gate has checked that the range lies in the region.
        let Some(base) = self.region else {
            return false;
        };
        if len == 0 || addr % PAGE != 0 || len % PAGE != 0 || offset % PAGE != 0 {
            return false;
        }
        if offset > OBJECT_SIZE || len > OBJECT_SIZE - offset {
            return false;
        }
        // Only an object made here: never another file of this process.
        let fd = match OBJECTS.lock() {
            Ok(objects) => match usize::try_from(object).ok().and_then(|i| objects.get(i)) {
                Some(fd) => *fd,
                None => return false,
            },
            Err(_) => return false,
        };
        let prot = if writable {
            libc::PROT_READ | libc::PROT_WRITE
        } else {
            libc::PROT_READ
        };
        let p = unsafe {
            libc::mmap(
                addr as *mut libc::c_void,
                len as usize,
                prot,
                libc::MAP_SHARED | libc::MAP_FIXED,
                fd,
                offset as i64,
            )
        };
        if p == libc::MAP_FAILED {
            return false;
        }
        let g = addr - base;
        self.mark(g, g + len, true, writable);
        true
    }

    fn image_size(&self) -> u64 {
        match IMAGE.lock() {
            Ok(image) => image
                .as_ref()
                .and_then(|f| f.metadata().ok())
                .map_or(0, |m| m.len()),
            Err(_) => 0,
        }
    }

    fn read_image(&mut self, addr: u64, len: u64, offset: u64) -> u64 {
        use std::os::fd::AsRawFd;
        const EBADF: u64 = 9;
        const EFAULT: u64 = 14;
        const EIO: u64 = 5;
        // The gate has checked that the range lies in the region. It has
        // to be memory the guest can write.
        if !self.committed(addr, len, true) {
            return EFAULT.wrapping_neg();
        }
        let Ok(image) = IMAGE.lock() else {
            return EIO.wrapping_neg();
        };
        let Some(file) = image.as_ref() else {
            return EBADF.wrapping_neg();
        };
        let Ok(offset) = i64::try_from(offset) else {
            return 0;
        };
        let n = unsafe {
            libc::pread(
                file.as_raw_fd(),
                addr as *mut libc::c_void,
                len as usize,
                offset,
            )
        };
        if n < 0 {
            let errno = io::Error::last_os_error()
                .raw_os_error()
                .unwrap_or(EIO as i32);
            (errno as u64).wrapping_neg()
        } else {
            n as u64
        }
    }

    fn clock(&self, which: u32) -> u64 {
        let id = if which == 0 {
            libc::CLOCK_MONOTONIC
        } else {
            libc::CLOCK_REALTIME
        };
        let mut t = libc::timespec {
            tv_sec: 0,
            tv_nsec: 0,
        };
        unsafe { libc::clock_gettime(id, &mut t) };
        (t.tv_sec as u64)
            .wrapping_mul(1_000_000_000)
            .wrapping_add(t.tv_nsec as u64)
    }

    fn input(&mut self, addr: u64, len: u64) -> u64 {
        // Linux's numbers, which the guest knows.
        const EAGAIN: u64 = 11;
        const EFAULT: u64 = 14;
        const EIO: u64 = 5;
        // The gate has checked that the range lies in the region. It has
        // to be memory the guest can write.
        if !self.committed(addr, len, true) {
            return EFAULT.wrapping_neg();
        }
        if !readable(0) {
            return EAGAIN.wrapping_neg();
        }
        let n = unsafe { libc::read(0, addr as *mut libc::c_void, len as usize) };
        if n < 0 { EIO.wrapping_neg() } else { n as u64 }
    }

    fn wait(&mut self, ns: u64, what: u32) {
        crate::outside::wait(ns, what)
    }

    fn terminal(&self) -> u64 {
        crate::outside::terminal()
    }

    fn signals(&mut self) -> u64 {
        crate::outside::signals()
    }

    fn random(&mut self, addr: u64, len: u64) -> bool {
        // The gate has checked that the range lies in the region. It has
        // to be memory the guest can write.
        if !self.committed(addr, len, true) {
            return false;
        }
        unsafe { libc::arc4random_buf(addr as *mut libc::c_void, len as usize) };
        true
    }

    fn file(&mut self, op: u32, handle: u64, addr: u64, len: u64, arg: u64) -> u64 {
        const EFAULT: u64 = 14;
        // The gate has checked that the range lies in the region. It has
        // to be memory the guest has, and can write if the call writes it.
        if !self.committed(addr, len, crate::files::writes_memory(op)) {
            return EFAULT.wrapping_neg();
        }
        // No thread of the guest runs while this does: the memory is this
        // call's alone.
        let memory: &mut [u8] = if len == 0 {
            &mut []
        } else {
            unsafe { core::slice::from_raw_parts_mut(addr as *mut u8, len as usize) }
        };
        crate::files::call(op, handle, memory, arg)
    }

    fn net(&mut self, op: u32, handle: u64, addr: u64, len: u64, arg: u64) -> u64 {
        const EFAULT: u64 = 14;
        // The gate has checked that the range lies in the region. It has
        // to be memory the guest has, and can write if the call writes it.
        if !self.committed(addr, len, crate::net::writes_memory(op)) {
            return EFAULT.wrapping_neg();
        }
        // No thread of the guest runs while this does: the memory is this
        // call's alone.
        let memory: &mut [u8] = if len == 0 {
            &mut []
        } else {
            unsafe { core::slice::from_raw_parts_mut(addr as *mut u8, len as usize) }
        };
        crate::net::call(op, handle, memory, arg)
    }
}

/// Is there something to read on the host's descriptor `fd`, or is it at
/// its end?
fn readable(fd: i32) -> bool {
    let mut p = libc::pollfd {
        fd,
        events: libc::POLLIN,
        revents: 0,
    };
    unsafe { libc::poll(&mut p, 1, 0) > 0 }
}

unsafe extern "C" {
    fn sys_icache_invalidate(start: *mut libc::c_void, len: usize);
}
