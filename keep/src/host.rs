//! The host layer for macOS on Apple Silicon: the tenant's region and the
//! code cache as memory of this process. Trusted, and what the proofs
//! assume of it is `HostOk` and `SetupOk` in `refinement/CheckerProof/`.
//!
//! It decides nothing. The gate says what to reserve and where to write,
//! and has checked the addresses.

use checker::DATA_SIZE;
use checker::account::Account;
use checker::gate::Host;
use std::cell::UnsafeCell;
use std::ffi::CString;
use std::io;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};

/// A memory object: memory without an address, as POSIX shared memory that
/// has no name any more. `high` is how many of its pages lie below the
/// highest that was ever mapped, for whoever wants to know where the
/// memory went; no decision looks there.
struct Object {
    fd: i32,
    high: u64,
}

/// The memory objects of this process. An object's number is its place
/// here. All of them are `OBJECT_SIZE` bytes long, which costs nothing
/// until pages are touched. They are never given back.
static OBJECTS: Mutex<Vec<Object>> = Mutex::new(Vec::new());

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

/// The tenant's account of memory. The counting is the gate's, in the
/// proven crate (`checker/src/account.rs`, `checker/src/gate.rs`): which
/// pages of a region are the tenant's own, how far each memory object is
/// counted, how many pages of code memory were written, and that the sum
/// stays within the limit. What is left here is to keep the one account
/// of this process, to hand it to the gate when it asks, and to say how
/// much `keep` holds for the tenant itself.
///
/// To what the gates count comes what `keep` has from the system's
/// allocator for itself (`heap.rs`): the supervisor keeps what it knows of
/// the tenant there, and the tenant decides how much that is. The sum is
/// never less than what the tenant makes `keep` use of the memory a
/// program can count. It can be more: a page that is mapped and was never
/// touched costs the host nothing yet. Not in it is what macOS keeps for
/// the process itself: its tables for the mappings, and what sockets
/// hold.
struct Kept(UnsafeCell<Account>);

// `keep` runs its tenant, the supervisor and the gates on one thread, and
// a reference to the account lives only while one method of the account
// runs, none of which calls back into `keep`.
unsafe impl Sync for Kept {}

static ACCOUNT: Kept = Kept(UnsafeCell::new(Account::new(u64::MAX)));
/// How many bytes the tenant may have. The account has the same limit in
/// pages; this one is for what `keep` takes for itself, and for what is
/// said when the limit is passed.
static LIMIT: AtomicU64 = AtomicU64::new(u64::MAX);
/// How many pages are pages of memory objects, and of code caches. For
/// whoever wants to know where the memory went; no decision looks here.
static OF_OBJECTS: AtomicU64 = AtomicU64::new(0);
static OF_CODE: AtomicU64 = AtomicU64::new(0);

/// From now on the tenant has at most `bytes` bytes of memory, all of its
/// sandboxes and what `keep` keeps for it together. To be called before
/// the tenant has a sandbox: the account starts anew.
pub fn set_memory_limit(bytes: u64) {
    LIMIT.store(bytes, Ordering::SeqCst);
    unsafe { *ACCOUNT.0.get() = Account::new(bytes / PAGE) };
}

/// How many pages the gates have given the tenant.
fn pages_used() -> u64 {
    unsafe { (*ACCOUNT.0.get()).used() }
}

/// How many bytes of memory the tenant has: what the gates have given, and
/// what `keep` has for itself.
pub fn memory_used() -> u64 {
    pages_used() * PAGE + crate::heap::bytes()
}

/// The same, in four parts: memory of the tenant's own, pages of memory
/// objects, pages of translated code, and what `keep` has for itself.
pub fn memory_used_as() -> (u64, u64, u64, u64) {
    let (all, objects, code) = (
        pages_used(),
        OF_OBJECTS.load(Ordering::SeqCst),
        OF_CODE.load(Ordering::SeqCst),
    );
    (
        all.saturating_sub(objects + code) * PAGE,
        objects * PAGE,
        code * PAGE,
        crate::heap::bytes(),
    )
}

/// `keep` has taken more memory for itself. The same limit holds: beyond
/// it the tenant ends here, as a process does that Linux ends for the
/// memory it wants.
pub(crate) fn heap_grew() {
    let limit = LIMIT.load(Ordering::Relaxed);
    if limit != u64::MAX && memory_used() > limit {
        over();
    }
}

/// End `keep`: the tenant asked for more memory than it may have. Makes
/// only calls that may be made anywhere, also inside the allocator.
fn over() -> ! {
    const BEFORE: &[u8] = b"keep: more memory was asked for than --memory allows (";
    const AFTER: &[u8] = b" bytes were in use); ended\n";
    let mut digits = [0u8; 20];
    let (mut at, mut n) = (digits.len(), memory_used());
    loop {
        at -= 1;
        digits[at] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    let mut text = [0u8; 128];
    let mut len = 0;
    for part in [BEFORE, &digits[at..], AFTER] {
        text[len..len + part.len()].copy_from_slice(part);
        len += part.len();
    }
    crate::outside::end(137, &text[..len])
}

/// Give the pages `lo..hi` their bit in `bits`, or take it away.
fn set(bits: &mut [u64], lo: u64, hi: u64, to: bool) {
    for page in lo..hi {
        let (word, bit) = ((page / 64) as usize, 1u64 << (page % 64));
        if to {
            bits[word] |= bit;
        } else {
            bits[word] &= !bit;
        }
    }
}

/// The size of a memory object. macOS sets the size of shared memory once.
const OBJECT_SIZE: u64 = DATA_SIZE;

/// How many memory objects there can be: as many as the account counts.
const MAX_OBJECTS: usize = checker::account::OBJECTS as usize;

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

/// Code that this thread wrote and that the CPU is not made to see yet:
/// the ranges of byte addresses, and whether the thread is switched to
/// writing code memory (the switch is the thread's own). `write_jit` adds
/// to it, `code_written` empties it.
struct Pending {
    ranges: [(u64, u64); PENDING_RANGES],
    count: usize,
    writing: bool,
}

/// How many ranges of written code are noted before they are flushed. A
/// translated block is one range; the jumps of earlier blocks that are
/// pointed at it are one each.
const PENDING_RANGES: usize = 64;

thread_local! {
    static PENDING: core::cell::RefCell<Pending> = const {
        core::cell::RefCell::new(Pending {
            ranges: [(0, 0); PENDING_RANGES],
            count: 0,
            writing: false,
        })
    };
}

/// Write bytes at `addr`, which the caller knows to be code memory of
/// this process. The memory is `MAP_JIT`: a thread can write it only
/// after switching itself to writing, and no accepted instruction does
/// that; while switched to writing it cannot run code there. The thread
/// stays switched, and the CPU does not see the bytes, until
/// [`code_written`], which has to come before code memory runs again.
unsafe fn write_jit(addr: u64, bytes: &[u8]) {
    let full = PENDING.with_borrow_mut(|p| {
        if !p.writing {
            unsafe { libc::pthread_jit_write_protect_np(0) };
            p.writing = true;
        }
        unsafe { core::ptr::copy_nonoverlapping(bytes.as_ptr(), addr as *mut u8, bytes.len()) };
        let end = addr + bytes.len() as u64;
        match p.count.checked_sub(1).map(|i| &mut p.ranges[i]) {
            // Most writes continue the one before.
            Some(last) if last.1 == addr => last.1 = end,
            _ => {
                p.ranges[p.count] = (addr, end);
                p.count += 1;
            }
        }
        p.count == PENDING_RANGES
    });
    if full {
        code_written();
    }
}

/// Make the CPU see the code that this thread wrote, and switch the thread
/// back to running code. Called before sandboxed code runs again.
pub fn code_written() {
    PENDING.with_borrow_mut(|p| {
        if p.writing {
            unsafe { libc::pthread_jit_write_protect_np(1) };
            p.writing = false;
        }
        for &(lo, hi) in &p.ranges[..p.count] {
            unsafe { sys_icache_invalidate(lo as *mut libc::c_void, (hi - lo) as usize) };
        }
        p.count = 0;
    });
}

/// The host layer behind the gate.
pub struct HostLayer {
    /// Address of the tenant's region, once it is reserved.
    region: Option<u64>,
    /// Which pages of the region the guest has: one bit for each page.
    mapped: Vec<u64>,
    /// Which of them it can write.
    writable: Vec<u64>,
    /// Where the code memory is, once it is reserved, and how many of its
    /// pages lie below the highest that was written: for whoever wants to
    /// know where the memory went.
    code_base: Option<u64>,
    code_pages: u64,
}

impl HostLayer {
    /// A host layer that has reserved nothing yet. `Gate::setup` does that.
    /// The supervisor and the translator cannot make one: they do not
    /// know this crate.
    pub fn new() -> HostLayer {
        HostLayer {
            region: None,
            mapped: Vec::new(),
            writable: Vec::new(),
            code_base: None,
            code_pages: 0,
        }
    }

    /// Note that the guest has the pages at guest addresses `lo..hi`, or
    /// has them no longer, and whether it can write them. Both addresses
    /// are multiples of the page size.
    fn mark(&mut self, lo: u64, hi: u64, has: bool, writable: bool) {
        set(&mut self.mapped, lo / PAGE, hi / PAGE, has);
        set(&mut self.writable, lo / PAGE, hi / PAGE, has && writable);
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
    /// whole pages, and never executable. If it does not come about, there
    /// is no memory at the range afterwards: the gate counts on that.
    fn remap(&mut self, addr: u64, len: u64, prot: i32) -> bool {
        let Some(base) = self.region else {
            return false;
        };
        if len == 0 || addr % PAGE != 0 || len % PAGE != 0 {
            return false;
        }
        let g = addr - base;
        let has = prot != libc::PROT_NONE;
        if mmap(addr, len, prot, libc::MAP_FIXED).is_none() {
            self.nothing(addr, len);
            return false;
        }
        self.mark(g, g + len, has, has);
        true
    }

    /// A mapping over the `len` bytes at host address `addr` in the region
    /// did not come about, and what is there now is not known: make it
    /// address space without memory, and note that. If not even that can
    /// be done, `keep` does not know its own memory any more and ends.
    fn nothing(&mut self, addr: u64, len: u64) {
        let Some(base) = self.region else {
            return;
        };
        if mmap(addr, len, libc::PROT_NONE, libc::MAP_FIXED).is_none() {
            crate::outside::end(70, b"keep: the host lost memory of a sandbox; ended\n");
        }
        let g = addr - base;
        self.mark(g, g + len, false, false);
    }

    /// Note that the page of code memory at `addr` was written, for
    /// whoever wants to know where the memory went.
    fn code_page(&mut self, addr: u64) {
        let Some(base) = self.code_base else {
            return;
        };
        let pages = addr.wrapping_sub(base) / PAGE + 1;
        if pages > self.code_pages {
            OF_CODE.fetch_add(pages - self.code_pages, Ordering::SeqCst);
            self.code_pages = pages;
        }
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
        if self.code_base.is_some() {
            return None;
        }
        let addr = mmap(
            0,
            len,
            libc::PROT_READ | libc::PROT_WRITE | libc::PROT_EXEC,
            libc::MAP_JIT,
        )?;
        self.code_base = Some(addr);
        Some(addr)
    }

    fn write_page(&mut self, addr: u64, words: &[u32; 45]) {
        self.code_page(addr);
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
        self.code_page(addr);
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
        // Shared memory under a name nobody can guess, which is taken away
        // at once: nothing else can open it. A name that is taken (left
        // behind, or put in the way) is not used: another one is tried.
        let mut made = None;
        for _ in 0..8 {
            let name = format!(
                "/keep-{:x}-{:08x}{:08x}",
                unsafe { libc::getpid() },
                unsafe { libc::arc4random() },
                unsafe { libc::arc4random() }
            );
            let name = CString::new(name).ok()?;
            let flags = libc::O_RDWR | libc::O_CREAT | libc::O_EXCL;
            let fd = unsafe { libc::shm_open(name.as_ptr(), flags, 0o600) };
            if fd >= 0 {
                unsafe { libc::shm_unlink(name.as_ptr()) };
                made = Some(fd);
                break;
            }
        }
        let fd = made?;
        if unsafe { libc::ftruncate(fd, OBJECT_SIZE as i64) } != 0 {
            unsafe { libc::close(fd) };
            return None;
        }
        objects.push(Object { fd, high: 0 });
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
        let Ok(mut objects) = OBJECTS.lock() else {
            return false;
        };
        let Some(object) = usize::try_from(object)
            .ok()
            .and_then(|i| objects.get_mut(i))
        else {
            return false;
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
                object.fd,
                offset as i64,
            )
        };
        if p == libc::MAP_FAILED {
            drop(objects);
            self.nothing(addr, len);
            return false;
        }
        let high = (offset + len) / PAGE;
        if high > object.high {
            OF_OBJECTS.fetch_add(high - object.high, Ordering::SeqCst);
            object.high = high;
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
        if which == 0 {
            // The time this machine has been up and awake: the system's
            // quickest clock, and one that never goes back. The
            // supervisor asks for it at every entry into the nucleus.
            return unsafe { clock_gettime_nsec_np(libc::CLOCK_UPTIME_RAW) };
        }
        let id = libc::CLOCK_REALTIME;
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
        const EFAULT: u64 = 14;
        // The gate has checked that the range lies in the region, that
        // `name` is one name, and that `other` is one name or empty.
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
        crate::files::named(op, handle, name, other, memory, arg)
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

    fn network(&self) -> bool {
        crate::net::network()
    }

    fn loopback(&self) -> bool {
        crate::net::loopback()
    }

    fn connect(&mut self, address: [u8; 4], port: u16, kind: u64) -> u64 {
        // The gate has asked whether the tenant may connect there.
        crate::net::connect(address, port, kind)
    }

    fn account(&mut self) -> &mut Account {
        // The one account of this process, with what `keep` holds for the
        // tenant itself as it is now. See `Kept`.
        let account = unsafe { &mut *ACCOUNT.0.get() };
        account.set_rest(crate::heap::bytes().div_ceil(PAGE));
        account
    }

    fn over(&mut self) {
        over()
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
    /// What the clock `clock` says, in nanoseconds. macOS's own.
    fn clock_gettime_nsec_np(clock: libc::clockid_t) -> u64;
}
