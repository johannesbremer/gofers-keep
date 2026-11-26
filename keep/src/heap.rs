//! The memory of `keep` itself, counted.
//!
//! The supervisor and the translator run in this process, outside the
//! sandboxes. They are safe Rust without the standard library, so all
//! they can do is ask the gate; but they keep what they know of a tenant
//! in memory of this process, and a tenant decides how much that is: a
//! thread it starts, a descriptor it opens, a block of code it has
//! translated, each is a little memory here. So that a limit on a
//! tenant's memory is one on this too, every byte `keep` takes from the
//! system for itself is counted, and `host.rs` adds the count to what the
//! tenant has.
//!
//! Trusted: it stands between all of `keep` and the system's allocator.
//! It counts, and when `keep` has taken more than the tenant may have, it
//! ends `keep` (`host::heap_grew`).

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicU64, Ordering};

/// How many bytes `keep` has from the system's allocator now.
static BYTES: AtomicU64 = AtomicU64::new(0);

/// How many bytes `keep` has from the system's allocator now.
pub fn bytes() -> u64 {
    BYTES.load(Ordering::Relaxed)
}

/// The system's allocator, with a count of what it has given.
pub struct Counted;

unsafe impl GlobalAlloc for Counted {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let p = unsafe { System.alloc(layout) };
        if !p.is_null() {
            BYTES.fetch_add(layout.size() as u64, Ordering::Relaxed);
            crate::host::heap_grew();
        }
        p
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let p = unsafe { System.alloc_zeroed(layout) };
        if !p.is_null() {
            BYTES.fetch_add(layout.size() as u64, Ordering::Relaxed);
            crate::host::heap_grew();
        }
        p
    }

    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        unsafe { System.dealloc(p, layout) };
        BYTES.fetch_sub(layout.size() as u64, Ordering::Relaxed);
    }

    unsafe fn realloc(&self, p: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        let q = unsafe { System.realloc(p, layout, size) };
        if !q.is_null() {
            BYTES.fetch_add(size as u64, Ordering::Relaxed);
            BYTES.fetch_sub(layout.size() as u64, Ordering::Relaxed);
            if size > layout.size() {
                crate::host::heap_grew();
            }
        }
        q
    }
}
