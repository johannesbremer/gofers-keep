//! How much of a processor a tenant gets. Trusted, as the rest of the host
//! layer, and none of it touches the tenant's memory. (How much memory a
//! tenant gets is counted where memory is given: `host.rs`.)
//!
//! A tenant runs on one thread of the host, so it never has more than one
//! processor. With a share below that, time is cut into periods: when
//! `keep` has used its share of a period's processor time, it sleeps until
//! the period is over. `keep` looks at the clock every few entries into
//! the nucleus, and sandboxed code enters the nucleus at every branch, so
//! it does not run on for long.

use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};

/// A period, in nanoseconds.
const PERIOD: u64 = 100_000_000;
/// Every so many entries into the nucleus the clocks are read.
const EVERY: u32 = 64;

/// The share, in thousandths of a processor. 0: no limit.
static SHARE: AtomicU32 = AtomicU32::new(0);
static ENTRIES: AtomicU32 = AtomicU32::new(0);
/// When the period began, and how much processor time was used by then.
static BEGAN: AtomicU64 = AtomicU64::new(0);
static USED_THEN: AtomicU64 = AtomicU64::new(0);

/// From now on the tenant gets `thousandths` thousandths of a processor.
/// A whole one or more is all it can use anyway: no limit.
pub fn set_processors(thousandths: u32) {
    SHARE.store(
        if thousandths >= 1000 { 0 } else { thousandths },
        Ordering::SeqCst,
    );
}

fn clock(which: libc::clockid_t) -> u64 {
    let mut t = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    unsafe { libc::clock_gettime(which, &mut t) };
    t.tv_sec as u64 * 1_000_000_000 + t.tv_nsec as u64
}

/// Called at every entry into the nucleus: sleep if the share of this
/// period is used up.
pub fn tick() {
    let share = SHARE.load(Ordering::Relaxed);
    if share == 0 || ENTRIES.fetch_add(1, Ordering::Relaxed) % EVERY != 0 {
        return;
    }
    let now = clock(libc::CLOCK_MONOTONIC);
    let used = clock(libc::CLOCK_PROCESS_CPUTIME_ID);
    let began = BEGAN.load(Ordering::Relaxed);
    let mut next = now;
    if now.wrapping_sub(began) < PERIOD {
        if used.wrapping_sub(USED_THEN.load(Ordering::Relaxed)) < PERIOD / 1000 * share as u64 {
            return;
        }
        // Until the period is over. A signal ends a sleep early: sleep on.
        let end = began + PERIOD;
        loop {
            next = clock(libc::CLOCK_MONOTONIC);
            if next >= end {
                break;
            }
            let left = libc::timespec {
                tv_sec: 0,
                tv_nsec: (end - next) as libc::c_long,
            };
            unsafe { libc::nanosleep(&left, core::ptr::null_mut()) };
        }
    }
    BEGAN.store(next, Ordering::Relaxed);
    USED_THEN.store(clock(libc::CLOCK_PROCESS_CPUTIME_ID), Ordering::Relaxed);
}
