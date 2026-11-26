//! How much of a processor a tenant gets. Trusted, as the rest of the host
//! layer, and none of it touches the tenant's memory. (How much memory a
//! tenant gets is counted where memory is given: `host.rs`.)
//!
//! A tenant runs on one thread of the host, so it never has more than one
//! processor. With a share below that, `keep` keeps an account: it earns
//! its share of the time that passes, up to a tenth of a second's worth,
//! and spends what the process uses of the processor. When it has spent
//! more than it earned, it sleeps until the debt is paid.
//!
//! Nothing that runs in the sandboxes or for them is asked to help: the
//! account is kept in the handler of a timer of the system that runs on
//! the processor time the process uses, whatever code uses it. A tenant
//! that never comes back to the nucleus, or keeps the supervisor busy for
//! long, sleeps like any other.

use std::sync::atomic::{AtomicI64, AtomicU32, AtomicU64, Ordering};

/// The most that can be saved up: a share of this much time, in
/// nanoseconds.
const PERIOD: i64 = 100_000_000;
/// The account is looked at each time this much processor time was used,
/// in microseconds.
const EVERY: i32 = 10_000;

/// The share, in thousandths of a processor. 0: no limit.
static SHARE: AtomicU32 = AtomicU32::new(0);
/// What is on the account, in nanoseconds of processor time.
static ACCOUNT: AtomicI64 = AtomicI64::new(0);
/// When the account was last looked at, and how much processor time the
/// process had used by then.
static THEN: AtomicU64 = AtomicU64::new(0);
static USED_THEN: AtomicU64 = AtomicU64::new(0);

fn clock(which: libc::clockid_t) -> u64 {
    let mut t = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    unsafe { libc::clock_gettime(which, &mut t) };
    t.tv_sec as u64 * 1_000_000_000 + t.tv_nsec as u64
}

/// From now on the tenant gets `thousandths` thousandths of a processor,
/// and one thousandth at least. A whole one or more is all it can use
/// anyway: no limit.
pub fn set_processors(thousandths: u32) {
    if thousandths >= 1000 {
        return;
    }
    let share = thousandths.max(1);
    SHARE.store(share, Ordering::SeqCst);
    ACCOUNT.store(PERIOD / 1000 * share as i64, Ordering::SeqCst);
    THEN.store(clock(libc::CLOCK_MONOTONIC), Ordering::SeqCst);
    USED_THEN.store(clock(libc::CLOCK_PROCESS_CPUTIME_ID), Ordering::SeqCst);
    unsafe {
        let mut action: libc::sigaction = core::mem::zeroed();
        action.sa_sigaction = on_time_used as extern "C" fn(i32) as usize;
        // A call of the system that the signal interrupts starts again.
        action.sa_flags = libc::SA_RESTART;
        libc::sigemptyset(&mut action.sa_mask);
        libc::sigaction(libc::SIGPROF, &action, core::ptr::null_mut());
        let every = libc::timeval {
            tv_sec: 0,
            tv_usec: EVERY,
        };
        let timer = libc::itimerval {
            it_interval: every,
            it_value: every,
        };
        libc::setitimer(libc::ITIMER_PROF, &timer, core::ptr::null_mut());
    }
}

/// The process has used processor time: keep the account, and sleep if it
/// is overdrawn. Makes only calls that a signal handler may make.
extern "C" fn on_time_used(_signal: i32) {
    let error = unsafe { *libc::__error() };
    let share = SHARE.load(Ordering::Relaxed) as i64;
    if share == 0 {
        return;
    }
    let now = clock(libc::CLOCK_MONOTONIC);
    let used = clock(libc::CLOCK_PROCESS_CPUTIME_ID);
    let passed = now.saturating_sub(THEN.swap(now, Ordering::Relaxed)) as i64;
    let spent = used.saturating_sub(USED_THEN.swap(used, Ordering::Relaxed)) as i64;
    let most = PERIOD / 1000 * share;
    let earned = (passed / 1000).saturating_mul(share);
    let mut account = ACCOUNT
        .load(Ordering::Relaxed)
        .saturating_add(earned)
        .min(most)
        - spent;
    if account < 0 {
        // The time in which the share earns what is owed. A signal ends
        // a sleep early: sleep on.
        let until = now + (-account / share).saturating_mul(1000) as u64;
        loop {
            let at = clock(libc::CLOCK_MONOTONIC);
            if at >= until {
                THEN.store(at, Ordering::Relaxed);
                break;
            }
            let left = until - at;
            let rest = libc::timespec {
                tv_sec: (left / 1_000_000_000) as libc::time_t,
                tv_nsec: (left % 1_000_000_000) as libc::c_long,
            };
            unsafe { libc::nanosleep(&rest, core::ptr::null_mut()) };
        }
        account = 0;
    }
    ACCOUNT.store(account, Ordering::Relaxed);
    unsafe { *libc::__error() = error };
}
