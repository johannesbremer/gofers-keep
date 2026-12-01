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

use crate::os;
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
    THEN.store(os::steady(), Ordering::SeqCst);
    USED_THEN.store(os::processor_time(), Ordering::SeqCst);
    os::on_processor_time(EVERY, on_time_used);
}

/// The process has used processor time: keep the account, and sleep if it
/// is overdrawn. Makes only calls that may be made anywhere.
extern "C" fn on_time_used(_signal: i32) {
    let error = os::error_now();
    let share = SHARE.load(Ordering::Relaxed) as i64;
    if share == 0 {
        return;
    }
    let now = os::steady();
    let used = os::processor_time();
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
            let at = os::steady();
            if at >= until {
                THEN.store(at, Ordering::Relaxed);
                break;
            }
            os::sleep(until - at);
        }
        account = 0;
    }
    ACCOUNT.store(account, Ordering::Relaxed);
    os::set_error_now(error);
}
