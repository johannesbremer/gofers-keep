//! What reaches a tenant from outside while it runs, beside its input: the
//! terminal that its standard streams are, and the signals that are sent
//! to `keep`. Trusted, as the rest of the host layer; the gate passes its
//! two questions on to here (`Gate::terminal`, `Gate::signals`), and none
//! of this touches the tenant's memory.
//!
//! The terminal. If a container is started at a terminal, `keep` takes the
//! terminal's own handling of lines and keys away for as long as the
//! container runs: every key goes to the container as it is typed, and
//! every byte the container writes goes to the screen as it is. What a
//! terminal does with them (lines that can be edited, the interrupt key,
//! echo) is done by the container's kernel, inside the sandbox. All that
//! is left for the tenant to ask here is the terminal's size.
//!
//! Signals. A signal that asks `keep` to end, or tells it that the
//! terminal's size changed, is the tenant's to act on: it is noted here and
//! the tenant asks for it. The first signal that asks `keep` to end is
//! only passed on. The second one ends `keep` at once, whatever the tenant
//! does.

use crate::os;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicI32, AtomicU32, AtomicU64, Ordering};

/// The terminal's settings as they were before `keep` changed them.
static BEFORE: OnceLock<os::Terminal> = OnceLock::new();
/// Whether the terminal is the tenant's now, with `keep`'s settings.
static TAKEN: AtomicBool = AtomicBool::new(false);

/// The signals that came and that the tenant has not asked for yet: bit
/// `n - 1` for signal `n`.
static CAME: AtomicU64 = AtomicU64::new(0);
/// How many signals asked `keep` to end.
static ENDS: AtomicU32 = AtomicU32::new(0);
/// A pipe that gets a byte with every signal, so that a wait ends.
static WAKE: [AtomicI32; 2] = [AtomicI32::new(os::NONE), AtomicI32::new(os::NONE)];

/// If standard input and standard output are a terminal, make it the
/// tenant's: no handling of lines and keys by the host. Returns whether it
/// is. The terminal gets its settings back when `keep` ends.
pub fn take_terminal() -> bool {
    let Some(settings) = os::terminal() else {
        return false;
    };
    let before = *BEFORE.get_or_init(|| settings);
    if !before.make_raw() {
        return false;
    }
    TAKEN.store(true, Ordering::SeqCst);
    os::at_end(at_exit);
    true
}

/// A panic under the nucleus's handler ends `keep` without the calls
/// registered for its end. From now on a panic first gives the terminal
/// its settings back and takes the socket for commands away, and is then
/// reported as ever.
pub fn tidy_on_panic() {
    let report = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |panic| {
        give_back_terminal();
        crate::control::take_away();
        report(panic);
    }));
}

/// End `keep` at once with `status`, after writing `message` to standard
/// error: the terminal as it was, and the socket for commands gone. Makes
/// only calls that may be made anywhere, in a signal handler and in the
/// allocator too, and none of the calls that were registered for the end.
pub fn end(status: i32, message: &[u8]) -> ! {
    give_back_terminal();
    crate::control::take_away();
    os::end(status, message)
}

extern "C" fn at_exit() {
    give_back_terminal();
}

/// Give the terminal its settings back, if `keep` changed them. Only
/// calls that a signal handler may make.
pub fn give_back_terminal() {
    if TAKEN.swap(false, Ordering::SeqCst)
        && let Some(before) = BEFORE.get()
    {
        before.set();
    }
}

/// The size of the tenant's terminal: its rows times 65536 plus its
/// columns. 0 if the tenant has none. A terminal that does not know its
/// size counts as 24 rows of 80 columns.
pub fn terminal() -> u64 {
    if !TAKEN.load(Ordering::SeqCst) {
        return 0;
    }
    let (rows, columns) = match os::terminal_size() {
        (0, _) | (_, 0) => (24, 80),
        both => both,
    };
    (rows as u64) << 16 | columns as u64
}

/// From here on, signals are noted for the tenant.
pub fn note_signals() {
    if WAKE[0].load(Ordering::SeqCst) == os::NONE
        && let Some((read, write)) = os::pipe()
    {
        WAKE[0].store(read, Ordering::SeqCst);
        WAKE[1].store(write, Ordering::SeqCst);
    }
    os::on_signals(on_signal);
}

extern "C" fn on_signal(signal: i32) {
    // What the interrupted code finds as the error of its last call is
    // not this handler's to change.
    let error = os::error_now();
    if signal != os::SIZE_CHANGED {
        // The second one that asks `keep` to end does end it.
        if ENDS.fetch_add(1, Ordering::SeqCst) >= 1 {
            end(128 + signal, b"");
        }
    }
    CAME.fetch_or(1 << (signal - 1), Ordering::SeqCst);
    let wake = WAKE[1].load(Ordering::SeqCst);
    if wake != os::NONE {
        let _ = os::write(wake, &[0]);
    }
    os::set_error_now(error);
}

/// A descriptor that can be read when a signal has come, for whoever
/// waits for other things too. None before `note_signals`.
pub fn wake_fd() -> os::Raw {
    WAKE[0].load(Ordering::SeqCst)
}

/// The signals that came since this was last asked: bit `n - 1` for
/// signal `n`.
pub fn signals() -> u64 {
    if CAME.load(Ordering::SeqCst) == 0 {
        return 0;
    }
    // First the signals, then their bytes in the pipe. A signal that
    // comes in between has its byte taken with the others and stays
    // noted: it gets a byte again, so that a wait does not sleep on it.
    // The other way round, a byte could stay in the pipe with no signal
    // noted, and every wait would end at once.
    let came = CAME.swap(0, Ordering::SeqCst);
    let wake = WAKE[0].load(Ordering::SeqCst);
    let mut bytes = [0u8; 64];
    while wake != os::NONE && matches!(os::read(wake, &mut bytes), Ok(n) if n > 0) {}
    if CAME.load(Ordering::SeqCst) != 0 {
        let wake = WAKE[1].load(Ordering::SeqCst);
        if wake != os::NONE {
            let _ = os::write(wake, &[0]);
        }
    }
    came
}

/// Let up to `ns` nanoseconds pass. Come back earlier when a signal came,
/// and for what `what` names: with `WAIT_INPUT`, when standard input has
/// something to read or is at its end; with `WAIT_NETWORK`, when one of
/// the tenant's sockets is as the tenant last asked to wait for.
pub fn wait(ns: u64, what: u32) {
    use checker::gate::{WAIT_INPUT, WAIT_NETWORK};
    // A short while, and nothing else to look for: sleep exactly that
    // long. A signal ends the sleep, unless it comes just before, and
    // then the sleep is short.
    if what == 0 && ns < 1_000_000 {
        os::sleep(ns);
        return;
    }
    // In milliseconds: rounded down, since whoever waits looks at the
    // clock again, but up for one who waits for something else too and
    // may wait for ever. For ever if it is too long to say.
    let ms = if what != 0 {
        ns.div_ceil(1_000_000)
    } else {
        ns / 1_000_000
    };
    let ms = i32::try_from(ms).unwrap_or(-1);
    // No descriptor is not looked at.
    let input = if what & WAIT_INPUT != 0 {
        os::INPUT
    } else {
        os::NONE
    };
    let mut waited = vec![
        os::Waited::new(WAKE[0].load(Ordering::SeqCst), true, false),
        os::Waited::new(input, true, false),
    ];
    if what & WAIT_NETWORK != 0 {
        waited.extend(crate::net::waited_for());
    }
    os::wait_for(&mut waited, ms);
}
