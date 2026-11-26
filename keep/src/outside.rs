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

use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicI32, AtomicU32, AtomicU64, Ordering};

/// The terminal's settings as they were before `keep` changed them.
static BEFORE: OnceLock<libc::termios> = OnceLock::new();
/// Whether the terminal is the tenant's now, with `keep`'s settings.
static TAKEN: AtomicBool = AtomicBool::new(false);

/// The signals that came and that the tenant has not asked for yet: bit
/// `n - 1` for signal `n`.
static CAME: AtomicU64 = AtomicU64::new(0);
/// How many signals asked `keep` to end.
static ENDS: AtomicU32 = AtomicU32::new(0);
/// Whether the second of them is left to `keep`'s handler, which says
/// what the tenant's threads were doing before it ends `keep`.
static REPORT: AtomicBool = AtomicBool::new(false);
/// A pipe that gets a byte with every signal, so that a wait ends.
static WAKE: [AtomicI32; 2] = [AtomicI32::new(-1), AtomicI32::new(-1)];

/// The signals that are passed on. Their numbers are the same on macOS
/// and on Linux: hang-up, interrupt, quit, terminate, and a change of the
/// terminal's size.
const PASSED_ON: [i32; 5] = [
    libc::SIGHUP,
    libc::SIGINT,
    libc::SIGQUIT,
    libc::SIGTERM,
    libc::SIGWINCH,
];

/// If standard input and standard output are a terminal, make it the
/// tenant's: no handling of lines and keys by the host. Returns whether it
/// is. The terminal gets its settings back when `keep` ends.
pub fn take_terminal() -> bool {
    unsafe {
        if libc::isatty(0) != 1 || libc::isatty(1) != 1 {
            return false;
        }
        let mut settings: libc::termios = core::mem::zeroed();
        if libc::tcgetattr(0, &mut settings) != 0 {
            return false;
        }
        let before = *BEFORE.get_or_init(|| settings);
        let mut raw = before;
        libc::cfmakeraw(&mut raw);
        if libc::tcsetattr(0, libc::TCSANOW, &raw) != 0 {
            return false;
        }
        TAKEN.store(true, Ordering::SeqCst);
        libc::atexit(at_exit);
    }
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
    unsafe {
        libc::write(2, message.as_ptr().cast(), message.len());
        libc::_exit(status)
    }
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
        unsafe { libc::tcsetattr(0, libc::TCSANOW, before) };
    }
}

/// The size of the tenant's terminal: its rows times 65536 plus its
/// columns. 0 if the tenant has none. A terminal that does not know its
/// size counts as 24 rows of 80 columns.
pub fn terminal() -> u64 {
    if !TAKEN.load(Ordering::SeqCst) {
        return 0;
    }
    let mut size: libc::winsize = unsafe { core::mem::zeroed() };
    unsafe { libc::ioctl(0, libc::TIOCGWINSZ, &mut size) };
    let (rows, columns) = match (size.ws_row, size.ws_col) {
        (0, _) | (_, 0) => (24, 80),
        both => both,
    };
    (rows as u64) << 16 | columns as u64
}

/// From here on, signals are noted for the tenant. With `report`, the
/// second signal that asks `keep` to end is left to `keep`'s handler; the
/// third ends `keep` at once.
pub fn note_signals(report: bool) {
    REPORT.store(report, Ordering::SeqCst);
    unsafe {
        let mut ends = [0i32; 2];
        if WAKE[0].load(Ordering::SeqCst) < 0 && libc::pipe(ends.as_mut_ptr()) == 0 {
            for (i, fd) in ends.iter().enumerate() {
                libc::fcntl(*fd, libc::F_SETFL, libc::O_NONBLOCK);
                libc::fcntl(*fd, libc::F_SETFD, libc::FD_CLOEXEC);
                WAKE[i].store(*fd, Ordering::SeqCst);
            }
        }
        let mut action: libc::sigaction = core::mem::zeroed();
        action.sa_sigaction = on_signal as extern "C" fn(i32) as usize;
        libc::sigemptyset(&mut action.sa_mask);
        for signal in PASSED_ON {
            libc::sigaction(signal, &action, core::ptr::null_mut());
        }
    }
}

extern "C" fn on_signal(signal: i32) {
    // What the interrupted code finds as the error of its last call is
    // not this handler's to change.
    let error = unsafe { *libc::__error() };
    if signal != libc::SIGWINCH {
        let before = ENDS.fetch_add(1, Ordering::SeqCst);
        if before == 1 && REPORT.load(Ordering::SeqCst) {
            crate::ASKED_TO_STOP.store(true, Ordering::SeqCst);
        } else if before >= 1 {
            end(128 + signal, b"");
        }
    }
    CAME.fetch_or(1 << (signal - 1), Ordering::SeqCst);
    let wake = WAKE[1].load(Ordering::SeqCst);
    if wake >= 0 {
        unsafe { libc::write(wake, [0u8].as_ptr().cast(), 1) };
    }
    unsafe { *libc::__error() = error };
}

/// A descriptor that can be read when a signal has come, for whoever
/// waits for other things too. -1 before `note_signals`.
pub fn wake_fd() -> i32 {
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
    while wake >= 0 && unsafe { libc::read(wake, bytes.as_mut_ptr().cast(), bytes.len()) } > 0 {}
    if CAME.load(Ordering::SeqCst) != 0 {
        let wake = WAKE[1].load(Ordering::SeqCst);
        if wake >= 0 {
            unsafe { libc::write(wake, [0u8].as_ptr().cast(), 1) };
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
        let t = libc::timespec {
            tv_sec: 0,
            tv_nsec: ns as libc::c_long,
        };
        unsafe { libc::nanosleep(&t, core::ptr::null_mut()) };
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
    // A descriptor below 0 is not looked at.
    let mut fds = vec![
        libc::pollfd {
            fd: WAKE[0].load(Ordering::SeqCst),
            events: libc::POLLIN,
            revents: 0,
        },
        libc::pollfd {
            fd: if what & WAIT_INPUT != 0 { 0 } else { -1 },
            events: libc::POLLIN,
            revents: 0,
        },
    ];
    if what & WAIT_NETWORK != 0 {
        fds.extend(crate::net::waited_for());
    }
    unsafe { libc::poll(fds.as_mut_ptr(), fds.len() as libc::nfds_t, ms) };
}
