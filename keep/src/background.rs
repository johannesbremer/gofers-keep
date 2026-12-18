//! Containers in the background, and what is done to a container from
//! outside: `keep run --detach`, `keep logs`, `keep stop`, `keep kill` and
//! `keep rm`.
//!
//! Runs outside the sandbox, with the user's rights, in a `keep` of its
//! own that has no container, and touches no memory of a tenant. A
//! container in the background is a `keep run` like any other, started by
//! this one as a process that goes on without it: with no terminal, no
//! standard input, and a file of the user's as its standard output and
//! error.
//!
//! To stop a container, it is asked first: its kernel gets a signal for
//! its first process over the connection a second command comes in on
//! (`exec::signal`). The kernel is not trusted, and what it does with the
//! request is its own affair. So a container that is still there when
//! its time is up is ended from outside: the system ends its `keep`
//! (`control::end`), and nothing is asked of the container for that.

use crate::{control, exec, os};
use std::time::Duration;

/// Linux's number of the signal that ends a process whatever it does.
const KILL: u8 = 9;

/// How long a container that was told to end has for it: its kernel ends
/// the other processes and sends what they wrote last.
const TO_END: u64 = 6000;

/// Linux's number for a signal that is given as Docker takes it: a
/// number, or a name with or without `SIG` (`TERM`, `SIGQUIT`, `usr1`).
pub fn signal_number(text: &str) -> Option<u8> {
    if let Ok(number) = text.parse::<u8>() {
        return (1..=64).contains(&number).then_some(number);
    }
    let name = text.to_ascii_uppercase();
    let name = name.strip_prefix("SIG").unwrap_or(&name);
    [
        ("HUP", 1),
        ("INT", 2),
        ("QUIT", 3),
        ("ABRT", 6),
        ("KILL", 9),
        ("USR1", 10),
        ("USR2", 12),
        ("ALRM", 14),
        ("TERM", 15),
        ("CONT", 18),
        ("STOP", 19),
        ("WINCH", 28),
    ]
    .into_iter()
    .find(|(known, _)| *known == name)
    .map(|(_, number)| number)
}

/// Start `keep run` with the arguments `words` in the background, as the
/// container with the name `name`, or with a new name. Writes the name
/// and ends when the container runs; if it does not start, writes what
/// it said and ends with its status.
pub fn start(name: Option<String>, words: Vec<String>) -> ! {
    let fail = |e: String| -> ! {
        eprintln!("keep: {e}");
        os::exit(125)
    };
    let name = name.unwrap_or_else(|| {
        let now = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos() as u32);
        format!("{:08x}", now ^ std::process::id().rotate_left(16))
    });
    match control::runs(&name) {
        Ok(false) => {}
        Ok(true) => fail(format!("a container with the name {name} is running")),
        Err(e) => fail(e),
    }
    let log = control::new_log(&name).unwrap_or_else(|e| fail(e));
    let program = std::env::current_exe().unwrap_or_else(|e| fail(format!("keep itself: {e}")));
    let mut all = vec!["run".to_string(), "--name".into(), name.clone()];
    all.extend(words);
    let mut child = os::background(&program, &all, log)
        .unwrap_or_else(|e| fail(format!("{}: {e}", program.display())));
    loop {
        // A container that runs holds its name. One that is over already
        // and ended well did run.
        let over = child.try_wait().ok().flatten();
        if control::runs(&name) == Ok(true) || over.is_some_and(|status| status.success()) {
            println!("{name}");
            os::exit(0);
        }
        if let Some(status) = over {
            // It did not start. What it said is for whoever started it.
            if let Ok(mut said) = control::log(&name) {
                let mut bytes = Vec::new();
                let _ = std::io::Read::read_to_end(&mut said, &mut bytes);
                exec::write_all(os::ERRORS, &bytes);
            }
            let _ = control::remove_log(&name);
            os::exit(status.code().unwrap_or(125));
        }
        std::thread::sleep(Duration::from_millis(10));
    }
}

/// Write what the container with the name `name` wrote in the background
/// to standard output, and, with `follow`, what it goes on to write, until
/// it is over.
pub fn logs(name: &str, follow: bool) -> ! {
    let mut log = control::log(name).unwrap_or_else(|_| {
        eprintln!("keep: no container with the name {name} wrote anything in the background");
        os::exit(1)
    });
    let mut piece = vec![0u8; 1 << 16];
    loop {
        // Asked before the file is read to its end: what a container
        // wrote last is read after it is over.
        let runs = follow && control::runs(name) == Ok(true);
        loop {
            match std::io::Read::read(&mut log, &mut piece) {
                Ok(n) if n > 0 => exec::write_all(os::OUTPUT, &piece[..n]),
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
                _ => break,
            }
        }
        if !runs {
            os::exit(0);
        }
        std::thread::sleep(Duration::from_millis(100));
    }
}

/// Wait until the container with the name `name` is over, for `ms`
/// milliseconds at most. Returns whether it is.
fn over_within(name: &str, ms: u64) -> Result<bool, String> {
    let until = os::steady() + ms * 1_000_000;
    loop {
        if !control::runs(name)? {
            return Ok(true);
        }
        if os::steady() >= until {
            return Ok(false);
        }
        std::thread::sleep(Duration::from_millis(20));
    }
}

fn running(name: &str) -> Result<(), String> {
    if control::runs(name)? {
        Ok(())
    } else {
        Err(format!("no container with the name {name} is running"))
    }
}

/// End the container now: its kernel is asked to end its first process,
/// which ends the container, and a container that is still there after
/// that is ended from outside.
fn end(name: &str) -> Result<(), String> {
    if exec::signal(name, KILL).is_ok() && over_within(name, TO_END)? {
        return Ok(());
    }
    control::end(name)
}

/// Stop the container with the name `name`: its first process gets the
/// signal by which its image asks to be stopped, and `seconds` seconds to
/// end. Then the container is ended.
pub fn stop(name: &str, seconds: u64) -> Result<(), String> {
    running(name)?;
    if exec::signal(name, 0).is_ok() && over_within(name, seconds.saturating_mul(1000))? {
        return Ok(());
    }
    end(name)
}

/// Send the first process of the container with the name `name` the
/// signal with Linux's number `signal`. The one that ends a process
/// whatever it does ends the container, whatever the container does.
pub fn kill(name: &str, signal: u8) -> Result<(), String> {
    running(name)?;
    if signal == KILL {
        end(name)
    } else {
        exec::signal(name, signal)
    }
}

/// Take away what is left of the container with the name `name` when it
/// is over: what it wrote in the background. One that runs is ended
/// first, with `force`, and is refused without.
pub fn remove(name: &str, force: bool) -> Result<(), String> {
    let runs = control::runs(name)?;
    if runs && !force {
        return Err(format!(
            "the container {name} is running: stop it first, or give --force"
        ));
    }
    if runs {
        end(name)?;
    }
    if !control::remove_log(name)? && !runs && !force {
        return Err(format!(
            "nothing is left of a container with the name {name}"
        ));
    }
    Ok(())
}
