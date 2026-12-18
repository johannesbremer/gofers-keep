//! `keep exec`: a second command in a container that runs. This side
//! connects to the container's socket (`os::control`), says what to run,
//! and then carries bytes: what it reads on its standard input to the
//! command, and what the command writes to its standard output and error.
//! With a terminal, the command has one, as the first command has.
//!
//! Runs outside the sandbox, with the user's rights. What comes back over
//! the connection is written by the container's kernel, which is not
//! trusted: it is taken as a size of at most `MOST` and bytes, the bytes
//! go to the standard streams and nowhere else, and a status is a number.
//!
//! The messages, both ways: one byte that says what it is, four bytes of
//! length, and that many bytes.

use crate::os;
use std::io::{Read, Write};

// To the container.
/// What to run: the words of the request, each followed by a zero byte.
const START: u8 = b'S';
/// Bytes of standard input. The next ones are sent when these were taken.
const INPUT: u8 = b'I';
/// Standard input is over.
const END: u8 = b'E';
/// A signal for the command: its number, one byte.
const SIGNAL: u8 = b'K';
/// The terminal's size: its rows and its columns, two bytes each.
const WINDOW: u8 = b'W';

// From the container.
/// Bytes for standard output, and for standard error.
const OUTPUT: u8 = b'O';
const ERRORS: u8 = b'R';
/// The input that was sent last was taken.
const TAKEN: u8 = b'A';
/// The command is over: its status, four bytes.
const STATUS: u8 = b'X';
/// The command did not start: a status for `keep exec`, one byte, and why.
const FAILED: u8 = b'F';

/// The most bytes a message has.
const MOST: usize = 1 << 20;
/// The most bytes of input in one message.
const PIECE: usize = 1 << 15;

fn message(kind: u8, bytes: &[u8]) -> Vec<u8> {
    let mut m = vec![kind];
    m.extend((bytes.len() as u32).to_le_bytes());
    m.extend(bytes);
    m
}

/// End `keep exec` with `status`, the terminal as it was.
fn end(status: i32) -> ! {
    crate::outside::give_back_terminal();
    crate::os::exit(status)
}

/// Run the command that `request` describes in the container with the
/// name `name`, and end with its status. `request` is options for the
/// container's kernel, `--`, and the command with its arguments.
pub fn run(name: &str, mut request: Vec<String>) -> ! {
    let mut stream = crate::control::connect(name).unwrap_or_else(|e| {
        eprintln!("keep: {e}");
        crate::os::exit(125);
    });
    // At a terminal the command gets one of that size.
    let terminal = crate::outside::take_terminal();
    if terminal {
        let size = crate::outside::terminal();
        request.splice(
            0..0,
            [
                "--terminal".into(),
                format!("{}:{}", size >> 16, size & 0xFFFF),
            ],
        );
    }
    crate::outside::note_signals();
    let mut out: Vec<u8> = Vec::new();
    let mut words = Vec::new();
    for word in &request {
        words.extend(word.as_bytes());
        words.push(0);
    }
    out.extend(message(START, &words));
    if stream.set_nonblocking(true).is_err() {
        end(125);
    }

    let socket = os::local_raw(&stream);
    let mut received: Vec<u8> = Vec::new();
    // Standard input is read while it lasts, one piece at a time: the
    // next one when the container has taken the last.
    let (mut input_open, mut input_taken) = (true, true);
    // The container takes no more: it closed its end. What it sent
    // before that, a status above all, is still to be read.
    let mut deaf = false;
    loop {
        // Signals for `keep exec` are the command's, and a new size of the
        // window is the command's terminal's.
        let came = crate::outside::signals();
        for signal in 1..=64u8 {
            if came & (1 << (signal - 1)) == 0 {
                continue;
            }
            if signal as i32 != os::SIZE_CHANGED {
                out.extend(message(SIGNAL, &[signal]));
            } else if terminal {
                let size = crate::outside::terminal();
                let (rows, columns) = ((size >> 16) as u16, size as u16);
                let mut window = rows.to_le_bytes().to_vec();
                window.extend(columns.to_le_bytes());
                out.extend(message(WINDOW, &window));
            }
        }
        let input = if input_open && input_taken && out.is_empty() {
            os::INPUT
        } else {
            os::NONE
        };
        let mut waited = [
            os::Waited::new(socket, true, !out.is_empty()),
            os::Waited::new(input, true, false),
            os::Waited::new(crate::outside::wake_fd(), true, false),
        ];
        if !os::wait_for(&mut waited, -1) {
            // A signal: look again.
            continue;
        }
        // To the container, as much as it takes now.
        if waited[0].is_writable && !out.is_empty() {
            match stream.write(&out) {
                Ok(n) => {
                    out.drain(..n);
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {}
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
                Err(_) => deaf = true,
            }
        }
        if deaf {
            out.clear();
            input_open = false;
        }
        // From standard input.
        if waited[1].is_readable || waited[1].is_over {
            let mut piece = vec![0u8; PIECE];
            match os::read(os::INPUT, &mut piece) {
                Ok(n) if n > 0 => {
                    out.extend(message(INPUT, &piece[..n]));
                    input_taken = false;
                }
                Err(os::INTERRUPTED) => {}
                _ => {
                    out.extend(message(END, &[]));
                    input_open = false;
                }
            }
        }
        // From the container.
        if waited[0].is_readable || waited[0].is_over {
            let mut piece = vec![0u8; 1 << 16];
            match stream.read(&mut piece) {
                Ok(0) => gone(),
                Ok(n) => received.extend(&piece[..n]),
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {}
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
                Err(_) => gone(),
            }
            while received.len() >= 5 {
                let length =
                    u32::from_le_bytes([received[1], received[2], received[3], received[4]])
                        as usize;
                if length > MOST {
                    eprintln!("keep: the container sent what is no answer; ended");
                    end(125);
                }
                if received.len() < 5 + length {
                    break;
                }
                let (kind, bytes) = (received[0], &received[5..5 + length]);
                match kind {
                    OUTPUT => write_all(os::OUTPUT, bytes),
                    ERRORS => write_all(os::ERRORS, bytes),
                    TAKEN => input_taken = true,
                    STATUS if length == 4 => {
                        end(i32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]) & 0xFF)
                    }
                    FAILED if length >= 1 => {
                        crate::outside::give_back_terminal();
                        eprintln!("keep: {}", String::from_utf8_lossy(&bytes[1..]));
                        end(bytes[0] as i32);
                    }
                    _ => {}
                }
                received.drain(..5 + length);
            }
        }
    }
}

/// Ask the container with the name `name` to send its first process the
/// signal with Linux's number `number`, or, for 0, the signal by which its
/// image asks to be stopped. The container's kernel does that, or does
/// not: it is not trusted, and its answer says only that it heard.
pub fn signal(name: &str, number: u8) -> Result<(), String> {
    let mut stream = crate::control::connect(name)?;
    let unheard = || format!("the container {name} does not answer");
    stream
        .write_all(&message(SIGNAL, &[number]))
        .map_err(|_| unheard())?;
    // Two seconds for an answer of nine bytes.
    let socket = os::local_raw(&stream);
    let until = os::steady() + 2_000_000_000;
    let mut answer: Vec<u8> = Vec::new();
    while answer.len() < 9 {
        let left = until.saturating_sub(os::steady()) / 1_000_000;
        if left == 0 {
            return Err(unheard());
        }
        let mut waited = [os::Waited::new(socket, true, false)];
        os::wait_for(&mut waited, left as i32);
        if !waited[0].is_readable && !waited[0].is_over {
            continue;
        }
        let mut piece = [0u8; 9];
        match stream.read(&mut piece) {
            Ok(0) => return Err(unheard()),
            Ok(n) => answer.extend(&piece[..n]),
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {}
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            Err(_) => return Err(unheard()),
        }
    }
    if answer[0] == STATUS {
        Ok(())
    } else {
        Err(unheard())
    }
}

/// The connection ended without a status: the container is over, and the
/// command with it.
fn gone() -> ! {
    crate::outside::give_back_terminal();
    eprintln!("keep: the container ended");
    end(137)
}

/// Write all of `bytes` to the descriptor `fd`, which may take its time.
/// If nobody reads there any more, the bytes are dropped.
pub(crate) fn write_all(fd: os::Raw, mut bytes: &[u8]) {
    while !bytes.is_empty() {
        match os::write(fd, bytes) {
            Ok(n) if n > 0 => bytes = &bytes[n..],
            Err(os::INTERRUPTED) => {}
            // A descriptor that does not wait: wait for it here.
            Err(os::WOULD_WAIT) => {
                os::wait_for(&mut [os::Waited::new(fd, false, true)], -1);
            }
            _ => return,
        }
    }
}
