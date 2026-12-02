//! The operating system, as far as `keep` asks it for anything.
//!
//! This is the line between `keep` and the system it runs on. Everything
//! that names the system (its C library, its descriptors, its signals) is
//! behind this module; nothing else in `keep` does. So what another system
//! needs is a file here, with the same functions.
//!
//! What is here is trusted, as the rest of the host layer, and assumed to
//! do what the comments say: the proofs' assumptions about the host layer
//! (`HostOk`, `SetupOk`) are assumptions about these calls and the little
//! that `host.rs` does around them. It decides nothing: which memory, which
//! name, which address is the gate's to say, and the gate has checked.
//!
//! Three systems, all on arm64. macOS and Linux: what they do in the same
//! way, as POSIX says it, is in `unix.rs`; what each does in its own way
//! (memory for code, memory without a name, the clock, what a fault hands
//! to its handler, a few numbers) is in `macos.rs` and `linux.rs`.
//! Windows shares none of that and is in `windows.rs`, which does not do
//! everything yet: no files, no terminal, no signals.
//!
//! In this file is what no system does in a way of its own: the few types
//! that the calls take and give.

#[cfg(any(target_os = "macos", target_os = "linux"))]
mod unix;
#[cfg(any(target_os = "macos", target_os = "linux"))]
pub use unix::*;

#[cfg(target_os = "macos")]
mod macos;
#[cfg(target_os = "macos")]
use macos as system;

#[cfg(target_os = "linux")]
mod linux;
#[cfg(target_os = "linux")]
use linux as system;

#[cfg(any(target_os = "macos", target_os = "linux"))]
pub(crate) use system::load_x16;
#[cfg(any(target_os = "macos", target_os = "linux"))]
pub use system::{
    REMOVING_A_DIRECTORY, code_written, linux_error, mark, more_descriptors, random, reserve,
    reserve_code, uptime, write_code,
};

#[cfg(target_os = "windows")]
mod windows;
#[cfg(target_os = "windows")]
pub(crate) use windows::load_x16;
#[cfg(target_os = "windows")]
pub use windows::*;

/// The way in for a second command (`keep exec`). All of it is the
/// system's: where such a socket lies, who gets to it, and how a name is
/// held for as long as a container lives.
#[cfg(any(target_os = "macos", target_os = "linux"))]
#[path = "unix_control.rs"]
pub mod control;
#[cfg(target_os = "windows")]
#[path = "windows_control.rs"]
pub mod control;

#[cfg(not(any(target_os = "macos", target_os = "linux", target_os = "windows")))]
compile_error!(
    "keep runs on macOS, Linux and Windows only so far: a system needs its own keep/src/os/ file"
);

/* Memory */

/// What can be done with memory of a region.
#[derive(Clone, Copy, PartialEq)]
#[allow(dead_code)]
pub enum Access {
    /// Nothing: every access faults.
    None,
    Read,
    ReadWrite,
}

/* Code that was written */

/// Code that a thread wrote and that the CPU is not made to see yet: the
/// ranges of byte addresses. The system's `write_code` adds to it, its
/// `code_written` empties it.
pub(crate) struct Written {
    ranges: [(u64, u64); WRITTEN_RANGES],
    count: usize,
}

/// How many ranges of written code are noted before they are flushed. A
/// translated block is one range; the jumps of earlier blocks that are
/// pointed at it are one each.
const WRITTEN_RANGES: usize = 64;

impl Written {
    pub(crate) const fn new() -> Written {
        Written {
            ranges: [(0, 0); WRITTEN_RANGES],
            count: 0,
        }
    }

    /// Note that the bytes from `addr` up to `end` were written. Returns
    /// whether there is no room for another range: then the ranges have
    /// to be taken before the next is noted.
    pub(crate) fn note(&mut self, addr: u64, end: u64) -> bool {
        match self.count.checked_sub(1).map(|i| &mut self.ranges[i]) {
            // Most writes continue the one before.
            Some(last) if last.1 == addr => last.1 = end,
            _ => {
                self.ranges[self.count] = (addr, end);
                self.count += 1;
            }
        }
        self.count == WRITTEN_RANGES
    }

    /// Call `each` with the start and the end of every range that was
    /// noted, and forget them.
    pub(crate) fn take(&mut self, mut each: impl FnMut(u64, u64)) {
        for &(lo, hi) in &self.ranges[..self.count] {
            each(lo, hi);
        }
        self.count = 0;
    }
}

/* Descriptors */

/// A descriptor of the system: an open file, socket or pipe. The rest of
/// `keep` passes these around and asks nothing of them.
pub type Raw = i32;

/// No descriptor.
pub const NONE: Raw = -1;

/// Standard input, standard output and standard error.
pub const INPUT: Raw = 0;
pub const OUTPUT: Raw = 1;
pub const ERRORS: Raw = 2;

/// What is waited for on a descriptor, and what is the case.
#[derive(Clone, Copy)]
pub struct Waited {
    /// The descriptor. [`NONE`] is not looked at.
    pub raw: Raw,
    /// Wait until there is something to read, or the other end is gone.
    pub readable: bool,
    /// Wait until something can be written.
    pub writable: bool,
    /// Written by [`wait_for`]: there is something to read.
    pub is_readable: bool,
    /// Written by [`wait_for`]: something can be written.
    pub is_writable: bool,
    /// Written by [`wait_for`]: the other end is gone, or the descriptor
    /// is in error or is none.
    pub is_over: bool,
}

impl Waited {
    /// Wait for `raw` to be readable (`readable`) or writable.
    pub fn new(raw: Raw, readable: bool, writable: bool) -> Waited {
        Waited {
            raw,
            readable,
            writable,
            is_readable: false,
            is_writable: false,
            is_over: false,
        }
    }
}

/* Files */

/// What something in a directory is.
pub const FILE: u64 = 1;
pub const DIRECTORY: u64 = 2;
#[cfg_attr(windows, allow(dead_code))]
pub const LINK: u64 = 3;

/// How to open something.
#[cfg_attr(windows, allow(dead_code))]
pub struct How {
    /// A directory, not a file.
    pub directory: bool,
    /// To write as well as to read.
    pub write: bool,
    /// Make the file if it is not there.
    pub create: bool,
    /// With `create`, fail if it is there.
    pub exclusive: bool,
    /// The permission bits of what is made.
    pub mode: u32,
}
