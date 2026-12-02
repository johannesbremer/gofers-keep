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
//! Two systems so far, both on arm64: macOS and Linux. What they do in the
//! same way, as POSIX says it, is in `unix.rs`; what each does in its own
//! way (memory for code, memory without a name, the clock, what a fault
//! hands to its handler, a few numbers) is in `macos.rs` and `linux.rs`.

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

/// The way in for a second command (`keep exec`). All of it is the
/// system's: where such a socket lies, who gets to it, and how a name is
/// held for as long as a container lives.
#[cfg(any(target_os = "macos", target_os = "linux"))]
#[path = "unix_control.rs"]
pub mod control;

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
compile_error!(
    "keep runs on macOS and on Linux only so far: a system needs its own keep/src/os/ file"
);
