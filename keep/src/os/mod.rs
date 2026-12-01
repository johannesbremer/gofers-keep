//! The operating system, as far as `keep` asks it for anything.
//!
//! This is the line between `keep` and the system it runs on. Everything
//! that names the system (its C library, its descriptors, its signals) is
//! behind this module, in one file for each system; nothing else in `keep`
//! does. So what a second system needs is another such file, with the
//! same functions.
//!
//! What is here is trusted, as the rest of the host layer, and assumed to
//! do what the comments say: the proofs' assumptions about the host layer
//! (`HostOk`, `SetupOk`) are assumptions about these calls and the little
//! that `host.rs` does around them. It decides nothing: which memory, which
//! name, which address is the gate's to say, and the gate has checked.
//!
//! macOS on Apple Silicon is the one system so far.

#[cfg(target_os = "macos")]
mod macos;
#[cfg(target_os = "macos")]
pub use macos::*;

/// The way in for a second command (`keep exec`). All of it is the
/// system's: where such a socket lies, who gets to it, and how a name is
/// held for as long as a container lives.
#[cfg(target_os = "macos")]
#[path = "macos_control.rs"]
pub mod control;

#[cfg(not(target_os = "macos"))]
compile_error!(
    "keep runs on macOS on Apple Silicon only so far: a system needs its own keep/src/os/ file"
);
