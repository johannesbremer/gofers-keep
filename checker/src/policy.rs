//! What a tenant may name, and where it may connect.
//!
//! The host layer makes the host's system calls for a tenant. Two things
//! are decisions and not calls: whether some bytes are one name of a
//! file, and whether an address is one a tenant may connect to. They are
//! here, in the proven crate, so that what they let through is a theorem
//! and not a reading of the code (`refinement/CheckerProof/Policy.lean`).
//! The gate asks them before it hands a name or an address to the host
//! layer (`Gate::named`, `Gate::connect`), and that it does is a theorem
//! too (`named_asks`, `connect_asks`).

/// `..namedfork`, in small letters.
const FORK: [u8; 11] = [
    b'.', b'.', b'n', b'a', b'm', b'e', b'd', b'f', b'o', b'r', b'k',
];

/// The letter `b` as a small letter; any other byte as it is.
fn small(b: u8) -> u8 {
    if b >= b'A' && b <= b'Z' { b + 32 } else { b }
}

/// Is `name`, which is 11 bytes long, `..namedfork` from its byte `i` on,
/// in small or capital letters?
fn fork_from(name: &[u8], mut i: usize) -> bool {
    while i < 11 {
        if small(name[i]) != FORK[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Is there neither a `/` nor a zero byte in `name` from its byte `i` on?
fn plain(name: &[u8], mut i: usize) -> bool {
    while i < name.len() {
        if name[i] == b'/' || name[i] == 0 {
            return false;
        }
        i += 1;
    }
    true
}

/// Is `name` the name `.`?
fn is_dot(name: &[u8]) -> bool {
    name.len() == 1 && name[0] == b'.'
}

/// Is `name` the name `..`?
fn is_dots(name: &[u8]) -> bool {
    name.len() == 2 && name[0] == b'.' && name[1] == b'.'
}

/// Is `name` the name `..namedfork`, in small or capital letters?
fn is_fork(name: &[u8]) -> bool {
    name.len() == 11 && fork_from(name, 0)
}

/// Is `name` one name of a file or directory, to be looked for in one
/// directory? It is, if it is not empty and not longer than 255 bytes,
/// has no `/` and no zero byte in it, and is none of `.`, `..` and
/// `..namedfork`. The first two lead out of a directory. The third macOS
/// reads in a path as something else than a name, whether in small or in
/// capital letters.
pub fn one_name(name: &[u8]) -> bool {
    let n = name.len();
    n != 0 && n <= 255 && plain(name, 0) && !is_dot(name) && !is_dots(name) && !is_fork(name)
}

/// May a tenant connect to the address `address` of the Internet
/// protocol, version 4? Not without a network. With one, not to
/// addresses that begin with 0 ("this network"), not to those from 224
/// on (for many machines at once, and reserved ones), and to those that
/// begin with 127, the machine's own loopback, only if `loopback` allows
/// it.
pub fn may_connect(address: [u8; 4], network: bool, loopback: bool) -> bool {
    let first = address[0];
    network && first != 0 && first < 224 && (first != 127 || loopback)
}
