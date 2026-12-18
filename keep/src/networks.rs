//! Networks of containers (`--network NAME`): containers that were put
//! into one network reach each other by their names, and reach no other
//! container.
//!
//! A network is a directory of `keep`'s own, in the directory of the
//! containers' sockets, with one small file for each member: the file's
//! name is a number, the member's place in the network, and it says the
//! member's name and its other names. A member's address is the
//! network's three bytes and that number.
//!
//! * A container reads its network's directory, as a directory that it
//!   was given to read only, and so knows which names there are and what
//!   their addresses are. That part is its kernel's, in the sandbox.
//! * When it asks for a connection to such an address, the host layer
//!   connects to nothing of the Internet protocol. It connects to the
//!   socket of the container whose file has that number, the socket
//!   second commands come in on, and says there what the connection is
//!   for: a port of that container, for a member of this network
//!   ([`to`]). The tenant says nothing of that itself: the first
//!   bytes on the connection are written here.
//! * The other container's kernel takes the connection if it is in that
//!   network itself, and connects it to its own port. So which
//!   connections a container takes is its own kernel's to say, as it is
//!   for a published port. What is held here is the other half: a tenant
//!   reaches the sockets of the members of its own network, as the
//!   member of that network, and no other container's.
//!
//! Runs outside the sandbox, with the user's rights: before a container
//! starts, in a `keep` that has none, and in the host layer's `connect`.

use crate::{control, os};
use std::io::Write;
use std::path::{Path, PathBuf};

/// The first three bytes of a member's address. No machine has such an
/// address: they are set aside for measuring networks (RFC 2544).
pub const ADDRESSES: [u8; 3] = [198, 18, 0];
/// A member's number, the last byte of its address.
const FIRST: u8 = 2;
const LAST: u8 = 254;

/// The message that says what a connection to a container is for: a
/// port of the container, for a member of a network.
const TO_A_PORT: u8 = b'C';

fn checked(network: &str) -> Result<(), String> {
    if control::name_is_one(network) {
        Ok(())
    } else {
        Err(format!(
            "{network}: a network's name is made of letters, digits, `_`, `.` and `-`"
        ))
    }
}

/// The names of the member with the number `slot` in the network at
/// `dir`: the container's name first. `None` if there is none, or if what
/// is there is not what `keep` writes.
fn member(dir: &Path, slot: u8) -> Option<Vec<String>> {
    let at = dir.join(slot.to_string());
    // A small file, and no link to one.
    let is = std::fs::symlink_metadata(&at).ok()?;
    if !is.file_type().is_file() || is.len() > 4096 {
        return None;
    }
    let text = std::fs::read_to_string(&at).ok()?;
    let names: Vec<String> = text.lines().map(str::to_string).collect();
    (!names.is_empty() && names.iter().all(|name| control::name_is_one(name))).then_some(names)
}

/// The directory of the network `network`, which is made if it is not
/// there. To be called with the lock on the networks held.
fn directory(all: &Path, network: &str) -> Result<PathBuf, String> {
    let dir = all.join(network);
    if !dir.is_dir() {
        let failed = |e: std::io::Error| format!("the network {network}: {e}");
        std::fs::create_dir(&dir).map_err(failed)?;
        // A container is given the directory, to read.
        if let Err(e) = os::tell_case_apart(&dir) {
            let _ = std::fs::remove_dir(&dir);
            return Err(failed(e));
        }
    }
    Ok(dir)
}

/// Put the container with the name `name`, which this `keep` is about to
/// start and whose socket it has made, into the network `network`, with
/// its other names `others`: the network's directory, and the
/// container's number there. What containers left there that do not run
/// any more is taken away.
pub fn join(network: &str, name: &str, others: &[String]) -> Result<(PathBuf, u8), String> {
    checked(network)?;
    if let Some(other) = others.iter().find(|other| !control::name_is_one(other)) {
        return Err(format!(
            "{other}: a container's name is made of letters, digits, `_`, `.` and `-`"
        ));
    }
    control::with_networks(|all| {
        let dir = directory(all, network)?;
        let mut free = None;
        for slot in FIRST..=LAST {
            let at = dir.join(slot.to_string());
            // A file of this name is an earlier container's, which is
            // over: this one has the name now.
            let stays = member(&dir, slot)
                .is_some_and(|names| names[0] != name && control::runs(&names[0]) == Ok(true));
            if !stays {
                if std::fs::symlink_metadata(&at).is_ok() {
                    let _ = std::fs::remove_file(&at);
                }
                free = free.or(Some(slot));
            }
        }
        let slot = free.ok_or_else(|| format!("the network {network} is full"))?;
        let mut text = format!("{name}\n");
        for other in others {
            text += &format!("{other}\n");
        }
        std::fs::write(dir.join(slot.to_string()), text)
            .map_err(|e| format!("the network {network}: {e}"))?;
        Ok((dir, slot))
    })?
}

/// Take the container `name` with the number `slot` out of the network
/// at `dir`, if it is still the one there.
pub fn leave(dir: &Path, slot: u8, name: &str) {
    let _ = control::with_networks(|_| {
        if member(dir, slot).is_some_and(|names| names[0] == name) {
            let _ = std::fs::remove_file(dir.join(slot.to_string()));
        }
    });
}

/// Connect to the member with the number `slot` of the network
/// `network`, whose directory is `dir`, for its port `port`: a
/// connection to that container's own socket, on which it was said what
/// it is for. `None` if there is no such member, if it does not run, or
/// if it does not take the connection.
///
/// Called by the host layer while a tenant runs. Nothing of the tenant's
/// is read here but the number and the port, which the gate gave as
/// values.
pub fn to(dir: &Path, network: &str, slot: u8, port: u16) -> Option<os::LocalStream> {
    if !(FIRST..=LAST).contains(&slot) {
        return None;
    }
    let names = member(dir, slot)?;
    // Without waiting: a tenant's call never does, and a container
    // that takes no connections is not to hold this one up.
    let mut stream = control::connect_at_once(&names[0]).ok()?;
    let mut message = vec![TO_A_PORT];
    message.extend((2 + network.len() as u32).to_le_bytes());
    message.extend(port.to_le_bytes());
    message.extend(network.bytes());
    stream.write_all(&message).ok()?;
    Some(stream)
}

/// The names of the networks there are, sorted.
pub fn names() -> Result<Vec<String>, String> {
    control::with_networks(|all| {
        let mut names: Vec<String> = std::fs::read_dir(all)
            .into_iter()
            .flatten()
            .flatten()
            .filter(|entry| entry.file_type().is_ok_and(|kind| kind.is_dir()))
            .filter_map(|entry| entry.file_name().into_string().ok())
            .filter(|name| control::name_is_one(name))
            .collect();
        names.sort();
        names
    })
}

/// Make the network `network`, if it is not there. One is made when it
/// is first named, too.
pub fn create(network: &str) -> Result<(), String> {
    checked(network)?;
    control::with_networks(|all| directory(all, network).map(|_| ()))?
}

/// Take the network `network` away, if no container that runs is in it.
pub fn remove(network: &str) -> Result<(), String> {
    checked(network)?;
    control::with_networks(|all| {
        let dir = all.join(network);
        if !dir.is_dir() {
            return Err(format!("no network with the name {network}"));
        }
        for slot in FIRST..=LAST {
            if let Some(names) = member(&dir, slot)
                && control::runs(&names[0]) == Ok(true)
            {
                return Err(format!(
                    "the network {network} has a container that runs: {}",
                    names[0]
                ));
            }
        }
        std::fs::remove_dir_all(&dir).map_err(|e| format!("the network {network}: {e}"))
    })?
}
