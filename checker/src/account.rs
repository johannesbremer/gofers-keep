//! How much memory a tenant has: one account for all of its sandboxes.
//!
//! A tenant has memory in three ways, and the gate gives all three:
//!
//! * pages of its own, which are mapped in one of its regions now;
//! * pages of memory objects. An object is counted up to the highest of
//!   its pages that was ever asked to be mapped, once, wherever and
//!   however often it is mapped; that is never less than the pages of it
//!   that a tenant can touch. It stays counted: the host does not take
//!   such a page back;
//! * pages of code memory: the nucleus's page of each sandbox, and its
//!   code cache up to the last page that was written.
//!
//! The account is counted in pages of the host. Its fields are private
//! and only the gate's methods take from it, so whoever holds a gate can
//! get memory only as the account allows. `refinement/CheckerProof/
//! Account.lean` proves that nothing is taken beyond the limit, and
//! `Gate.lean` that the gate takes and gives back what it maps and
//! unmaps, and that no call of it passes the limit (`calls_account`).
//!
//! The account also notes where the sandboxes of the tenant lie: the
//! layout of each one that [`crate::gate::Gate::setup`] gave. `setup`
//! gives a sandbox only where it shares no byte with one that is noted,
//! so two sandboxes of a tenant never share memory, whoever asks for
//! them (`place_spec` and `setup_spec`).
//!
//! The host layer keeps the one account of a tenant and hands it to the
//! gate ([`crate::gate::Host::account`]). That it is the same account at
//! every call, and that the host layer changes nothing in it but what it
//! holds for the tenant itself, is assumed.

use crate::Layout;
use crate::gate::apart;
use alloc::vec::Vec;

/// How many memory objects an account counts. The gate maps no object
/// with a number from here on.
pub const OBJECTS: u64 = 256;

/// How many sandboxes an account notes. A tenant gets no more.
pub const SANDBOXES: usize = 64;

/// A tenant's account of memory, in pages of the host.
pub struct Account {
    /// How many pages the tenant may have.
    limit: u64,
    /// How many pages the host layer holds for the tenant besides what
    /// the gate gives: what it has to keep to run the tenant.
    rest: u64,
    /// How many pages the gates of the tenant have given.
    used: u64,
    /// For each memory object, how many of its pages are counted: all
    /// below the highest that was asked to be mapped.
    marks: [u64; 256],
    /// Where the sandboxes of the tenant lie: the layout of each that
    /// the gate's `setup` gave. Any two of them lie apart.
    places: Vec<Layout>,
}

/// Does the sandbox with the layout `l` lie apart from each of `places`,
/// from its entry `i` on?
fn clear(places: &Vec<Layout>, l: &Layout, mut i: usize) -> bool {
    while i < places.len() {
        if !apart(&places[i], l) {
            return false;
        }
        i += 1;
    }
    true
}

impl Account {
    /// An account from which nothing is taken yet, for a tenant that may
    /// have `limit` pages.
    pub const fn new(limit: u64) -> Account {
        Account {
            limit,
            rest: 0,
            used: 0,
            marks: [0; 256],
            places: Vec::new(),
        }
    }

    /// How many pages the tenant may have.
    pub fn limit(&self) -> u64 {
        self.limit
    }

    /// How many pages the gates of the tenant have given.
    pub fn used(&self) -> u64 {
        self.used
    }

    /// How many pages the host layer holds for the tenant itself, as it
    /// last said.
    pub fn rest(&self) -> u64 {
        self.rest
    }

    /// The host layer holds `pages` pages for the tenant itself. They
    /// count against the limit when memory is next taken.
    pub fn set_rest(&mut self, pages: u64) {
        self.rest = pages;
    }

    /// Take `pages` more pages, if the tenant then has no more than it
    /// may. Returns whether it did.
    pub(crate) fn take(&mut self, pages: u64) -> bool {
        if self.rest <= self.limit
            && self.used <= self.limit - self.rest
            && pages <= self.limit - self.rest - self.used
        {
            self.used += pages;
            true
        } else {
            false
        }
    }

    /// Give `pages` pages back.
    pub(crate) fn give(&mut self, pages: u64) {
        if pages <= self.used {
            self.used -= pages;
        } else {
            self.used = 0;
        }
    }

    /// Note that a sandbox of the tenant lies at `l`, if it lies apart
    /// from every sandbox that is noted already and there are not
    /// [`SANDBOXES`] of them. Returns whether it did.
    pub(crate) fn place(&mut self, l: &Layout) -> bool {
        if self.places.len() < SANDBOXES && clear(&self.places, l, 0) {
            self.places.push(*l);
            true
        } else {
            false
        }
    }

    /// How many sandboxes of the tenant are noted.
    pub fn sandboxes(&self) -> usize {
        self.places.len()
    }

    /// Count the memory object `object`, whose number is below
    /// [`OBJECTS`], up to its page `end`: take the pages from what is
    /// counted of it already up to there, if there are any, and if the
    /// tenant then has no more than it may. Returns whether the object is
    /// counted that far now.
    pub(crate) fn reach(&mut self, object: u64, end: u64) -> bool {
        let i = object as usize;
        let mark = self.marks[i];
        if end <= mark {
            true
        } else if self.take(end - mark) {
            self.marks[i] = end;
            true
        } else {
            false
        }
    }
}
