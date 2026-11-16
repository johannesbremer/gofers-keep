//! Nucleus page-table state with Verus specs for `map` and `unmap`.
//!
//! Mirrors `lean/HostAbi.lean`; the correspondence between the two is by
//! inspection, not proof. Check with `verus verus/nucleus.rs` (verified with
//! Verus 0.2026.11.02).
//!
//! The ensures clauses state the per-call isolation lemma in pointwise form:
//! the call leaves `owner` and every other tenant's page-table row unchanged,
//! which is the Lean model's `view u` equality for these two calls (neither
//! writes frame contents). `inv` is the Lean model's `Inv`.
//!
//! The caller has already decoded the call (`contract/src/lib.rs`) and turned
//! the frame handle into a frame number through the tenant's capability table.
//! `map` still checks ownership itself, so a bug in that lookup cannot break
//! isolation.

use vstd::prelude::*;

verus! {

/// Tenants.
pub const NT: usize = 64;
/// Physical frames.
pub const NF: usize = 4096;
// Each address space has 512 pages. The literal is used throughout so that
// `t * 512 + v` stays linear arithmetic for the SMT solver.

pub struct Perms {
    pub r: bool,
    pub w: bool,
    pub x: bool,
}

pub struct Pte {
    pub frame: usize,
    pub perms: Perms,
}

pub enum MapErr {
    BadArg,
    NotOwner,
    AlreadyMapped,
}

pub enum UnmapErr {
    BadArg,
    NotMapped,
}

pub struct Nucleus {
    /// `owner[f]`: the tenant that owns frame `f`, or `None` for the free pool.
    pub owner: Vec<Option<usize>>,
    /// `pt[t * 512 + v]`: tenant `t`'s mapping for virtual page `v`.
    pub pt: Vec<Option<Pte>>,
}

pub open spec fn slot(t: int, v: int) -> int {
    t * 512 + v
}

impl Nucleus {
    pub open spec fn wf(&self) -> bool {
        &&& self.owner@.len() == NF
        &&& self.pt@.len() == NT * 512
    }

    /// Entry `(t, v)` is empty or points at a frame that `t` owns.
    pub open spec fn entry_ok(&self, t: int, v: int) -> bool {
        match self.pt@[slot(t, v)] {
            Some(e) => e.frame < NF && self.owner@[e.frame as int] == Some(t as usize),
            None => true,
        }
    }

    pub open spec fn inv(&self) -> bool {
        &&& self.wf()
        &&& forall|t: int, v: int|
            0 <= t < NT && 0 <= v < 512 ==> #[trigger] self.entry_ok(t, v)
    }

    pub fn map(&mut self, t: usize, v: usize, f: usize, perms: Perms) -> (r: Result<(), MapErr>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).owner@ == old(self).owner@,
            forall|u: int, w: int|
                0 <= u < NT && u != t as int && 0 <= w < 512
                    ==> #[trigger] final(self).pt@[slot(u, w)] == old(self).pt@[slot(u, w)],
            r is Ok ==> final(self).pt@[slot(t as int, v as int)] == Some(Pte { frame: f, perms }),
            r is Err ==> final(self).pt@ == old(self).pt@,
    {
        if t >= NT || v >= 512 || f >= NF {
            return Err(MapErr::BadArg);
        }
        let owned = match self.owner[f] {
            Some(o) => o == t,
            None => false,
        };
        if !owned {
            return Err(MapErr::NotOwner);
        }
        let i = t * 512 + v;
        if self.pt[i].is_some() {
            return Err(MapErr::AlreadyMapped);
        }
        self.pt.set(i, Some(Pte { frame: f, perms }));
        proof {
            assert(i as int == slot(t as int, v as int));
            assert forall|u: int, w: int| 0 <= u < NT && 0 <= w < 512 implies
                #[trigger] self.entry_ok(u, w) by {
                if u != t as int || w != v as int {
                    assert(slot(u, w) != slot(t as int, v as int));
                    assert(old(self).entry_ok(u, w));
                }
            }
            assert forall|u: int, w: int| 0 <= u < NT && u != t as int && 0 <= w < 512 implies
                #[trigger] self.pt@[slot(u, w)] == old(self).pt@[slot(u, w)] by {
                assert(slot(u, w) != slot(t as int, v as int));
            }
        }
        Ok(())
    }

    /// The caller must invalidate the TLB entry for `(t, v)` before the frame
    /// can be given to another tenant; the hardware model for that is not
    /// written yet.
    pub fn unmap(&mut self, t: usize, v: usize) -> (r: Result<(), UnmapErr>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).owner@ == old(self).owner@,
            forall|u: int, w: int|
                0 <= u < NT && u != t as int && 0 <= w < 512
                    ==> #[trigger] final(self).pt@[slot(u, w)] == old(self).pt@[slot(u, w)],
            r is Ok ==> final(self).pt@[slot(t as int, v as int)] is None,
            r is Err ==> final(self).pt@ == old(self).pt@,
    {
        if t >= NT || v >= 512 {
            return Err(UnmapErr::BadArg);
        }
        let i = t * 512 + v;
        if self.pt[i].is_none() {
            return Err(UnmapErr::NotMapped);
        }
        self.pt.set(i, None);
        proof {
            assert(i as int == slot(t as int, v as int));
            assert forall|u: int, w: int| 0 <= u < NT && 0 <= w < 512 implies
                #[trigger] self.entry_ok(u, w) by {
                if u != t as int || w != v as int {
                    assert(slot(u, w) != slot(t as int, v as int));
                    assert(old(self).entry_ok(u, w));
                }
            }
            assert forall|u: int, w: int| 0 <= u < NT && u != t as int && 0 <= w < 512 implies
                #[trigger] self.pt@[slot(u, w)] == old(self).pt@[slot(u, w)] by {
                assert(slot(u, w) != slot(t as int, v as int));
            }
        }
        Ok(())
    }

    /// The bridge to the MMU: tenant code can only reach frames its tenant
    /// owns. This is what `tenantWrite_isolated` in the Lean model relies on.
    pub proof fn lemma_mapped_frames_are_owned(&self, t: int, v: int)
        requires
            self.inv(),
            0 <= t < NT,
            0 <= v < 512,
            self.pt@[slot(t, v)] is Some,
        ensures
            self.owner@[self.pt@[slot(t, v)]->Some_0.frame as int] == Some(t as usize),
    {
        assert(self.entry_ok(t, v));
    }
}

fn main() {
}

} // verus!
