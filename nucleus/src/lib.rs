//! The nucleus's pure core.
//!
//! [`Nucleus::step`] takes the nucleus state and one operation, and either
//! refuses the operation and leaves the state alone, or commits it and tells
//! the hardware what to do through [`Hw`]. It never touches hardware itself.
//!
//! The reference for its behaviour is the Lean model in `lean/HostAbi.lean`.
//! `tests/model.rs` runs both on the same operations and compares their whole
//! state after each one, so a difference in either shows up in `cargo test`.
//! `refinement/` proves that every function here behaves as the model: after
//! a change, run `tools/translate_core.sh` and `lake build` there.
//!
//! Where the core differs from the model on purpose:
//! * the model's state is unbounded; the core has fixed sizes and refuses
//!   operations outside them;
//! * the model keeps a list of the locations that map a frame; the core keeps
//!   a count, and finds a stopped tenant's mappings by scanning its tables;
//! * TLBs, frame contents and register files are hardware here, reached
//!   through [`Hw`], and part of the state in the model.
//!
//! The sizes below are toy sizes for testing.

#![no_std]
#![forbid(unsafe_code)]

pub const NTENANTS: usize = 3;
pub const NFRAMES: usize = 8;
pub const NCORES: usize = 2;
/// Virtual CPUs per tenant.
pub const NVCPUS: usize = 2;
/// Address spaces per tenant.
pub const NAS: usize = 2;
/// Pages per address space.
pub const NPAGES: usize = 3;
pub const NIMAGES: usize = 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Perms {
    pub r: bool,
    pub w: bool,
    pub x: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pte {
    pub frame: usize,
    pub perms: Perms,
}

/// A virtual page in one address space of one tenant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Loc {
    pub t: usize,
    pub a: usize,
    pub v: usize,
}

impl Loc {
    pub fn in_range(self) -> bool {
        self.t < NTENANTS && self.a < NAS && self.v < NPAGES
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Owner {
    Free,
    Tenant(usize),
    /// Read-only data of an image layer, shared by the tenants granted it.
    Image(usize),
}

/// Every register tenant code can read or write, as one value.
pub type Regs = u64;
/// Contents of one frame, as one value.
pub type Data = u64;

/// What the core asks of the hardware. Calls happen only after an operation
/// has passed all its checks.
pub trait Hw {
    fn zero_frame(&mut self, f: usize);
    fn write_frame(&mut self, f: usize, d: Data);
    /// Invalidate the translation of `l` on every core, and wait for it.
    fn tlb_invalidate(&mut self, l: Loc);
    fn read_regs(&self, c: usize) -> Regs;
    fn load_regs(&mut self, c: usize, r: Regs);
}

/// One operation. The first four are calls by tenant `t`; the rest are
/// decisions of the policy layer and the control plane.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Alloc { t: usize, f: usize },
    Release { t: usize, f: usize },
    Map { l: Loc, f: usize, p: Perms },
    Unmap { l: Loc },
    Preempt { t: usize, c: usize },
    Dispatch { c: usize, t: usize, k: usize },
    ReclaimReq { t: usize, n: u32 },
    Stop { t: usize },
    Reap { t: usize, f: usize },
    ImgLoad { i: usize, f: usize, d: Data },
}

impl Op {
    /// Whether every index is inside the core's fixed sizes.
    pub fn in_range(&self) -> bool {
        match *self {
            Op::Alloc { t, f } | Op::Release { t, f } | Op::Reap { t, f } => {
                t < NTENANTS && f < NFRAMES
            }
            Op::Map { l, f, .. } => l.in_range() && f < NFRAMES,
            Op::Unmap { l } => l.in_range(),
            Op::Preempt { t, c } => t < NTENANTS && c < NCORES,
            Op::Dispatch { c, t, k } => c < NCORES && t < NTENANTS && k < NVCPUS,
            Op::ReclaimReq { t, .. } | Op::Stop { t } => t < NTENANTS,
            Op::ImgLoad { i, f, .. } => i < NIMAGES && f < NFRAMES,
        }
    }
}

/// Why an operation was refused. The state is unchanged.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    OutOfRange,
    NotFree,
    OverLimit,
    Stopped,
    NotOwner,
    StillMapped,
    NotAllowed,
    AlreadyMapped,
    NotMapped,
    NotRunning,
    NotIdle,
    NoSavedState,
    BelowFloor,
    NoDebt,
    NotStopped,
}

pub struct Nucleus {
    limit: [u32; NTENANTS],
    floor: [u32; NTENANTS],
    grant: [[bool; NIMAGES]; NTENANTS],
    owner: [Owner; NFRAMES],
    /// Number of page-table entries that point at each frame.
    nmap: [u32; NFRAMES],
    used: [u32; NTENANTS],
    debt: [u32; NTENANTS],
    stopped: [bool; NTENANTS],
    pt: [[[Option<Pte>; NPAGES]; NAS]; NTENANTS],
    cur: [Option<(usize, usize)>; NCORES],
    /// `None` while the virtual CPU is running on a core.
    saved: [[Option<Regs>; NVCPUS]; NTENANTS],
}

impl Nucleus {
    /// Everything free, unmapped and idle; every virtual CPU has saved state.
    pub fn new(
        limit: [u32; NTENANTS],
        floor: [u32; NTENANTS],
        grant: [[bool; NIMAGES]; NTENANTS],
    ) -> Nucleus {
        Nucleus {
            limit,
            floor,
            grant,
            owner: [Owner::Free; NFRAMES],
            nmap: [0; NFRAMES],
            used: [0; NTENANTS],
            debt: [0; NTENANTS],
            stopped: [false; NTENANTS],
            pt: [[[None; NPAGES]; NAS]; NTENANTS],
            cur: [None; NCORES],
            saved: [[Some(0); NVCPUS]; NTENANTS],
        }
    }

    pub fn owner(&self, f: usize) -> Owner {
        self.owner[f]
    }

    pub fn nmap(&self, f: usize) -> u32 {
        self.nmap[f]
    }

    pub fn used(&self, t: usize) -> u32 {
        self.used[t]
    }

    pub fn debt(&self, t: usize) -> u32 {
        self.debt[t]
    }

    pub fn stopped(&self, t: usize) -> bool {
        self.stopped[t]
    }

    /// The page-table entry the hardware finds when it walks to `l`.
    pub fn pte(&self, l: Loc) -> Option<Pte> {
        self.pt[l.t][l.a][l.v]
    }

    pub fn cur(&self, c: usize) -> Option<(usize, usize)> {
        self.cur[c]
    }

    pub fn saved(&self, t: usize, k: usize) -> Option<Regs> {
        self.saved[t][k]
    }

    /// Whether tenant `t` may map frame `f` with permissions `p`.
    fn may_map(&self, t: usize, f: usize, p: Perms) -> bool {
        let owner = self.owner[f];
        match owner {
            Owner::Tenant(o) => o == t,
            Owner::Image(i) => self.grant[t][i] && !p.w,
            Owner::Free => false,
        }
    }

    fn is_free(&self, f: usize) -> bool {
        let owner = self.owner[f];
        matches!(owner, Owner::Free)
    }

    fn owned_by(&self, f: usize, t: usize) -> bool {
        let owner = self.owner[f];
        match owner {
            Owner::Tenant(o) => o == t,
            _ => false,
        }
    }

    /// Check an operation and, if it passes, commit it.
    pub fn step<H: Hw>(&mut self, op: Op, hw: &mut H) -> Result<(), Refused> {
        if !op.in_range() {
            return Err(Refused::OutOfRange);
        }
        match op {
            Op::Alloc { t, f } => self.alloc(t, f, hw),
            Op::Release { t, f } => self.release(t, f),
            Op::Map { l, f, p } => self.map(l, f, p),
            Op::Unmap { l } => self.unmap(l, hw),
            Op::Preempt { t, c } => self.preempt(t, c, hw),
            Op::Dispatch { c, t, k } => self.dispatch(c, t, k, hw),
            Op::ReclaimReq { t, n } => self.reclaim_req(t, n),
            Op::Stop { t } => self.stop(t),
            Op::Reap { t, f } => self.reap(t, f, hw),
            Op::ImgLoad { i, f, d } => self.img_load(i, f, d, hw),
        }
    }

    // The functions below assume their indices are in range; `step` checks.

    fn alloc<H: Hw>(&mut self, t: usize, f: usize, hw: &mut H) -> Result<(), Refused> {
        if !self.is_free(f) {
            return Err(Refused::NotFree);
        }
        if self.used[t] >= self.limit[t] {
            return Err(Refused::OverLimit);
        }
        if self.stopped[t] {
            return Err(Refused::Stopped);
        }
        hw.zero_frame(f);
        self.owner[f] = Owner::Tenant(t);
        self.nmap[f] = 0;
        self.used[t] += 1;
        Ok(())
    }

    fn release(&mut self, t: usize, f: usize) -> Result<(), Refused> {
        if !self.owned_by(f, t) {
            return Err(Refused::NotOwner);
        }
        if self.nmap[f] != 0 {
            return Err(Refused::StillMapped);
        }
        self.give_back(t, f);
        Ok(())
    }

    fn map(&mut self, l: Loc, f: usize, p: Perms) -> Result<(), Refused> {
        if !self.may_map(l.t, f, p) {
            return Err(Refused::NotAllowed);
        }
        let old = self.pt[l.t][l.a][l.v];
        if old.is_some() {
            return Err(Refused::AlreadyMapped);
        }
        self.pt[l.t][l.a][l.v] = Some(Pte { frame: f, perms: p });
        self.nmap[f] += 1;
        Ok(())
    }

    fn unmap<H: Hw>(&mut self, l: Loc, hw: &mut H) -> Result<(), Refused> {
        let old = self.pt[l.t][l.a][l.v];
        let Some(e) = old else {
            return Err(Refused::NotMapped);
        };
        self.pt[l.t][l.a][l.v] = None;
        self.nmap[e.frame] -= 1;
        hw.tlb_invalidate(l);
        Ok(())
    }

    fn preempt<H: Hw>(&mut self, t: usize, c: usize, hw: &mut H) -> Result<(), Refused> {
        let running = self.cur[c];
        let k = match running {
            Some((t1, k)) if t1 == t => k,
            _ => return Err(Refused::NotRunning),
        };
        self.saved[t][k] = Some(hw.read_regs(c));
        self.cur[c] = None;
        Ok(())
    }

    fn dispatch<H: Hw>(&mut self, c: usize, t: usize, k: usize, hw: &mut H) -> Result<(), Refused> {
        let regs = self.saved[t][k];
        let Some(r) = regs else {
            return Err(Refused::NoSavedState);
        };
        let running = self.cur[c];
        if running.is_some() {
            return Err(Refused::NotIdle);
        }
        if self.stopped[t] {
            return Err(Refused::Stopped);
        }
        hw.load_regs(c, r);
        self.cur[c] = Some((t, k));
        self.saved[t][k] = None;
        Ok(())
    }

    fn reclaim_req(&mut self, t: usize, n: u32) -> Result<(), Refused> {
        // floor + debt + n <= used, without overflow.
        if self.used[t] < self.floor[t] {
            return Err(Refused::BelowFloor);
        }
        let above_floor = self.used[t] - self.floor[t];
        if above_floor < self.debt[t] || above_floor - self.debt[t] < n {
            return Err(Refused::BelowFloor);
        }
        self.debt[t] += n;
        Ok(())
    }

    fn stop(&mut self, t: usize) -> Result<(), Refused> {
        if self.debt[t] == 0 {
            return Err(Refused::NoDebt);
        }
        self.stopped[t] = true;
        Ok(())
    }

    fn reap<H: Hw>(&mut self, t: usize, f: usize, hw: &mut H) -> Result<(), Refused> {
        if !self.stopped[t] {
            return Err(Refused::NotStopped);
        }
        if !self.owned_by(f, t) {
            return Err(Refused::NotOwner);
        }
        // Only the owner can have mapped the frame, so its tables are the
        // only ones to search.
        for a in 0..NAS {
            for v in 0..NPAGES {
                let l = Loc { t, a, v };
                if self.unmap_if_frame(l, f) {
                    hw.tlb_invalidate(l);
                }
            }
        }
        self.nmap[f] = 0;
        self.give_back(t, f);
        Ok(())
    }

    fn img_load<H: Hw>(&mut self, i: usize, f: usize, d: Data, hw: &mut H) -> Result<(), Refused> {
        if !self.is_free(f) {
            return Err(Refused::NotFree);
        }
        hw.write_frame(f, d);
        self.owner[f] = Owner::Image(i);
        self.nmap[f] = 0;
        Ok(())
    }

    /// Remove the mapping at `l` if it points at frame `f`.
    fn unmap_if_frame(&mut self, l: Loc, f: usize) -> bool {
        let e = self.pt[l.t][l.a][l.v];
        match e {
            Some(e) if e.frame == f => {
                self.pt[l.t][l.a][l.v] = None;
                true
            }
            _ => false,
        }
    }

    /// Return a frame of tenant `t` to the free pool. It counts towards any
    /// frames the tenant was asked to return.
    fn give_back(&mut self, t: usize, f: usize) {
        self.owner[f] = Owner::Free;
        self.used[t] = self.used[t].saturating_sub(1);
        self.debt[t] = self.debt[t].saturating_sub(1);
    }
}
