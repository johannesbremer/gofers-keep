//! Differential check of a toy nucleus against the Lean model's theorems:
//! random raw calls by other tenants go through `decode` and `dispatch`, and
//! afterwards `Inv` must still hold and tenant `VICTIM`'s view must be unchanged.

use std::collections::BTreeMap;

use host_abi::{
    ARG_REGS, BlockHandle, Errno, FrameHandle, HostAbi, Perms, RingHandle, ThreadHandle, TrapEvent,
    VPage, decode, dispatch, spec_for,
};

const TENANTS: u32 = 3;
const FRAMES_PER_TENANT: usize = 4;
const VICTIM: u32 = 1;

struct Nucleus {
    owner: Vec<Option<u32>>,
    pt: Vec<BTreeMap<u64, (usize, Perms)>>,
    /// Per tenant: frame handle -> frame.
    caps: Vec<Vec<usize>>,
}

impl Nucleus {
    fn new() -> Nucleus {
        let mut n = Nucleus {
            owner: Vec::new(),
            pt: Vec::new(),
            caps: Vec::new(),
        };
        for t in 0..TENANTS {
            let first = n.owner.len();
            n.owner.extend([Some(t); FRAMES_PER_TENANT]);
            n.caps.push((first..first + FRAMES_PER_TENANT).collect());
            n.pt.push(BTreeMap::new());
        }
        n
    }

    fn as_tenant(&mut self, t: u32) -> Cx<'_> {
        Cx {
            n: self,
            t: t as usize,
        }
    }

    /// The Lean model's `Inv`.
    fn inv(&self) -> bool {
        self.pt.iter().enumerate().all(|(t, table)| {
            table
                .values()
                .all(|&(f, _)| self.owner[f] == Some(t as u32))
        })
    }

    /// The Lean model's `view`, minus frame contents (no call here writes memory).
    fn view(&self, u: u32) -> (BTreeMap<u64, (usize, Perms)>, Vec<bool>) {
        (
            self.pt[u as usize].clone(),
            self.owner.iter().map(|&o| o == Some(u)).collect(),
        )
    }
}

struct Cx<'a> {
    n: &'a mut Nucleus,
    t: usize,
}

impl HostAbi for Cx<'_> {
    fn map(&mut self, va: VPage, frame: FrameHandle, perms: Perms) -> Result<(), Errno> {
        let &f = self.n.caps[self.t]
            .get(frame.0 as usize)
            .ok_or(Errno::BadHandle)?;
        // Implied by the capability table's own invariant; checked anyway,
        // because this check is what the isolation proof relies on.
        if self.n.owner[f] != Some(self.t as u32) {
            return Err(Errno::NotOwner);
        }
        let table = &mut self.n.pt[self.t];
        if table.contains_key(&va.0) {
            return Err(Errno::AlreadyMapped);
        }
        table.insert(va.0, (f, perms));
        Ok(())
    }

    fn unmap(&mut self, va: VPage) -> Result<(), Errno> {
        self.n.pt[self.t]
            .remove(&va.0)
            .map(|_| ())
            .ok_or(Errno::NotMapped)
    }

    fn resume(&mut self, thread: ThreadHandle) -> Result<TrapEvent, Errno> {
        if thread.0 < 4 {
            Ok(TrapEvent::Preempted)
        } else {
            Err(Errno::BadHandle)
        }
    }

    fn tx_pkt(&mut self, ring: RingHandle, count: u32) -> Result<u32, Errno> {
        if ring.0 == 0 {
            Ok(count)
        } else {
            Err(Errno::BadHandle)
        }
    }

    fn rx_pkt(&mut self, ring: RingHandle, _max: u32) -> Result<u32, Errno> {
        if ring.0 == 0 {
            Ok(0)
        } else {
            Err(Errno::BadHandle)
        }
    }

    fn blk_read(
        &mut self,
        dev: BlockHandle,
        _lba: u64,
        sectors: u32,
        buf: VPage,
    ) -> Result<(), Errno> {
        if dev.0 != 0 {
            return Err(Errno::BadHandle);
        }
        // The device writes through the caller's own mappings only.
        let pages = (sectors as u64 * 512).div_ceil(4096);
        let table = &self.n.pt[self.t];
        let ok =
            (0..pages).all(|i| matches!(table.get(&(buf.0 + i)), Some((_, p)) if p.writable()));
        if ok { Ok(()) } else { Err(Errno::NotMapped) }
    }
}

struct XorShift(u64);

impl XorShift {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    /// Mostly small, well-formed values, sometimes arbitrary bits.
    fn arg(&mut self) -> u64 {
        match self.below(4) {
            0 => self.below(8),
            1 => self.below(8) << 12,
            2 => self.below(300),
            _ => self.next(),
        }
    }
}

#[test]
fn other_tenants_never_change_the_victims_view() {
    let mut n = Nucleus::new();
    for (i, va) in [0x10, 0x11, 0x12].into_iter().enumerate() {
        let perms = Perms::from_bits(Perms::R as u64 | Perms::W as u64).unwrap();
        n.as_tenant(VICTIM)
            .map(VPage(va), FrameHandle(i as u32), perms)
            .unwrap();
    }
    let before = n.view(VICTIM);

    let mut rng = XorShift(0x9e37_79b9_7f4a_7c15);
    let (mut accepted, mut rejected) = (0, 0);
    for _ in 0..200_000 {
        let attacker = [0, 2][rng.below(2) as usize];
        let nr = rng.below(8);
        // Usually leave unused registers zero, so most calls get past `decode`.
        let used = match spec_for(nr) {
            Some(spec) if rng.below(10) != 0 => spec.args.len(),
            _ => ARG_REGS,
        };
        let raw: [u64; ARG_REGS] = std::array::from_fn(|i| if i < used { rng.arg() } else { 0 });
        match decode(nr, raw) {
            Ok(call) => match dispatch(&mut n.as_tenant(attacker), call) {
                Ok(_) => accepted += 1,
                Err(_) => rejected += 1,
            },
            Err(_) => rejected += 1,
        }
        assert!(n.inv());
        assert_eq!(n.view(VICTIM), before);
    }
    assert!(
        accepted > 1_000,
        "fuzzer barely reached the handlers: {accepted}"
    );
    assert!(rejected > 1_000);
}
