//! Contract for the calls a tenant's Sentry makes into the nucleus.
//!
//! [`CALLS`] is the single source of truth. It drives [`decode`], which turns
//! raw register values into a typed [`Call`], and it renders to the checked-in
//! `abi/abi.json` (see [`contract_json`]); a test fails if the two drift apart.
//! A real build would generate `CALLS`, [`Call`] and [`HostAbi`] from one
//! macro; here they are written by hand and cross-checked by tests.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

use alloc::format;
use alloc::string::String;

pub const PAGE_SHIFT: u32 = 12;
pub const VA_BITS: u32 = 48;
/// Number of raw argument registers (x1..x6; x0 carries the call number).
pub const ARG_REGS: usize = 6;

/// Virtual page number (address >> `PAGE_SHIFT`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct VPage(pub u64);

/// Index into the calling tenant's frame capability table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrameHandle(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ThreadHandle(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RingHandle(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BlockHandle(pub u32);

/// Page permissions. Never empty, never writable and executable at once.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Perms(u8);

impl Perms {
    pub const R: u8 = 1;
    pub const W: u8 = 2;
    pub const X: u8 = 4;

    pub fn from_bits(bits: u64) -> Result<Perms, DecodeError> {
        let all = (Self::R | Self::W | Self::X) as u64;
        if bits & !all != 0 {
            return Err(DecodeError::UnknownPermBits);
        }
        if bits == 0 {
            return Err(DecodeError::NoPerms);
        }
        let bits = bits as u8;
        if bits & Self::W != 0 && bits & Self::X != 0 {
            return Err(DecodeError::WriteAndExecute);
        }
        Ok(Perms(bits))
    }

    pub fn bits(self) -> u8 {
        self.0
    }

    pub fn readable(self) -> bool {
        self.0 & Self::R != 0
    }

    pub fn writable(self) -> bool {
        self.0 & Self::W != 0
    }
}

/// A validated call. Every value here has passed the checks in [`CALLS`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Call {
    Map {
        va: VPage,
        frame: FrameHandle,
        perms: Perms,
    },
    Unmap {
        va: VPage,
    },
    Resume {
        thread: ThreadHandle,
    },
    TxPkt {
        ring: RingHandle,
        count: u32,
    },
    RxPkt {
        ring: RingHandle,
        max: u32,
    },
    BlkRead {
        dev: BlockHandle,
        lba: u64,
        sectors: u32,
        buf: VPage,
    },
}

impl Call {
    pub fn nr(&self) -> u64 {
        match self {
            Call::Map { .. } => 1,
            Call::Unmap { .. } => 2,
            Call::Resume { .. } => 3,
            Call::TxPkt { .. } => 4,
            Call::RxPkt { .. } => 5,
            Call::BlkRead { .. } => 6,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodeError {
    UnknownCall(u64),
    Misaligned,
    AddressOutOfRange,
    UnknownPermBits,
    NoPerms,
    WriteAndExecute,
    HandleOutOfRange,
    CountOutOfRange,
    LbaOverflow,
    /// Unused argument registers must be zero, so they can gain meaning later.
    ReservedNonZero,
}

/// Why the nucleus refused a well-formed call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Errno {
    BadHandle,
    NotOwner,
    AlreadyMapped,
    NotMapped,
    Busy,
}

/// Why `resume` returned control to the Sentry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TrapEvent {
    Syscall,
    PageFault,
    Exception,
    Preempted,
}

impl TrapEvent {
    pub fn code(self) -> u64 {
        match self {
            TrapEvent::Syscall => 1,
            TrapEvent::PageFault => 2,
            TrapEvent::Exception => 3,
            TrapEvent::Preempted => 4,
        }
    }
}

/// The nucleus side of the contract, for one calling tenant. Isolation must
/// hold for every implementation's behaviour on every input, so the trait only
/// fixes the shape. The meaning of the nucleus's operations is fixed by the
/// Lean model (`lean/HostAbi.lean`), which this older contract predates.
pub trait HostAbi {
    fn map(&mut self, va: VPage, frame: FrameHandle, perms: Perms) -> Result<(), Errno>;
    fn unmap(&mut self, va: VPage) -> Result<(), Errno>;
    /// Run a thread of tenant code until it traps. Register state lives in
    /// the thread's context page, not in the call.
    fn resume(&mut self, thread: ThreadHandle) -> Result<TrapEvent, Errno>;
    fn tx_pkt(&mut self, ring: RingHandle, count: u32) -> Result<u32, Errno>;
    fn rx_pkt(&mut self, ring: RingHandle, max: u32) -> Result<u32, Errno>;
    fn blk_read(
        &mut self,
        dev: BlockHandle,
        lba: u64,
        sectors: u32,
        buf: VPage,
    ) -> Result<(), Errno>;
}

/// Route a validated call to the implementation; the result goes back in x0.
pub fn dispatch<H: HostAbi>(h: &mut H, call: Call) -> Result<u64, Errno> {
    match call {
        Call::Map { va, frame, perms } => h.map(va, frame, perms).map(|()| 0),
        Call::Unmap { va } => h.unmap(va).map(|()| 0),
        Call::Resume { thread } => h.resume(thread).map(TrapEvent::code),
        Call::TxPkt { ring, count } => h.tx_pkt(ring, count).map(u64::from),
        Call::RxPkt { ring, max } => h.rx_pkt(ring, max).map(u64::from),
        Call::BlkRead {
            dev,
            lba,
            sectors,
            buf,
        } => h.blk_read(dev, lba, sectors, buf).map(|()| 0),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArgKind {
    /// Page-aligned user virtual address below 2^`VA_BITS`; decoded to a [`VPage`].
    VAddr,
    /// A 32-bit index into one of the caller's capability tables.
    Handle,
    Perms,
    /// An integer in `1..=max`.
    Count {
        max: u32,
    },
    /// A sector number; `lba + sectors` must not overflow.
    Lba,
}

#[derive(Clone, Copy, Debug)]
pub struct ArgSpec {
    pub name: &'static str,
    pub kind: ArgKind,
}

#[derive(Clone, Copy, Debug)]
pub struct CallSpec {
    pub nr: u64,
    pub name: &'static str,
    pub args: &'static [ArgSpec],
    /// What x0 holds on success.
    pub returns: &'static str,
}

const fn arg(name: &'static str, kind: ArgKind) -> ArgSpec {
    ArgSpec { name, kind }
}

pub const CALLS: &[CallSpec] = &[
    CallSpec {
        nr: 1,
        name: "map",
        args: &[
            arg("va", ArgKind::VAddr),
            arg("frame", ArgKind::Handle),
            arg("perms", ArgKind::Perms),
        ],
        returns: "unit",
    },
    CallSpec {
        nr: 2,
        name: "unmap",
        args: &[arg("va", ArgKind::VAddr)],
        returns: "unit",
    },
    CallSpec {
        nr: 3,
        name: "resume",
        args: &[arg("thread", ArgKind::Handle)],
        returns: "trap_event",
    },
    CallSpec {
        nr: 4,
        name: "tx_pkt",
        args: &[
            arg("ring", ArgKind::Handle),
            arg("count", ArgKind::Count { max: 256 }),
        ],
        returns: "count",
    },
    CallSpec {
        nr: 5,
        name: "rx_pkt",
        args: &[
            arg("ring", ArgKind::Handle),
            arg("max", ArgKind::Count { max: 256 }),
        ],
        returns: "count",
    },
    CallSpec {
        nr: 6,
        name: "blk_read",
        args: &[
            arg("dev", ArgKind::Handle),
            arg("lba", ArgKind::Lba),
            arg("sectors", ArgKind::Count { max: 256 }),
            arg("buf", ArgKind::VAddr),
        ],
        returns: "unit",
    },
];

pub fn spec_for(nr: u64) -> Option<&'static CallSpec> {
    CALLS.iter().find(|c| c.nr == nr)
}

fn check_arg(kind: ArgKind, raw: u64) -> Result<u64, DecodeError> {
    match kind {
        ArgKind::VAddr => {
            if raw & ((1 << PAGE_SHIFT) - 1) != 0 {
                Err(DecodeError::Misaligned)
            } else if raw >> VA_BITS != 0 {
                Err(DecodeError::AddressOutOfRange)
            } else {
                Ok(raw >> PAGE_SHIFT)
            }
        }
        ArgKind::Handle => {
            if raw > u32::MAX as u64 {
                Err(DecodeError::HandleOutOfRange)
            } else {
                Ok(raw)
            }
        }
        ArgKind::Perms => Perms::from_bits(raw).map(|p| p.bits() as u64),
        ArgKind::Count { max } => {
            if raw == 0 || raw > max as u64 {
                Err(DecodeError::CountOutOfRange)
            } else {
                Ok(raw)
            }
        }
        ArgKind::Lba => Ok(raw),
    }
}

/// Validate raw registers against [`CALLS`] and build the typed call.
pub fn decode(nr: u64, raw: [u64; ARG_REGS]) -> Result<Call, DecodeError> {
    let spec = spec_for(nr).ok_or(DecodeError::UnknownCall(nr))?;
    let mut a = [0u64; ARG_REGS];
    for (i, arg) in spec.args.iter().enumerate() {
        a[i] = check_arg(arg.kind, raw[i])?;
    }
    if raw[spec.args.len()..].iter().any(|&r| r != 0) {
        return Err(DecodeError::ReservedNonZero);
    }
    // Every value below was checked by `check_arg`, so the narrowing casts are exact.
    let call = match nr {
        1 => Call::Map {
            va: VPage(a[0]),
            frame: FrameHandle(a[1] as u32),
            perms: Perms(a[2] as u8),
        },
        2 => Call::Unmap { va: VPage(a[0]) },
        3 => Call::Resume {
            thread: ThreadHandle(a[0] as u32),
        },
        4 => Call::TxPkt {
            ring: RingHandle(a[0] as u32),
            count: a[1] as u32,
        },
        5 => Call::RxPkt {
            ring: RingHandle(a[0] as u32),
            max: a[1] as u32,
        },
        6 => {
            a[1].checked_add(a[2]).ok_or(DecodeError::LbaOverflow)?;
            Call::BlkRead {
                dev: BlockHandle(a[0] as u32),
                lba: a[1],
                sectors: a[2] as u32,
                buf: VPage(a[3]),
            }
        }
        _ => unreachable!("every number in CALLS has a constructor"),
    };
    Ok(call)
}

fn kind_json(kind: ArgKind) -> String {
    match kind {
        ArgKind::VAddr => format!(
            "{{\"type\": \"vaddr\", \"align\": {}, \"below\": \"2^{}\"}}",
            1u64 << PAGE_SHIFT,
            VA_BITS
        ),
        ArgKind::Handle => String::from("{\"type\": \"handle\", \"bits\": 32}"),
        ArgKind::Perms => String::from(
            "{\"type\": \"perms\", \"bits\": {\"r\": 1, \"w\": 2, \"x\": 4}, \"forbid\": [\"none\", \"w+x\"]}",
        ),
        ArgKind::Count { max } => format!("{{\"type\": \"count\", \"min\": 1, \"max\": {max}}}"),
        ArgKind::Lba => String::from("{\"type\": \"lba\", \"no_overflow_with\": \"sectors\"}"),
    }
}

/// Render [`CALLS`] as the canonical text of `abi/abi.json`.
pub fn contract_json() -> String {
    let mut out = String::from("{\n  \"abi\": \"host-abi\",\n  \"version\": 1,\n");
    out += &format!(
        "  \"registers\": {{\"call\": \"x0\", \"args\": \"x1..x{ARG_REGS}\", \"result\": \"x0\", \"unused_args\": \"must be zero\"}},\n"
    );
    out += "  \"calls\": [\n";
    for (ci, c) in CALLS.iter().enumerate() {
        out += &format!(
            "    {{\n      \"nr\": {},\n      \"name\": \"{}\",\n      \"args\": [",
            c.nr, c.name
        );
        if c.args.is_empty() {
            out += "],\n";
        } else {
            out += "\n";
            for (ai, a) in c.args.iter().enumerate() {
                let sep = if ai + 1 < c.args.len() { "," } else { "" };
                out += &format!(
                    "        {{\"name\": \"{}\", \"kind\": {}}}{sep}\n",
                    a.name,
                    kind_json(a.kind)
                );
            }
            out += "      ],\n";
        }
        let sep = if ci + 1 < CALLS.len() { "," } else { "" };
        out += &format!("      \"returns\": \"{}\"\n    }}{sep}\n", c.returns);
    }
    out += "  ]\n}\n";
    out
}
