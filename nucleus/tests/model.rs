//! Differential test of the Rust core against the Lean model.
//!
//! Random operations run through [`Nucleus::step`] and a simulated machine
//! (TLBs, frame contents, register files). The same operations go to the
//! `oracle` program, which is the Lean model compiled (`lean/Oracle.lean`).
//! After every operation both sides print their whole state, and the lines
//! must be equal.
//!
//! The test builds the oracle with `lake build`, which also rechecks the
//! model's proofs when the model has changed. So `cargo test` fails if the
//! code and the model disagree, or if the model no longer satisfies its
//! theorems.

use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::Command;

use nucleus::{
    Data, Hw, Loc, NAS, NCORES, NFRAMES, NIMAGES, NPAGES, NTENANTS, NVCPUS, Nucleus, Op, Owner,
    Perms, Pte, Refused, Regs,
};

type Tlb = [[[Option<Pte>; NPAGES]; NAS]; NTENANTS];

/// The hardware the core runs on: what the model keeps in `mem`, `tlb` and
/// `creg`.
struct Machine {
    mem: [Data; NFRAMES],
    tlb: [Tlb; NCORES],
    creg: [Regs; NCORES],
}

impl Hw for Machine {
    fn zero_frame(&mut self, f: usize) {
        self.mem[f] = 0;
    }

    fn write_frame(&mut self, f: usize, d: Data) {
        self.mem[f] = d;
    }

    fn tlb_invalidate(&mut self, l: Loc) {
        for tlb in &mut self.tlb {
            tlb[l.t][l.a][l.v] = None;
        }
    }

    fn read_regs(&self, c: usize) -> Regs {
        self.creg[c]
    }

    fn load_regs(&mut self, c: usize, r: Regs) {
        self.creg[c] = r;
    }
}

/// One step of a trace: an operation of the core, or something the hardware
/// does on its own while running tenant code.
#[derive(Clone, Copy, Debug)]
enum Event {
    Core(Op),
    Write { c: usize, l: Loc, d: Data },
    Compute { t: usize, c: usize, r: Regs },
    TlbFill { c: usize, l: Loc },
    TlbEvict { c: usize, l: Loc },
}

struct System {
    n: Nucleus,
    m: Machine,
}

impl System {
    fn new(
        limit: [u32; NTENANTS],
        floor: [u32; NTENANTS],
        grant: [[bool; NIMAGES]; NTENANTS],
    ) -> System {
        System {
            n: Nucleus::new(limit, floor, grant),
            m: Machine {
                mem: [0; NFRAMES],
                tlb: [[[[None; NPAGES]; NAS]; NTENANTS]; NCORES],
                creg: [0; NCORES],
            },
        }
    }

    fn apply(&mut self, ev: Event) -> Result<(), Refused> {
        match ev {
            Event::Core(op) => return self.n.step(op, &mut self.m),
            Event::Write { c, l, d } => {
                let e = self.m.tlb[c][l.t][l.a][l.v].or(self.n.pte(l));
                if let Some(e) = e
                    && e.perms.w
                {
                    self.m.mem[e.frame] = d;
                }
            }
            Event::Compute { t, c, r } => {
                if matches!(self.n.cur(c), Some((t1, _)) if t1 == t) {
                    self.m.creg[c] = r;
                }
            }
            Event::TlbFill { c, l } => self.m.tlb[c][l.t][l.a][l.v] = self.n.pte(l),
            Event::TlbEvict { c, l } => self.m.tlb[c][l.t][l.a][l.v] = None,
        }
        Ok(())
    }

    /// The whole state as one line, in the format of `Oracle.dump`.
    fn dump(&self) -> String {
        let locs = all_locs();
        let pte = |e: Option<Pte>| match e {
            None => "-".to_string(),
            Some(e) => {
                let p = e.perms;
                let (r, w, x) = (
                    if p.r { "r" } else { "" },
                    if p.w { "w" } else { "" },
                    if p.x { "x" } else { "" },
                );
                format!("{}:{r}{w}{x}", e.frame)
            }
        };
        let frames = |f: &dyn Fn(usize) -> String| commas((0..NFRAMES).map(f));
        let tenants = |f: &dyn Fn(usize) -> String| commas((0..NTENANTS).map(f));
        let mut s = String::new();
        let owner = frames(&|f| match self.n.owner(f) {
            Owner::Free => "F".to_string(),
            Owner::Tenant(t) => format!("T{t}"),
            Owner::Image(i) => format!("I{i}"),
        });
        // The core keeps a count, not a list: derive the list from the tables.
        let rmap = frames(&|f| {
            let maps: Vec<String> = locs
                .iter()
                .filter(|&&l| self.n.pte(l).is_some_and(|e| e.frame == f))
                .map(|l| format!("{}.{}.{}", l.t, l.a, l.v))
                .collect();
            maps.join("+")
        });
        write!(s, "owner={owner}").unwrap();
        write!(s, " mem={}", frames(&|f| self.m.mem[f].to_string())).unwrap();
        write!(s, " rmap={rmap}").unwrap();
        write!(s, " nmap={}", frames(&|f| self.n.nmap(f).to_string())).unwrap();
        write!(s, " used={}", tenants(&|t| self.n.used(t).to_string())).unwrap();
        write!(s, " debt={}", tenants(&|t| self.n.debt(t).to_string())).unwrap();
        let stopped = tenants(&|t| (self.n.stopped(t) as u8).to_string());
        write!(s, " stopped={stopped}").unwrap();
        write!(
            s,
            " pt={}",
            commas(locs.iter().map(|&l| pte(self.n.pte(l))))
        )
        .unwrap();
        let tlb: Vec<String> = (0..NCORES)
            .map(|c| commas(locs.iter().map(|l| pte(self.m.tlb[c][l.t][l.a][l.v]))))
            .collect();
        write!(s, " tlb={}", tlb.join("/")).unwrap();
        let cur = commas((0..NCORES).map(|c| match self.n.cur(c) {
            None => "-".to_string(),
            Some((t, k)) => format!("{t}.{k}"),
        }));
        write!(s, " cur={cur}").unwrap();
        let creg = commas((0..NCORES).map(|c| self.m.creg[c].to_string()));
        write!(s, " creg={creg}").unwrap();
        let saved: Vec<String> = (0..NTENANTS)
            .map(|t| {
                commas((0..NVCPUS).map(|k| match self.n.saved(t, k) {
                    None => "-".to_string(),
                    Some(r) => r.to_string(),
                }))
            })
            .collect();
        write!(s, " saved={}", saved.join("/")).unwrap();
        s
    }
}

fn commas(xs: impl Iterator<Item = String>) -> String {
    xs.collect::<Vec<_>>().join(",")
}

fn all_locs() -> Vec<Loc> {
    let mut v = Vec::new();
    for t in 0..NTENANTS {
        for a in 0..NAS {
            for p in 0..NPAGES {
                v.push(Loc { t, a, v: p });
            }
        }
    }
    v
}

/// An event in the oracle's input syntax (`Oracle.parseOp`).
fn line(ev: Event) -> String {
    let b = |x: bool| x as u8;
    match ev {
        Event::Core(Op::Alloc { t, f }) => format!("alloc {t} {f}"),
        Event::Core(Op::Release { t, f }) => format!("release {t} {f}"),
        Event::Core(Op::Map { l, f, p }) => {
            format!(
                "map {} {} {} {f} {} {} {}",
                l.t,
                l.a,
                l.v,
                b(p.r),
                b(p.w),
                b(p.x)
            )
        }
        Event::Core(Op::Unmap { l }) => format!("unmap {} {} {}", l.t, l.a, l.v),
        Event::Core(Op::Preempt { t, c }) => format!("preempt {t} {c}"),
        Event::Core(Op::Dispatch { c, t, k }) => format!("dispatch {c} {t} {k}"),
        Event::Core(Op::ReclaimReq { t, n }) => format!("reclaim_req {t} {n}"),
        Event::Core(Op::Stop { t }) => format!("stop {t}"),
        Event::Core(Op::Reap { t, f }) => format!("reap {t} {f}"),
        Event::Core(Op::ImgLoad { i, f, d }) => format!("img_load {i} {f} {d}"),
        Event::Write { c, l, d } => format!("write {} {c} {} {} {d}", l.t, l.a, l.v),
        Event::Compute { t, c, r } => format!("compute {t} {c} {r}"),
        Event::TlbFill { c, l } => format!("tlb_fill {c} {} {} {}", l.t, l.a, l.v),
        Event::TlbEvict { c, l } => format!("tlb_evict {c} {} {} {}", l.t, l.a, l.v),
    }
}

/// Position of a core operation in the coverage table.
fn kind(op: Op) -> usize {
    match op {
        Op::Alloc { .. } => 0,
        Op::Release { .. } => 1,
        Op::Map { .. } => 2,
        Op::Unmap { .. } => 3,
        Op::Preempt { .. } => 4,
        Op::Dispatch { .. } => 5,
        Op::ReclaimReq { .. } => 6,
        Op::Stop { .. } => 7,
        Op::Reap { .. } => 8,
        Op::ImgLoad { .. } => 9,
    }
}

const KINDS: [&str; 10] = [
    "alloc",
    "release",
    "map",
    "unmap",
    "preempt",
    "dispatch",
    "reclaim_req",
    "stop",
    "reap",
    "img_load",
];

struct XorShift(u64);

impl XorShift {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn flip(&mut self) -> bool {
        self.next() & 1 == 1
    }

    fn loc(&mut self) -> Loc {
        Loc {
            t: self.below(NTENANTS),
            a: self.below(NAS),
            v: self.below(NPAGES),
        }
    }

    /// A random event inside the core's sizes. Tenant, frame and page are
    /// independent, so many events are ones the core has to refuse.
    fn event(&mut self) -> Event {
        let (t, f, c) = (
            self.below(NTENANTS),
            self.below(NFRAMES),
            self.below(NCORES),
        );
        let l = self.loc();
        let p = Perms {
            r: self.flip(),
            w: self.flip(),
            x: self.flip(),
        };
        match self.below(200) {
            0..30 => Event::Core(Op::Alloc { t, f }),
            30..50 => Event::Core(Op::Release { t, f }),
            50..85 => Event::Core(Op::Map { l, f, p }),
            85..105 => Event::Core(Op::Unmap { l }),
            105..117 => Event::Core(Op::Preempt { t, c }),
            117..132 => Event::Core(Op::Dispatch {
                c,
                t,
                k: self.below(NVCPUS),
            }),
            132..140 => Event::Core(Op::ReclaimReq {
                t,
                n: self.below(3) as u32,
            }),
            140..145 => Event::Core(Op::Stop { t }),
            145..155 => Event::Core(Op::Reap { t, f }),
            155..157 => Event::Core(Op::ImgLoad {
                i: self.below(NIMAGES),
                f,
                d: self.next(),
            }),
            157..172 => Event::Write {
                c,
                l,
                d: self.next(),
            },
            172..180 => Event::Compute {
                t,
                c,
                r: self.next(),
            },
            180..192 => Event::TlbFill { c, l },
            _ => Event::TlbEvict { c, l },
        }
    }
}

/// Build the oracle and run it on a trace file.
fn run_oracle(trace: &str) -> Vec<String> {
    let lean = std::env::var_os("HOSTABI_LEAN_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../lean"));
    let build = Command::new("lake")
        .args(["build", "oracle"])
        .current_dir(&lean)
        .output()
        .expect("cannot run `lake`; the link to the Lean model needs Lean installed");
    assert!(
        build.status.success(),
        "the Lean model does not build:\n{}{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("trace.txt");
    std::fs::write(&path, trace).unwrap();
    let out = Command::new(lean.join(".lake/build/bin/oracle"))
        .arg(&path)
        .output()
        .expect("cannot run the oracle");
    assert!(
        out.status.success(),
        "the oracle rejected the trace: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout)
        .unwrap()
        .lines()
        .map(String::from)
        .collect()
}

/// The fields of two state lines that differ.
fn differing_fields(code: &str, model: &str) -> String {
    let mut out = String::new();
    for (a, b) in code.split(' ').zip(model.split(' ')) {
        if a != b {
            writeln!(out, "  code:  {a}\n  model: {b}").unwrap();
        }
    }
    out
}

const EPISODES: usize = 250;
const EVENTS_PER_EPISODE: usize = 400;

#[test]
fn core_and_model_agree_after_every_operation() {
    let mut rng = XorShift(0x9e37_79b9_7f4a_7c15);
    let mut trace = String::new();
    // For each event: its oracle line, and the code's state after it.
    let mut expected: Vec<(String, String)> = Vec::new();
    let mut accepted = [0usize; KINDS.len()];
    let mut refused = [0usize; KINDS.len()];

    for _ in 0..EPISODES {
        let limit: [u32; NTENANTS] = std::array::from_fn(|_| 1 + rng.below(5) as u32);
        let floor: [u32; NTENANTS] = std::array::from_fn(|_| rng.below(3) as u32);
        let grant: [[bool; NIMAGES]; NTENANTS] =
            std::array::from_fn(|_| std::array::from_fn(|_| rng.flip()));
        writeln!(
            trace,
            "cfg {NTENANTS} {NFRAMES} {NCORES} {NVCPUS} {NAS} {NPAGES} {NIMAGES}"
        )
        .unwrap();
        for t in 0..NTENANTS {
            writeln!(trace, "limit {t} {}", limit[t]).unwrap();
            writeln!(trace, "floor {t} {}", floor[t]).unwrap();
            for i in (0..NIMAGES).filter(|&i| grant[t][i]) {
                writeln!(trace, "grant {t} {i}").unwrap();
            }
        }
        let mut sys = System::new(limit, floor, grant);
        for _ in 0..EVENTS_PER_EPISODE {
            let ev = rng.event();
            let before = sys.dump();
            let result = sys.apply(ev);
            let after = sys.dump();
            if let Event::Core(op) = ev {
                match result {
                    Ok(()) => accepted[kind(op)] += 1,
                    Err(_) => {
                        refused[kind(op)] += 1;
                        assert_eq!(before, after, "refused, but changed the state: {ev:?}");
                    }
                }
            }
            writeln!(trace, "{}", line(ev)).unwrap();
            expected.push((line(ev), after));
        }
    }

    let model = run_oracle(&trace);
    assert_eq!(
        model.len(),
        expected.len(),
        "the oracle printed a different number of states"
    );
    for (i, ((op, code), model)) in expected.iter().zip(&model).enumerate() {
        assert!(
            code == model,
            "code and model disagree after event {} of episode {} (`{op}`):\n{}",
            i % EVENTS_PER_EPISODE,
            i / EVENTS_PER_EPISODE,
            differing_fields(code, model)
        );
    }

    // The comparison means little if the random events rarely get anywhere.
    for (k, name) in KINDS.iter().enumerate() {
        println!(
            "{name:12} accepted {:6}  refused {:6}",
            accepted[k], refused[k]
        );
    }
    for (k, name) in KINDS.iter().enumerate() {
        assert!(
            accepted[k] >= 100,
            "`{name}` was accepted only {} times",
            accepted[k]
        );
        assert!(
            refused[k] >= 100,
            "`{name}` was refused only {} times",
            refused[k]
        );
    }
}

#[test]
fn operations_outside_the_sizes_are_refused() {
    let mut rng = XorShift(0x2545_f491_4f6c_dd1d);
    let mut sys = System::new([4; NTENANTS], [1; NTENANTS], [[true; NIMAGES]; NTENANTS]);
    let mut out_of_range = 0;
    for _ in 0..20_000 {
        let mut wild = |n: usize| {
            if rng.below(4) == 0 {
                n + rng.below(1 << 20)
            } else {
                rng.below(n)
            }
        };
        let (t, f, c) = (wild(NTENANTS), wild(NFRAMES), wild(NCORES));
        let l = Loc {
            t: wild(NTENANTS),
            a: wild(NAS),
            v: wild(NPAGES),
        };
        let (k, i) = (wild(NVCPUS), wild(NIMAGES));
        let p = Perms {
            r: true,
            w: rng.flip(),
            x: false,
        };
        let op = match rng.below(10) {
            0 => Op::Alloc { t, f },
            1 => Op::Release { t, f },
            2 => Op::Map { l, f, p },
            3 => Op::Unmap { l },
            4 => Op::Preempt { t, c },
            5 => Op::Dispatch { c, t, k },
            6 => Op::ReclaimReq {
                t,
                n: u32::MAX - rng.below(3) as u32,
            },
            7 => Op::Stop { t },
            8 => Op::Reap { t, f },
            _ => Op::ImgLoad { i, f, d: 1 },
        };
        let before = sys.dump();
        let result = sys.n.step(op, &mut sys.m);
        if !op.in_range() {
            out_of_range += 1;
            assert_eq!(result, Err(Refused::OutOfRange), "{op:?}");
        }
        if result.is_err() {
            assert_eq!(before, sys.dump(), "refused, but changed the state: {op:?}");
        }
    }
    assert!(out_of_range > 5_000);
}
