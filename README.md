# gofers-keep

A multi-tenant container host where each tenant runs under its own gVisor
Sentry, on top of a small separation kernel (the nucleus), with a
machine-checked proof that tenants are isolated. The design is in
[docs/DESIGN.md](docs/DESIGN.md).

The Lean model follows the design: several cores, virtual CPUs, memory
overcommit with reclaim, shared image frames, and a noninterference theorem.
The Rust core in `nucleus/` implements the same operations, and `cargo test`
there compares it with the model after every operation.

The older parts are behind: the call contract and the Verus code cover six
calls (`map`, `unmap`, `resume`, `tx_pkt`, `rx_pkt`, `blk_read`) for one
address space per tenant, and are not connected to the core yet.

| Path | What it is | Status |
|---|---|---|
| `abi/abi.json` | Machine-readable contract, generated from `CALLS` and checked in | Drift-checked by a test |
| `contract/` | Rust crate: `CALLS`, table-driven `decode`, `Call`, the `HostAbi` trait, `dispatch` | `cargo test` passes |
| `contract/tests/isolation.rs` | Toy nucleus fuzzed with 200k random raw calls from other tenants; checks `Inv` and the victim's view after each call | Passes |
| `lean/HostAbi.lean` | Abstract model of the nucleus: `alloc`, `release`, `map`, `unmap`; per-core TLBs that the hardware fills and evicts at any time; the context switch; reclaim requests, stopping a tenant and taking its frames back; read-only image frames | Checked by Lean 4.36, no `sorry`, axioms `propext`, `Classical.choice` and `Quot.sound` only |
| `tools/lean_mutants.py` | Removes one check or step from the model at a time (16 mutants) and expects the proofs to fail | All 16 fail |
| `lean/Oracle.lean` | The model compiled to a program: reads operations, runs the model's `step`, prints the whole state after each | Built by `lake build` |
| `nucleus/` | Rust core: state and one operation in, new state and hardware effects out. `no_std`, no allocation, no `unsafe` | `cargo test` passes |
| `nucleus/tests/model.rs` | Runs 100k random operations through the core and through the oracle and compares the whole state after each one. Builds the oracle first, which rechecks the proofs if the model changed | Passes, about 5 s |
| `tools/core_mutants.py` | Puts one bug at a time into the core (15 mutants) and expects the comparison to fail | All 15 fail |
| `verus/nucleus.rs` | Nucleus state and `map`/`unmap` (one address space per tenant, no TLB or reverse map yet) with Verus specs for `Inv` and the per-call isolation lemma | Verified by Verus 0.2026.11.02; removing the ownership check in `map` makes it fail |

## Commands

```sh
cd contract && cargo test               # contract, decoder, isolation fuzz
cd contract && UPDATE_ABI=1 cargo test  # accept a reviewed contract change
cd nucleus && cargo test                # core against the Lean model; rechecks the proofs
cd lean && lake build                   # check the proofs, build the oracle
tools/lean_mutants.py                   # mutation tests for the model, about 1 min
tools/core_mutants.py                   # mutation tests for the core, about 1.5 min
~/.local/verus/verus verus/nucleus.rs   # check the Verus proofs
```

## The main Lean result

```lean
theorem noninterference {u} (ops ops' : List Op) {s s' : State} (h : Inv s) (h' : Inv s')
    (he : Eqv u s s') (hv : Valid s ops) (hv' : Valid s' ops')
    (hp : ops.filter (vis u) = ops'.filter (vis u)) :
    Eqv u (run s ops) (run s' ops')
```

`Eqv u s s'` says tenant `u` cannot tell the states `s` and `s'` apart: its
page tables, its TLB entries on every core, the frames it owns, the registers
of its virtual CPUs and its memory accounting are the same. Take two runs
that start in such states and contain the same operations visible to `u`.
Whatever the other tenants hold and do in the two runs, `u` cannot tell the
final states apart.

The operations visible to `u` are its own calls and code, the policy's
decisions about `u` (when its virtual CPUs run, whether an allocation
succeeds, how many frames it is asked to return, whether it is stopped), and
image loads. Those decisions are the only way other tenants' behaviour
reaches `u`; the theorem does not limit what they reveal.

Further results:

| Theorem | Statement |
|---|---|
| `unaffected`, `reads_unaffected` | Operations `u` does not see change nothing `u` can observe or read |
| `reads_determined`, `regs_determined` | What `u` loads from memory and reads from registers is the same in both runs |
| `reach_owned` | A translation, cached or not, reaches only a frame of its own tenant, or read-only a frame of an image that tenant was granted |
| `free_unreachable` | No translation reaches a free frame, so there is no use after `release` or `reap` |
| `stop_above_floor`, `keeps_frames` | A tenant at or below its floor is never stopped, and a tenant loses a frame only by releasing it or by being stopped |

`Inv` has four parts: every mapping points at a frame its holder may map that
way, every TLB entry on every core agrees with the page table, the reverse
map lists every mapping of a frame, and frames are only asked back from above
the floor.

Mutation tests: for some mutants the first error is in a helper lemma whose
proof script no longer fits, not in the theorem that is actually violated.
In all 16 cases a stated theorem is false for the mutant.

## Not modelled yet

- Everything above in the call contract and the Verus code.
- A proof that the core matches the model. Today they are compared by
  testing, over a small universe (3 tenants, 8 frames, 2 cores).
- Counting. The model trusts the nucleus's count of a tenant's frames, and
  does not prove that a tenant below its floor can always allocate (that
  needs the sum of floors to fit in memory).
- Image contents are public in the theorem. `reach_owned` restricts mapping
  an image to tenants with a grant, but nothing states that a tenant without
  a grant learns nothing about the image.
- Registers are one value per core, so a context switch that restores some
  registers and not others cannot be expressed.
- Time. When a reclaim deadline has passed is the policy's decision.
- Atomicity. Each call is one step; the lock, and page-table changes being
  single stores, are assumptions.
- TLB details: the model's TLB is tagged by tenant and address space, so it
  assumes ASIDs are never shared or rebound without a flush. It has no cached
  intermediate walk entries, and `unmap` invalidates all cores synchronously.
- That `release` succeeds once a frame is unmapped everywhere, and a bound
  on reverse-map size, which an allocation-free nucleus needs.
- Tenant creation and teardown. Limits, floors and grants are fixed.
- Upcalls, `wait` and `kick`.
- Capability tables (handle to frame lookup) as part of the state.
- `resume`, the packet rings and `blk_read`: the shared-memory rings need the
  tenant modelled as writing concurrently while the nucleus reads.
