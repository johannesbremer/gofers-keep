# gofers-keep

A multi-tenant container host where each tenant runs under its own gVisor
Sentry, on top of a small separation kernel (the nucleus), with a
machine-checked proof that tenants are isolated. The design is in
[docs/DESIGN.md](docs/DESIGN.md).

The current proof of concept covers the contract between a tenant's Sentry
and the nucleus for six calls (`map`, `unmap`, `resume`, `tx_pkt`, `rx_pkt`,
`blk_read`), with isolation proofs for `map` and `unmap`. The Lean model is
ahead of the code: it also has `release`, a TLB, and several address spaces
per tenant. The design is ahead of both: see "Not modelled yet".

| Path | What it is | Status |
|---|---|---|
| `abi/abi.json` | Machine-readable contract, generated from `CALLS` and checked in | Drift-checked by a test |
| `contract/` | Rust crate: `CALLS`, table-driven `decode`, `Call`, the `HostAbi` trait, `dispatch` | `cargo test` passes |
| `contract/tests/isolation.rs` | Toy nucleus fuzzed with 200k random raw calls from other tenants; checks `Inv` and the victim's view after each call | Passes |
| `lean/HostAbi.lean` | Abstract model: `map`, `unmap` (with TLB invalidation), `release` (checked against a reverse map), MMU loads/stores through a TLB that the hardware fills and evicts at any time, several address spaces per tenant, control-plane `assign`; no use after free, and noninterference over arbitrary interleavings | Checked by Lean 4.36, no `sorry`, axioms `propext` and `Quot.sound` only; dropping the TLB invalidation in `unmap`, the reverse-map check in `release`, the reverse-map update in `map`, or `map`'s already-mapped check makes it fail |
| `verus/nucleus.rs` | Nucleus state and `map`/`unmap` (one address space per tenant, no TLB or reverse map yet) with Verus specs for `Inv` and the per-call isolation lemma | Verified by Verus 0.2026.11.02; removing the ownership check in `map` makes it fail |

## Commands

```sh
cd contract && cargo test               # contract, decoder, isolation fuzz
cd contract && UPDATE_ABI=1 cargo test  # accept a reviewed contract change
cd lean && lean HostAbi.lean            # check the proofs
~/.local/verus/verus verus/nucleus.rs   # check the Verus proofs
```

## The main Lean result

```lean
theorem reads_unaffected {s : State} (h : Inv s) {u} (ops : List Op)
    (hu : ∀ op ∈ ops, u ≠ op.actor) (a : AsIdx) (v : VPage) :
    tenantRead (run s ops) u a v = tenantRead s u a v
```

Starting from any state satisfying `Inv`, no sequence of `map`, `unmap`,
`release`, tenant stores, TLB fills and evictions, and control-plane `assign`
by actors other than `u` changes what `u` reads in any of its address spaces.
Because `u` is arbitrary, this covers use after free in both directions: a
tenant that released a frame cannot read or write it after it is reassigned.
`free_unreachable` states the direct form: under `Inv`, no translation,
cached or not, reaches a frame in the free pool.

`Inv` has three parts: every page-table entry points at a frame owned by the
tenant holding it, every TLB entry agrees with the current page table, and the
reverse map lists every mapping of a frame.

## Not modelled yet

- Most of the current design: several cores with one TLB each, vCPUs with
  register state and the context switch, `alloc` and memory reclaim with
  reserved floors, shared image frames, upcalls, and the confidentiality
  theorem. `reads_unaffected` states integrity only, and it will not hold
  as written once other tenants' memory use can cause a reclaim.
- `release`, the reverse map, the TLB and several address spaces in the
  contract, the fuzzer and the Verus code (they are in the Lean model only).
- TLB details: the model's TLB is tagged by tenant and address space, so it
  assumes ASIDs/VMIDs are never shared or recycled without a flush. It has no
  cached intermediate walk entries, and `unmap` invalidates synchronously
  (one non-preemptible call on the tenant's own core). Batched or deferred
  invalidation would need pending-invalidation state. `map` refuses to replace
  a live entry, so break-before-make is respected by construction.
- That `release` succeeds once a frame is unmapped everywhere. The proof only
  needs the reverse map to list every mapping, not that it lists nothing
  else, so stale entries would block `release` without breaking isolation.
  Also a bound on reverse-map size, which an allocation-free nucleus needs.
- Capability tables (handle to frame lookup) as part of the state.
- `resume`, the packet rings and `blk_read`: the shared-memory rings need the
  tenant modelled as writing concurrently while the nucleus reads.
- Connecting the Lean model to the Verus code, or to the compiled binary.
  Today the Verus specs match the Lean model by inspection only.
