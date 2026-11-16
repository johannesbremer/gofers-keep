# gofers-keep

A multi-tenant container host where each tenant runs under its own gVisor
Sentry, on top of a small nucleus that only provides what gVisor leaves out,
with a machine-checked proof that tenants are isolated. Background and the
decisions so far are in [docs/DESIGN.md](docs/DESIGN.md).

The current proof of concept covers the contract between a tenant's Sentry
and the nucleus for six calls (`map`, `unmap`, `resume`, `tx_pkt`, `rx_pkt`,
`blk_read`), with isolation proofs for `map` and `unmap`.

| Path | What it is | Status |
|---|---|---|
| `abi/abi.json` | Machine-readable contract, generated from `CALLS` and checked in | Drift-checked by a test |
| `contract/` | Rust crate: `CALLS`, table-driven `decode`, `Call`, the `HostAbi` trait, `dispatch` | `cargo test` passes |
| `contract/tests/isolation.rs` | Toy nucleus fuzzed with 200k random raw calls from other tenants; checks `Inv` and the victim's view after each call | Passes |
| `lean/HostAbi.lean` | Abstract model: `map`, `unmap`, MMU loads/stores, control-plane `assign`; noninterference over arbitrary interleavings | Checked by Lean 4.36, no `sorry`, axioms `propext` and `Quot.sound` only |
| `verus/nucleus.rs` | Nucleus state and `map`/`unmap` with Verus specs for `Inv` and the per-call isolation lemma | Verified by Verus 0.2026.11.02; removing the ownership check in `map` makes it fail |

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
    (hu : ∀ op ∈ ops, u ≠ op.actor) (v : VPage) :
    tenantRead (run s ops) u v = tenantRead s u v
```

Starting from any state satisfying `Inv`, no sequence of `map`, `unmap`,
tenant stores and control-plane `assign` by actors other than `u` changes
what `u` reads.

## Not modelled yet

- Returning frames to the free pool (`release`), which needs map counts or
  reverse maps, and TLB invalidation before a frame changes owner. This is
  where use-after-free bugs live, so it should come next.
- Capability tables (handle to frame lookup) as part of the state.
- `resume`, the packet rings and `blk_read`: the shared-memory rings need the
  tenant modelled as writing concurrently while the nucleus reads.
- Several address spaces per tenant, and multiple cores.
- Connecting the Lean model to the Verus code, or to the compiled binary.
  Today the Verus specs match the Lean model by inspection only.
