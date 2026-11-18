# Design notes

State of the design as of 2026-11-17. The starting point was Google
DeepMind's AlphaProof Code paper, which proved Signal's security properties
against the compiled AArch64 binary of libsignal in Lean.

## Goal

A host that runs many customers' Docker images side by side, in the way
Joyent ran them in Zones, with a machine-checked proof that no tenant can
escape its sandbox. A host runs more tenants than it has cores and promises
more memory than it has.

## Layers

```
 tenant applications          untrusted   EL0, one address space per process
 gVisor Sentry (runsc)        untrusted   EL0, implements Linux for the applications
 shim                         untrusted   EL0, implements Linux for the Sentry
 ─────────────────────────────────────────────────────────────────────────────
 nucleus                      proven      EL1, about ten calls
 cloud hypervisor, hardware   trusted
```

Everything above the line belongs to one tenant, and compromising it only
gets an attacker that tenant. The proof covers the nucleus alone.

- **Nucleus.** A separation kernel. It gives each tenant virtual CPUs,
  frames, address spaces and I/O queues, and nothing shaped like Linux. It
  only has to be proven isolating, not correct for the tenant: a bug that
  breaks one tenant's own Sentry is not a security bug.
- **Shim.** The Sentry is a Linux program and makes about 37 Linux syscalls
  of its own (27 for the Go runtime, 10 for Sentry services; see
  [gvisor-host-syscalls.md](gvisor-host-syscalls.md)). The nucleus hands
  each of them back to a handler in the tenant, and the shim there emulates
  them: threads, futex, signals, epoll, timers, memory mappings. Unmodified
  `runsc` binaries run, so upstream gVisor can be followed without changes
  to proven code. If measurements show the extra trap matters, the Go
  runtime can later be ported to call the shim directly.
- **gVisor platform.** Tenant applications run on a new gVisor platform
  package built on the nucleus calls. gVisor's `AddressSpace.MapFile`/`Unmap`
  and `Context.Switch` become `map`, `unmap` and `resume`.
- **gVisor configuration.** The nucleus platform, directfs off, netstack on
  the nucleus packet queue (no hostinet), rootfs from read-only image layers
  with a writable overlay, no GPU/TPU/RDMA proxies, no profiling, release
  build without cgo.

## What the proof will say

| Guarantee | Covered |
|---|---|
| Integrity: no tenant can change another's memory, registers or device data | Yes, for any interleaving on any number of cores |
| Confidentiality of stored state: no tenant can read another's data, including what is left in reused frames and registers | Yes |
| A tenant's view depends only on its own actions, when it was scheduled, and how much memory it was asked to return | Yes; this is the exact statement of what leaks |
| A tenant never drops below its reserved floor of frames | Yes |
| Every nucleus call finishes in a bounded number of steps | Yes |
| Timing and memory-pressure channels | No. Other tenants' load changes when a tenant runs and how much memory it must return |
| Cache and branch-predictor channels | No. They are outside any model of the instruction set |
| Availability beyond the floor and the bound on calls | No |

The first three rows are one two-run statement: two states that look the
same to a tenant keep looking the same to it, whatever the other tenants do.
The Lean model proves it as `noninterference`. The floor row is proven in
part: a tenant at or below its floor is never stopped and never loses a
frame, but not yet that it can always allocate up to its floor.

## Nucleus interface

The target is about ten calls. Today's contract has six of them (`map`,
`unmap`, `resume`, `tx_pkt`, `rx_pkt`, `blk_read`).

| Group | Calls | Notes |
|---|---|---|
| Memory | `alloc`, `release`, `map`, `unmap` | `alloc` returns a zeroed frame or fails. `map` takes an address-space slot. `unmap` invalidates the TLB on all cores before it returns. `release` needs the frame to be unmapped everywhere |
| Virtual CPUs | `resume`, `wait`, `kick` | `resume` enters a register state in one of the tenant's address spaces. `wait` idles the vCPU until an event or a deadline. `kick` wakes another vCPU of the same tenant |
| Upcalls | (from nucleus to tenant) | Syscalls, faults and timer expiry in tenant code, and requests to return memory, arrive at a handler the tenant registered |
| I/O | packet ring, block slice, console | Shared-memory rings; the nucleus reads each ring entry once and validates it |

Thread scheduling, futexes, signals and page-fault policy are not in this
list because the shim builds them from these calls.

## Resources

- **Cores.** The nucleus schedules vCPUs onto cores and can take a core
  away at any instruction with a timer interrupt. Each tenant has a fixed
  number of vCPUs and schedules its own threads onto them. Which vCPU runs
  next is policy and not in the proof; the proof needs that the chosen vCPU
  gets exactly its own state back. A tenant can be given dedicated cores by
  policy.
- **Context switch.** Every register a tenant can read or write is saved
  and restored per vCPU: general, FP/SIMD/SVE, thread-ID,
  pointer-authentication keys, debug and performance-counter registers,
  timer state. Nothing of one tenant is left for the next.
- **Memory.** Frames are handed out by `alloc`, which the shim calls on
  first touch. Each tenant has a limit and a reserved floor; the sum of
  limits can exceed the host's memory, the sum of floors cannot. Both are
  set by the control plane.
- **Reclaim.** Tenants page themselves. Under pressure the nucleus asks a
  tenant above its floor to return a number of frames by a deadline. The
  Sentry chooses them and may swap to its own block slice. A tenant that
  does not comply is stopped. The nucleus never moves tenant data, so no
  swap code is trusted.
- **Shared frames.** Tenants that use the same image layer (same digest)
  map the same frames. These frames are never writable and never released
  by a tenant. Pages are never merged by content. A tenant can be given
  private copies by policy.
- **Address spaces.** A tenant has a fixed number of address-space slots:
  one for its Sentry and shim, the rest for application processes.

## Concurrency

- Every nucleus call is atomic: it runs to completion under a lock and
  cannot be preempted. The proofs are therefore sequential. Tenant code on
  other cores is modelled as arbitrary interleaved steps.
- Nucleus state is partitioned: one part per tenant, plus the free-frame
  pool and the image frames. A tenant's call touches only its own part and
  the pool. The first implementation uses one global lock; the partition
  lets it become one lock per tenant without changing the model.
- Other cores walk page tables while a call runs, so every page-table
  change is a single 64-bit store, and `map` never replaces a live entry.
- No software transactional memory. Page-table writes and TLB invalidations
  cannot be rolled back, and retries are unbounded. Its discipline is kept:
  see the next section.

## How the nucleus is built

- Rust, no dynamic allocation, no unbounded loops.
- **Pure core, thin shell.** The core is a state machine in safe Rust:
  state and event in, new state and a list of hardware effects out. The
  shell is trap entry, register save and restore, page-table stores and TLB
  invalidation.
- **Check, then commit.** A call first checks everything without changing
  state, then commits without being able to fail. A failed call changes
  nothing.
- **Tenant memory is untrusted data.** It is reachable only through a type
  that copies a value once and validates it. The nucleus keeps none of its
  own data where a tenant can write.
- **No foreign data mapped.** The nucleus maps only the current tenant's
  frames, not all physical memory, so a speculative leak inside it has
  nothing of another tenant to read.
- **Scrubbing is in the types.** `alloc` accepts only frames typed as
  zeroed.
- **Policy outside the checks.** Scheduling and reclaim choices are made by
  a policy layer. The nucleus checks every choice against the invariant, so
  the policy layer is not security-critical.
- **One contract table.** It generates the decoder and a checked-in
  `abi.json`, with a drift check in CI.

## Proof stack

| Part | Method |
|---|---|
| Model and security theorems | Lean (`lean/HostAbi.lean`) |
| Nucleus core against the model | Proven with Aeneas, and tested on every `cargo test` (see below) |
| Nucleus shell | Machine-code proofs in the paper's style. Needs a privileged AArch64 model (EL1, system registers, page-table walk, TLB rules), validated against Arm's ASL and Sail |
| Shim, platform, gVisor | Not proven. Tested with gVisor's own test suites |

### Keeping model and code together

A mistake in the model or in the code has to show up in the ordinary
edit-and-test loop, not in a later proof pass.

- **One command.** `cargo test` in `nucleus/` builds the Lean model, which
  rechecks its proofs if it changed, and then compares the core with it.
- **The model is the oracle.** `lean/Oracle.lean` compiles the model's own
  `step`, the definition the theorems are about, into a program. The test
  runs 100k random operations through the core and through that program and
  compares the whole state after each one. A hardware simulator in the test
  plays the TLBs, frame contents and register files.
- **Both directions.** A change to the model that the code does not follow
  fails the same test as a bug in the code.
- **The check is checked.** `tools/core_mutants.py` puts one bug at a time
  into the core and expects the comparison to fail; `tools/lean_mutants.py`
  removes one check at a time from the model and expects the proofs to fail.
- **What the test adds to the proof.** It runs in seconds, where the proof
  takes minutes, and it exercises the compiled Rust, not its translation.
  The core differs from the model on purpose in three places, listed at the
  top of `nucleus/src/lib.rs`: fixed sizes, a mapping count in place of a
  reverse list, and hardware state behind a trait.

The core is also proven against the model (decided 2026-11-18, done for the
current core). Aeneas translates the safe Rust of the core into Lean
(`refinement/Nucleus/`, generated and checked in). The model's `step` is the
specification of the core directly, with no second copy of the specs:

- For every operation, the Rust function does not panic and ends in a state
  related to the model's operation (`refinement/Refinement/`, one file per
  operation). The relation `Sim` between core state, hardware state and model
  state is in `Basic.lean`.
- `run_spec` lifts this to whole runs, with steps of the hardware (tenant
  stores, register changes, TLB fills and evictions) interleaved.
- `core_noninterference` is the model's noninterference theorem for the Rust
  core. That the security theorems hold for the code is a requirement of
  this project, not a goal.
- `tools/proof_mutants.py` puts 15 bugs into the core one at a time; the
  proofs reject all of them.

Aeneas needed three small changes to the Rust: array elements are copied
into a local before a `match`, one check was rewritten without a closure,
and a loop body became a function, because Aeneas produced ill-typed Lean
for the original. The Verus code is retired.

What the proof does not cover: the hardware behind the core's `Hw` trait (it
is assumed to do what `hwModel` says, until the shell has machine-code
proofs), the lock that makes operations atomic, and the compiler. Aeneas and
its front end Charon are themselves unverified translators and are trusted.
The proof is for the core's current toy sizes, with page tables as arrays.

### Development environment

The proof toolchain has parts that must match each other, so they are pinned
together in `flake.nix` and `flake.lock`. `nix develop` gives:

| Tool | Pinned by |
|---|---|
| Aeneas and Charon | The Aeneas commit in `flake.nix` |
| Rust (the nightly Charon is built against), used for all builds and tests | Charon's toolchain file, through Aeneas's lock |
| Lean (the version Aeneas's Lean library is built against) | Version and hash of the official release binary in `flake.nix` |
| Aeneas's Lean library and Mathlib | Commits in `refinement/lake-manifest.json`, fetched by Lake |
| Rust crates | `Cargo.lock` |

Lean's own flake only serves people who build Lean itself, so the official
release binary is fetched and hash-checked directly. Mathlib is fetched by
Lake with its prebuilt cache; building it inside Nix would take hours.

The environment is large: about 21 GB in the Nix store, most of it Charon's
Rust toolchain with compilers for seven platforms, plus 7 GB for Mathlib.
Only `aarch64-darwin` is set up so far.

## Trusted assumptions

The cloud hypervisor and hardware implement the instruction set; the boot
chain and firmware; Lean's kernel; the hardware and device models; the
control plane's inputs, which the nucleus checks against the invariant
before applying them.

Side channels are outside the theorem. Cores are time-shared, so caches and
branch predictors carry state from one tenant to the next, and shared image
frames allow cache-timing observations of which pages a neighbour uses. The
nucleus flushes what the hardware lets it flush when it switches tenants,
which is a mitigation, not a proof.

## Open questions

- **ASIDs.** Proposed: each address-space slot has a fixed ASID for its
  lifetime, from a range given to the tenant at creation, so no ASID is
  ever rebound to another page table. This caps address spaces per host at
  the ASID space (65,536 with 16-bit ASIDs). A tenant with more processes
  than slots has to empty and reuse a slot inside the Sentry.
- **Devices.** The plan assumed virtio only. AWS Graviton instances appear
  to expose ENA and NVMe instead; this needs checking per cloud. Without an
  IOMMU, drivers are trusted for one property: every address handed to a
  device lies in a frame of the right owner. One network interface and one
  volume per tenant would remove the packet switch and block partitioner
  from the trusted code.
- **Real page tables.** The core's page table has to become the tree the
  hardware walks, in memory the core manages. Aeneas handles safe Rust over
  an array of words; whether the proofs stay manageable is untested.
- **Sizes.** The proofs name the core's sizes as numbers. They should become
  parameters before the sizes grow.
- **Bare metal.** On own hardware the nucleus would run at EL2 with an
  IOMMU available. Nothing above should prevent that.

## Rejected

| Option | Why not |
|---|---|
| Linux host, whole-kernel proof | Millions of lines of concurrent C, changing weekly |
| Linux + hardened gVisor + staged proofs | Without hardware memory safety a partial proof gives no guarantee |
| FreeBSD Jails / illumos Zones | Their Linux emulation runs in the kernel and has to follow Linux indefinitely |
| CheriBSD + Capsicum + gVisor | No production CHERI hardware |
| Redox | No isolation model for tenants, no gVisor, moving target |
| Arm MTE as an assumption | 1/16 per guess, tags leak through speculation, forged pointers bypass it |
| seL4 + per-tenant VMs | Fastest route to a theorem, but a VM per tenant gives up density |
| Emulating gVisor's systrap platform | Puts Linux's process model into proven code: stub processes, `ptrace`, a seccomp BPF interpreter, Linux signal frames |
| Linux syscalls for the Sentry inside the nucleus | Same work as the shim, but trusted, and it changes whenever Go or gVisor does |
| One kernel instance per core, tenants pinned | Tenants need several cores and hosts need more tenants than cores |
| Swap inside the nucleus | Trusted swap code, faults that wait for disk, and neighbours that slow each other down |
| Merging identical pages by content | Needs a scanner over all tenant memory, and write timing reveals a neighbour's page contents |
| Software transactional memory in the nucleus | See Concurrency |

## Next steps

1. Rework the Lean model for this design: cores and vCPUs with register
   state, the context switch, `alloc` and reclaim with floors, image
   frames, and the two-run confidentiality theorem. Done; what the model
   still leaves out is listed in the README.
2. Done: a pure Rust core for the model's operations, compared with the
   model on every `cargo test` and proven against it. Open: route the call
   contract (`contract/`) into it, and replace the array page table by a
   real one.
3. Trace real workloads on Linux to see which of the 37 syscalls the shim
   needs first (the static estimate is an upper bound).
4. Run it: a minimal nucleus on QEMU's Arm `virt` board, two tenants
   trapping through the real `decode`, the fuzzer running against it with
   the Lean model as the reference.
5. Prove one shared ring with the tenant writing concurrently.
