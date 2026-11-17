# Design notes

Summary of the design discussion that led to this repository (November 2026).
Starting point: Google DeepMind's AlphaProof Code paper, which proved Signal's
security properties against the compiled AArch64 binary of libsignal in Lean.

## Goal

A multi-tenant Linux container host with a machine-checked proof that no
tenant can escape its sandbox. gVisor's Sentry handles the Linux ABI inside
each tenant's sandbox and is untrusted: compromising it only gets an attacker
their own sandbox. The proof covers only what sits below the Sentry.

## Options considered

| Option | Verdict |
|---|---|
| Linux host, whole-kernel proof | Hopeless: millions of lines of concurrent C in one address space, changing weekly |
| Linux + hardened gVisor + staged proofs | Best shippable path, but without hardware memory safety a partial proof gives no guarantee |
| FreeBSD Jails / illumos Zones | Cleaner isolation policy, but their Linux emulation runs in the kernel, which enlarges what must be trusted |
| CheriBSD + Capsicum + gVisor | Hardware memory safety makes partial proofs meaningful; no production CHERI hardware |
| Redox | Right shape (microkernel, Rust), but no isolation model for tenants, no gVisor, moving target |
| Arm MTE as an assumption | Not like a hash assumption: 1/16 per guess, tags leak through speculation (TikTag), forged pointers bypass it. Usable only as an explicit probability term |
| seL4 + per-tenant VMs | Fastest route to an end-to-end theorem, since seL4's proofs exist |
| **De novo nucleus that provides only what gVisor needs** | **Chosen direction** |

## Chosen design

- **The nucleus only has to be proven isolating, not Linux-correct.** Each
  call must preserve the isolation invariant; compatibility is tested with
  gVisor's own test suites. A buggy futex breaks the tenant's own Sentry, not
  its neighbours.
- **What the nucleus provides:** runtime services for the Sentry (threads,
  futex, mmap, timers, a few signals, clock, randomness, polling), a platform
  for tenant code (address spaces; syscalls and faults handed to the Sentry),
  and per-tenant I/O (one packet queue, one block slice, a console). No host
  filesystem, no host network stack.
- **Tenant code runs on a gVisor platform written for the nucleus.** The
  platform is a new package inside the Sentry, so it is untrusted like the
  rest of gVisor. It implements gVisor's platform interface
  (`AddressSpace.MapFile`/`Unmap`, `Context.Switch`) with the contract's
  `map`, `unmap` and `resume`. Tenant `SVC`s and faults trap to the nucleus
  at EL1 and come back to the Sentry as `resume` exits. Emulating systrap was
  rejected: it would put Linux's process model into the proven code (stub
  processes, `ptrace`, a seccomp BPF interpreter, `SIGSYS` frames in Linux's
  exact layout, futexes shared across address spaces).
- **Target gVisor configuration:** the nucleus platform, directfs off,
  netstack with its link endpoint on the nucleus packet queue (no hostinet),
  rootfs from a read-only image with a memory- or file-backed overlay, no
  GPU/TPU/RDMA proxies, no profiling, release build without cgo. What this
  needs from the nucleus is in [gvisor-host-syscalls.md](gvisor-host-syscalls.md).
- **Runs as a guest on Arm cloud instances**, so the only hardware is virtio
  plus a virtual interrupt controller and timer. The cloud hypervisor is trusted.
- **Tenants are multi-core.** A tenant's Sentry and applications run on
  several cores at once and share address spaces across them. This replaces
  the earlier rule of one kernel instance per core. Consequences:
  - Nucleus calls stay atomic: each runs to completion under a lock, so the
    proofs stay sequential. Tenant code on other cores is already modelled
    as arbitrary interleaved steps.
  - The hardware walks page tables on other cores while a call runs, so
    every page-table change must be a single 64-bit store, and `unmap` must
    invalidate on all cores (AArch64 broadcast `TLBI ...IS` plus `DSB`)
    before it returns.
  - The TLB in the model becomes one TLB per core.
  - Proposed, not yet decided: a core belongs to one tenant at a time, like
    a frame. The nucleus then has no scheduler (the tenant schedules its own
    threads on its cores), a core's TLB only ever holds its tenant's
    entries, and no cache or predictor is time-shared between tenants. The
    cost is that cores cannot be oversubscribed.
  - Proposed, not yet decided: nucleus state is partitioned per tenant, and
    only the control plane moves frames or cores between tenants. Tenant
    calls then touch only the caller's partition, so one global lock can
    later become one lock per tenant without changing the model.
- **Design rules:** no dynamic allocation in the kernel; non-preemptible,
  event-driven; small finite interface; single-threaded shared components (drivers, packet
  switch, block partitioner); control-plane configuration checked against the
  invariant before it is applied.
- **Two-layer structure:** an allocation-free nucleus that checks page
  ownership on every change (security-critical, hot path) and a policy layer
  above it (slow path, not security-critical because of the nucleus's checks).
- **Language:** Rust for the nucleus and the contract. The contract is a
  single table that generates the decoder and a checked-in `abi.json`, with a
  CI drift check in the style of Oxide's Dropshot/OpenAPI workflow.
- **Proof stack:** a Lean model as the top-level spec; source-level proofs
  (Verus now, possibly Aeneas to keep everything in Lean) while the design
  changes; machine-code proofs in the paper's style for trap entry, context
  switch, TLB maintenance, descriptor encoding and MMU setup, and eventually
  the whole nucleus binary. This needs a privileged AArch64 model (EL1,
  system registers, page-table walk, TLB rules), validated against Arm's ASL
  and Sail, which the paper's user-mode model does not have.

## Trusted assumptions

Cloud hypervisor and hardware implement the ISA; boot chain and firmware;
Lean's kernel and the ISA and virtio models; no side channels (pin tenants to
dedicated cores, ideally on dedicated hosts). Availability is not covered.

## Next steps

1. Measure what gVisor needs from its host: first statically, from the
   Sentry's seccomp allowlists in the gVisor source (an upper bound), then
   dynamically by tracing real workloads (a lower bound). The static part is
   done: with the nucleus platform, 37 syscalls need Linux semantics (27 for
   the Go runtime, 10 Sentry services), besides the contract's own calls; see
   [gvisor-host-syscalls.md](gvisor-host-syscalls.md).
2. Prove the hard calls: frame release with a TLB model, and one shared ring
   with the tenant writing concurrently. Make one source of truth for the specs.
3. Run it: a minimal nucleus on QEMU's Arm `virt` board (own EL1 kernel or
   seL4/Microkit), two tenants trapping through the real `decode`, the fuzzer
   running against it with the Lean model as the reference.
