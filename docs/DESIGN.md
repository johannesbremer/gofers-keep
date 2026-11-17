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
- **Cores are oversubscribed.** A host runs more tenants than it has cores,
  so the nucleus time-shares cores between tenants. Consequences:
  - The nucleus schedules virtual CPUs, not threads. Each tenant has a fixed
    number of vCPUs; the tenant schedules its own threads onto them. A timer
    interrupt can take a core away from a tenant at any instruction. The
    nucleus itself stays non-preemptible.
  - The context switch is part of the proof: every register a tenant can
    read or write (general, FP/SIMD/SVE, thread-ID, pointer-authentication
    keys, debug and performance-counter registers, timer state) is saved and
    restored per vCPU, and no value from one tenant is left for the next.
  - Which vCPU runs next is policy and is not in the proof. The proof only
    needs that the chosen vCPU exists and gets exactly its own state back.
    A tenant can still be given dedicated cores as a policy setting.
  - A core's TLB now holds entries of several tenants, so entries must be
    tagged with ASIDs. Proposed: each address-space slot of each tenant gets
    a fixed ASID for its lifetime, from a fixed range given to the tenant at
    creation. Then no ASID is ever rebound to a different page table, which
    is what the Lean model's TLB tagging assumes. A tenant that needs more
    address spaces than slots must empty and reuse a slot, which is the
    platform's job inside the Sentry.
  - Tenants now share caches and branch predictors over time. The proof
    does not cover this; see Trusted assumptions.
- **Memory is overcommitted.** The frames promised to tenants can exceed
  the frames the host has. Consequences:
  - Frames are handed out on first touch, zero-filled, and can be taken
    back. The reverse map is now needed to revoke a frame, not only to
    check `release`.
  - "Other tenants cannot change what a tenant reads" no longer holds as
    stated, because another tenant's memory use can cause a reclaim. The
    theorem has to treat scheduling and reclaim decisions as inputs: a
    tenant's view depends only on its own actions and on those decisions.
  - Proposed, not yet decided: tenants page themselves. Under pressure the
    nucleus asks a tenant to return a number of frames by a deadline; the
    Sentry picks them and swaps to its own block slice. A tenant that does
    not comply is stopped. The nucleus then never moves tenant data, so no
    swap code is trusted.
  - Proposed, not yet decided: each tenant has a reserved floor of frames
    that is never reclaimed; only memory above the floor is overcommitted.
  - Proposed, not yet decided: frames are shared between tenants only for
    read-only image data set up by the control plane. No merging of pages
    by content, which is a known side channel.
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
Lean's kernel and the ISA and virtio models. Availability is not covered.

Side channels are outside the theorem. Because cores are time-shared between
tenants, caches and branch predictors carry state from one tenant to the
next. The nucleus will flush what the hardware lets it flush on a switch
between tenants (branch-predictor state through the firmware or CPU
mitigations), but this is a mitigation, not a proof. A tenant that needs
more can be given dedicated cores by policy.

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
