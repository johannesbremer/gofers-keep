/-
  An entry into the nucleus and back, with the machine code of the entry
  code and the Rust of the gate together.

  `SfiArm64.entry_inv` runs the entry code on the engine's machine and
  leaves one assumption: what the handler does between the call and its
  return (`SfiArm64.Returned`). `CheckerProof.resume_inv` and `calls_keep`
  say what the gate does. Here the gate's theorems discharge the handler's
  part, so that what is left to assume about the handler is small:

  * untrusted code reached the system only through the gate (`Calls`), and
    the handler returns the address that the gate's `resume` gave;
  * the handler is a function of the host's calling convention: it returns
    to its caller with `sp` and `x25` to `x28` as they were;
  * the entry code and the 16 bytes of stack lie outside the tenant's
    region and the code cache.

  `gate_start_inv` is the first entry: the start code, run from the values
  the gate's `start` gave, reaches a state that satisfies the invariant.
-/
import CheckerProof.Gate
import SfiArm64.Entry

open Aeneas Aeneas.Std Result

namespace CheckerProof

open Arm64 (State Memory Program Steps)
open SfiArm64 (Fits Inv MemOk CodeOk greg inCode Code CodeAt FrameAt SlotAt Returned)
open checker.gate (Gate Host)

/-- The `n` bytes at `A` lie outside the tenant's region and the code
cache. -/
def Outside (L : Sfi.Layout) (A : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → ¬ inCode L (A + BitVec.ofNat 64 i).toNat ∧
    ¬ Sfi.validAddr L (A + BitVec.ofNat 64 i).toNat

/-- The store of the flags onto the stack keeps the layout's permissions
and the code cache. -/
theorem flags_store_keeps {L : Sfi.Layout} (hp : Placed L) {progS : Program} {m : Memory}
    {F : BitVec 64} (hm : MemOk L m) (hc : CodeOk progS L m) (hframe : FrameAt F m)
    (v : BitVec 64) :
    MemOk L (m.writeSized .X64 (F + 0#64) v) ∧ CodeOk progS L (m.writeSized .X64 (F + 0#64) v) := by
  have hw : m.canWrite (F + 0#64) 8 = true := hframe.canWrite
  refine ⟨hm.of_perm (SfiArm64.perm_writeSized _ _ _ _), fun a ha hx => ?_⟩
  have : (m.writeSized .X64 (F + 0#64) v).read32 a = m.read32 a :=
    SfiArm64.read32_congr fun i hi =>
      SfiArm64.store_cells (sz := .X64) v hw
        (Or.inr (by rw [hm.code _ (SfiArm64.inCode_add hp.fits ha hi)]; rfl))
  rw [this]
  exact hc a ha hx

/-- The handler's part of an entry, from the gate. `c` is the machine at
the call of the handler and `r` at its return. In between, untrusted code
called the gate as it liked (`Calls`), and the handler returns in `x0` the
address `a` that the gate's `resume` gave. The handler keeps to the host's
calling convention. Then the handler has done what the entry code and the
invariant need (`Returned`). -/
theorem returned_of_gate {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g g' : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L)
    {prog progS : Program} {E Hd F : BitVec 64} {c r : State}
    (hcm : MemOk L c.mem) (hcc : CodeOk progS L c.mem)
    (hcode : CodeAt prog E Hd c.mem) (hframe : FrameAt F c.mem)
    (hE : Outside L E 104) (hF : Outside L F 16)
    -- what untrusted code did, and what the gate answered
    (hgate : c.mem = mem g.host) (hcalls : Calls inst g g') {target a : U64}
    (hres : Gate.resume inst g' target = ok (some a))
    (hrmem : r.mem = mem g'.host) (hx0 : greg r 0 = a.bv)
    -- the calling convention
    (hrun : r.status = .Running) (hpc : r.pc = greg c Sfi.LR) (hsp : r.sp = c.sp)
    (hrs : greg r Sfi.RS = greg c Sfi.RS) (hra : greg r Sfi.RA = greg c Sfi.RA)
    (hrc : greg r Sfi.RC = greg c Sfi.RC) (hrb : greg r Sfi.RB = greg c Sfi.RB) :
    Returned prog progS L E Hd F c r := by
  obtain ⟨hlay, hc', hperm, hcells, -⟩ := calls_keep hok hp hl (hgate ▸ hcc) hcalls
  have h := resume_spec inst (hlay ▸ hl) target
  rw [hres] at h
  simp only [WP.spec_ok] at h
  have hv : Sfi.validPc L a.bv.toNat := by simpa using (h a rfl).2
  have hperm' : ∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → r.mem.perm x = c.mem.perm x :=
    fun x hx => by rw [hrmem, hgate]; exact hperm x hx
  refine ⟨hrun, hpc, hsp, hrs, hra, hrc, hrb, ?_, ?_, hx0 ▸ hv, hcm.of_outside hp.fits hperm',
    hrmem ▸ hc'⟩
  · refine hcode.congr fun i hi => ?_
    rw [hrmem, hgate]
    exact hcells _ (hE i hi).1 (hE i hi).2
  · refine hframe.congr fun i hi => ?_
    rw [hrmem, hgate]
    exact hcells _ (hF i hi).1 (hF i hi).2

/-- An entry into the nucleus and back, machine code and Rust together.

Sandboxed code jumps to the entry slot in a state `s` that satisfies the
invariant, with `sp` at 16 bytes of the nucleus's stack. The machine runs
the entry code to the call of the handler: it arrives at the handler's
address `Hd`, which lies on the same unwritable page as the entry code
(`c`). If then untrusted code calls the gate as it likes, the gate's
`resume` gives an address, and the handler returns that address by the
host's calling convention (`r`), the machine runs on from `r` into the code
cache and arrives in a state that satisfies the invariant, with `sp` where
it was.

`prog` is the program of the real machine and `progS` the program of the
sandbox theorem, in which the entry slot is an entry point of the nucleus.
So this is the assumption `HooksKeep` of `rust_run_inv`, proven of the
entry code as assembled and of the gate as written in Rust. -/
theorem gate_entry_inv {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) (hp : Placed L) {prog progS : Program} {S E Hd F : BitVec 64}
    {s : State} (hinv : Inv progS L s) (hrun : s.status = .Running) (hpc : s.pc = S)
    (hSE : S + SfiArm64.slotOffset = E) (hslot : SlotAt prog S s.mem) (hsp : s.sp = F)
    (hcode : CodeAt prog E Hd s.mem) (hframe : FrameAt F s.mem)
    (hE : Outside L E 104) (hF : Outside L F 16) :
    ∃ c, Steps prog s c ∧ c.status = .Running ∧ c.pc = Hd ∧ c.sp = F ∧
      ∀ (g g' : Gate H) (target a : U64) (r : State),
        LayoutRel g.layout L → c.mem = mem g.host → Calls inst g g' →
        Gate.resume inst g' target = ok (some a) →
        r.mem = mem g'.host → greg r 0 = a.bv →
        r.status = .Running → r.pc = greg c Sfi.LR → r.sp = c.sp →
        greg r Sfi.RS = greg c Sfi.RS → greg r Sfi.RA = greg c Sfi.RA →
        greg r Sfi.RC = greg c Sfi.RC → greg r Sfi.RB = greg c Sfi.RB →
        ∃ s', Steps prog r s' ∧ s'.status = .Running ∧ s'.sp = F ∧ Inv progS L s' := by
  obtain ⟨s1, c, hstep, hpath, hcrun, hcpc, hcsp, -, ⟨v, hcmem⟩, hccode, hcframe, hback⟩ :=
    SfiArm64.entry_inv hp.fits hinv hrun hpc hSE hslot hsp hcode hframe
  refine ⟨c, .step hstep hpath.steps, hcrun, hcpc, hcsp, ?_⟩
  intro g g' target a r hl hgate hcalls hres hrmem hx0 hrrun hrpc hrsp hrs hra hrc hrb
  obtain ⟨hcm, hcc⟩ := flags_store_keeps hp hinv.mem hinv.code hframe v
  rw [← hcmem] at hcm hcc
  obtain ⟨s', hst, hrun', hsp', -, hinv'⟩ := hback r (returned_of_gate hok hl hp hcm hcc hccode
    hcframe hE hF hgate hcalls hres hrmem hx0 hrrun hrpc hrsp hrs hra hrc hrb)
  exact ⟨s', hst.steps, hrun', hsp', hinv'⟩

/-- The first entry into the sandbox, machine code and Rust together.

The start code runs with the values that the gate's `start` gave in `x0` to
`x4`, on memory that is laid out as the invariant asks. Then the machine
reaches the address `start` gave in a state that satisfies the invariant,
with `sp` 16 bytes lower than it was. -/
theorem gate_start_inv {H : Type} {inst : Host H} {mem : H → Memory} {g : Gate H}
    {L : Sfi.Layout} (hl : LayoutRel g.layout L) (hp : Placed L) {prog progS : Program}
    (hm : MemOk L (mem g.host)) (hc : CodeOk progS L (mem g.host))
    {sp target : U64} {r : checker.gate.Start}
    (hstart : Gate.start inst g sp target = ok (some r))
    {A : BitVec 64} {s : State} (hrun : s.status = .Running) (hpc : s.pc = A)
    (hcode : Code prog SfiArm64.startCode A s.mem) (hmem : s.mem = mem g.host)
    (h0 : greg s 0 = r.rt.bv) (h1 : greg s 1 = r.rs.bv) (h2 : greg s 2 = r.ra.bv)
    (h3 : greg s 3 = r.rc.bv) (h4 : greg s 4 = r.rb.bv) :
    ∃ s', Steps prog s s' ∧ s'.status = .Running ∧ s'.sp = s.sp - 16#64 ∧ Inv progS L s' := by
  obtain ⟨s', hst, hrun', hpc', hsp', ht, hs, ha, hcb, hb, hlr, hmem'⟩ :=
    SfiArm64.start_run hrun hpc hcode
  refine ⟨s', hst.steps, hrun', hsp', ?_⟩
  exact start_inv hl hp hm hc hstart (hmem'.trans hmem)
    ⟨ht.trans h0, hs.trans h1, ha.trans h2, hcb.trans h3, hb.trans h4, hlr.trans h0,
      hpc'.trans h0⟩

/-- info: 'CheckerProof.gate_start_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gate_start_inv

/-- info: 'CheckerProof.gate_entry_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gate_entry_inv

end CheckerProof
