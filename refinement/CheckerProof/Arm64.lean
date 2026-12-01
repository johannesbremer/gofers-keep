/-
  The two links joined: the Rust checker, and confinement on real arm64.

  `accepts_word_spec` says that the Rust checker decides as the Lean rules.
  `SfiArm64.run_safe` says that code the Lean rules accept stays in its
  sandbox on the Arm64 verification engine's semantics. Here the two are
  stated as one theorem, about runs in which the nucleus writes a word into
  the code cache only after the Rust checker returned `true` for it
  (`rust_run_safe`). `rust_layout_run_safe` adds the Rust layout
  constructor: a layout that came from it needs no further assumption.

  `rust_run_alike` is the same for what accepted code reads
  (`SfiArm64.run_alike`): nothing outside the tenant's region and the code
  cache.

  Both proofs are checked in this one Lean session, by the same Lean.
-/
import CheckerProof.Layout
import SfiArm64

open Aeneas Aeneas.Std Result

namespace CheckerProof

open Arm64 (State Program Step)
open SfiArm64 (Fits Inv Frame NoHooks HooksKeep)

/-- What happens between two states of a run of the whole system, with the
Rust checker deciding what gets into the code cache. -/
inductive RustMove (prog : Program) (l : checker.Layout) : State → State → Prop where
  /-- The tenant runs one instruction. -/
  | step {s s' : State} (h : Step prog s s') : RustMove prog l s s'
  /-- The nucleus writes the word `w` at address `a`, after the Rust
  function `may_install` returned `true`. The word may come from the
  untrusted translator, and it may arrive between any two steps of the
  tenant. -/
  | install {s : State} (a : U64) (w : U32)
      (hok : checker.may_install l a w = ok true) :
      RustMove prog l s { s with mem := s.mem.write32 a.bv w.bv }
  /-- The nucleus changes the tenant's region: it gives the tenant memory
  there or takes it away, or writes to it. Any byte of the region and its
  permission may change, in any way. Nothing outside the region changes.
  `calls_keep` proves that the gate's methods do no more than this. -/
  | region {s : State} (m : Arm64.Memory)
      (hcells : ∀ a : BitVec 64,
        ¬ (l.base.val ≤ a.toNat ∧ a.toNat < l.base.val + Sfi.dataSize) →
        m.cells a = s.mem.cells a) :
      RustMove prog l s { s with mem := m }
  /-- The host overwrites `x18`, as it may at any time. -/
  | host {s : State} (v : BitVec 64) : RustMove prog l s { s with regs := s.regs.write 18#5 v }

/-- A run: any number of moves. -/
inductive RustRun (prog : Program) (l : checker.Layout) : State → State → Prop where
  | refl (s : State) : RustRun prog l s s
  | move {s1 s2 s3 : State} (h1 : RustMove prog l s1 s2) (h2 : RustRun prog l s2 s3) :
      RustRun prog l s1 s3

/-- One move with the Rust checker is a run with the Lean rules. -/
theorem rustMove_run {l : checker.Layout} {L : Sfi.Layout} (hl : LayoutRel l L) (hL : Fits L)
    {prog : Program} {s s' : State} (h : Inv prog L s) (hm : RustMove prog l s s') :
    SfiArm64.Run prog L s s' := by
  cases hm with
  | step hs => exact .move (.step hs) (.refl _)
  | host v => exact .move (.host v) (.refl _)
  | region m hcells =>
    refine .move (.region m fun a ha => hcells a ?_) (.refl _)
    simpa only [Sfi.validAddr, hl.base] using ha
  | install a w hok =>
    have h1 := may_install_spec hl a w
    rw [hok] at h1
    simp only [WP.spec_ok] at h1
    obtain ⟨hv, ha⟩ : Sfi.validPc L a.bv.toNat ∧ Sfi.acceptsWord L a.bv.toNat w.bv = true := by
      simpa using h1.symm
    have hr := SfiArm64.installWord_run hL prog h a.bv w.bv
    simpa only [SfiArm64.installWord, hv, ha, and_self, ↓reduceIte] using hr

/-- Safety of the whole system with the Rust checker. From a state that
satisfies the invariant, whatever the tenant executes, whatever words the
nucleus writes into the code cache after the Rust checker accepted them,
whatever the nucleus does to the memory of the tenant's region, and
whenever the host overwrites `x18`: the invariant holds at the end, memory
outside the tenant's region and the code cache is as it was, no permission
outside the tenant's region has changed, and `sp` is where it was. -/
theorem rust_run_safe {l : checker.Layout} {L : Sfi.Layout} (hl : LayoutRel l L) (hL : Fits L)
    {prog : Program} (hn : NoHooks L prog) {s s' : State} (h : Inv prog L s)
    (hr : RustRun prog l s s') : Inv prog L s' ∧ Frame L s s' := by
  induction hr with
  | refl s => exact ⟨h, Frame.refl L s⟩
  | move h1 _ ih =>
    obtain ⟨hi, hf⟩ := SfiArm64.run_safe hL hn h (rustMove_run hl hL h h1)
    obtain ⟨hi', hf'⟩ := ih hi
    exact ⟨hi', hf.trans hf'⟩

/-- The same with entries into the nucleus, each assumed to keep the
invariant (`HooksKeep`): the invariant holds at the end. A step of the
tenant in such a run is a step of the engine at an address that is not an
entry point, so `SfiArm64.step_exec_safe` says what it leaves alone. -/
theorem rust_run_inv {l : checker.Layout} {L : Sfi.Layout} (hl : LayoutRel l L) (hL : Fits L)
    {prog : Program} (hk : HooksKeep L prog) {s s' : State} (h : Inv prog L s)
    (hr : RustRun prog l s s') : Inv prog L s' := by
  induction hr with
  | refl s => exact h
  | move h1 _ ih => exact ih (SfiArm64.run_inv hL hk h (rustMove_run hl hL h h1))

/-- The same for a layout that the Rust constructor `layout` gave. Nothing
is assumed about the layout any more: there is a layout of the rules for
it, placed as `Placed` says, and every run from a state that satisfies the
invariant for it is safe, without entries into the nucleus and with them. What remains assumed is the start: that memory
and registers are as `Inv` says. -/
theorem rust_layout_run_safe {base guard code_base : U64} {l : checker.Layout}
    (hlay : checker.layout base guard code_base = ok (some l)) :
    ∃ L : Sfi.Layout, LayoutRel l L ∧ Placed L ∧
      (∀ (prog : Program), NoHooks L prog → ∀ s s' : State, Inv prog L s → RustRun prog l s s' →
        Inv prog L s' ∧ Frame L s s') ∧
      (∀ (prog : Program), HooksKeep L prog → ∀ s s' : State, Inv prog L s →
        RustRun prog l s s' → Inv prog L s') := by
  have h := layout_spec base guard code_base
  rw [hlay] at h
  simp only [WP.spec_ok] at h
  obtain ⟨-, -, -, L, hl, hp⟩ := h l rfl
  exact ⟨L, hl, hp, fun _ hn _ _ hi hr => rust_run_safe hl hp.fits hn hi hr,
    fun _ hk _ _ hi hr => rust_run_inv hl hp.fits hk hi hr⟩

/-- What sandboxed code reads, with the Rust checker deciding what gets
into the code cache. Take two states that are alike (`SfiArm64.Alike`):
the same registers, flags and pc, and memory that holds the same in the
tenant's region and in the code cache, and anything at all elsewhere. Take
any run from the one. Then there is a run from the other in which the
tenant takes its steps, the nucleus writes the same words into the code
cache (after the Rust checker returned `true` for each) and the same bytes
into the tenant's region, and the host overwrites `x18` with the same
values; and the two states at the end are alike.

So what a tenant's code computes, stores and decides does not depend on
memory outside its region and its code cache: not on the nucleus's own
memory, and not on another tenant's. This is about what accepted code
reads when it runs. What the nucleus does for it when it enters the
nucleus is the gate's and the host layer's, and time is not in the
model. -/
theorem rust_run_alike {l : checker.Layout} {L : Sfi.Layout} (hl : LayoutRel l L) (hL : Fits L)
    {prog : Program} (hn : NoHooks L prog) {s t s' : State} (hs : Inv prog L s)
    (ht : Inv prog L t) (ha : SfiArm64.Alike L s t) (hr : RustRun prog l s s') :
    ∃ t', RustRun prog l t t' ∧ SfiArm64.Alike L s' t' := by
  induction hr generalizing t with
  | refl s => exact ⟨t, .refl t, ha⟩
  | @move s1 s2 s3 h1 _ ih =>
    have hs2 : Inv prog L s2 := (SfiArm64.run_safe hL hn hs (rustMove_run hl hL hs h1)).1
    have key : ∃ t2, RustMove prog l t t2 ∧ SfiArm64.Alike L s2 t2 := by
      cases h1 with
      | step h =>
        obtain ⟨t2, h', ha'⟩ := SfiArm64.step_alike hL hs ht ha (hn _ hs.pc) h
        exact ⟨t2, .step h', ha'⟩
      | install a w hok =>
        obtain ⟨m', rfl, hal⟩ := ha.cases
        exact ⟨_, .install a w hok, rfl,
          fun x hx => SfiArm64.cells_write32_congr a.bv w.bv (hal x hx)⟩
      | region m hcells =>
        obtain ⟨m', rfl, hal⟩ := ha.cases
        have hv : ∀ x : BitVec 64, Sfi.validAddr L x.toNat ↔
            (l.base.val ≤ x.toNat ∧ x.toNat < l.base.val + Sfi.dataSize) := fun x => by
          simp only [Sfi.validAddr, hl.base]
        refine ⟨_, .region (SfiArm64.patch (fun x => Sfi.validAddr L x.toNat) m m')
          (fun x hx => SfiArm64.patch_out fun h => hx ((hv x).mp h)), rfl, fun x hx => ?_⟩
        show (SfiArm64.patch (fun x => Sfi.validAddr L x.toNat) m m').cells x = m.cells x
        by_cases hin : Sfi.validAddr L x.toNat
        · exact SfiArm64.patch_in (p := fun x => Sfi.validAddr L x.toNat) hin
        · rw [SfiArm64.patch_out hin, hcells x fun h => hin ((hv x).mpr h)]
          exact hal x hx
      | host v =>
        obtain ⟨m', rfl, hal⟩ := ha.cases
        exact ⟨_, .host v, rfl, hal⟩
    obtain ⟨t2, hm2, ha2⟩ := key
    have ht2 : Inv prog L t2 := (SfiArm64.run_safe hL hn ht (rustMove_run hl hL ht hm2)).1
    obtain ⟨t', hr', ha'⟩ := ih hs2 ht2 ha2
    exact ⟨t', .move hm2 hr', ha'⟩

/-- info: 'CheckerProof.rust_run_alike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rust_run_alike

/-- info: 'CheckerProof.rust_run_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rust_run_safe

/-- info: 'CheckerProof.rust_run_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rust_run_inv

/-- info: 'CheckerProof.rust_layout_run_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rust_layout_run_safe

end CheckerProof
