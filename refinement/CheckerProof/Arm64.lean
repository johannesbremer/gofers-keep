/-
  The two links joined: the Rust checker, and confinement on real arm64.

  `accepts_word_spec` says that the Rust checker decides as the Lean rules.
  `SfiArm64.run_safe` says that code the Lean rules accept stays in its
  sandbox on the Arm64 verification engine's semantics. Here the two are
  stated as one theorem, about runs in which the nucleus writes a word into
  the code cache only after the Rust checker returned `true` for it
  (`rust_run_safe`). `rust_layout_run_safe` adds the Rust layout
  constructor: a layout that came from it needs no further assumption.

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
