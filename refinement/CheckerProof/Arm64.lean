/-
  The two links joined: the Rust checker, and confinement on real arm64.

  `accepts_word_spec` says that the Rust checker decides as the Lean rules.
  `SfiArm64.run_safe` says that code the Lean rules accept stays in its
  sandbox on the Arm64 verification engine's semantics. Here the two are
  stated as one theorem, about runs in which the nucleus writes a word into
  the code cache only after the Rust checker returned `true` for it.

  Both proofs are checked in this one Lean session, by the same Lean.
-/
import CheckerProof.Accepts
import SfiArm64

open Aeneas Aeneas.Std Result

namespace CheckerProof

open Arm64 (State Program Step)
open SfiArm64 (Fits Inv Frame NoHooks)

/-- What happens between two states of a run of the whole system, with the
Rust checker deciding what gets into the code cache. -/
inductive RustMove (prog : Program) (l : checker.Layout) : State → State → Prop where
  /-- The tenant runs one instruction. -/
  | step {s s' : State} (h : Step prog s s') : RustMove prog l s s'
  /-- The nucleus writes the word `w` at address `a`, after the Rust
  functions `valid_pc` and `accepts_word` both returned `true`. The word may
  come from the untrusted translator, and it may arrive between any two
  steps of the tenant. -/
  | install {s : State} (a : U64) (w : U32)
      (hpc : checker.valid_pc l a = ok true)
      (hacc : checker.accepts_word l a w = ok true) :
      RustMove prog l s { s with mem := s.mem.write32 a.bv w.bv }
  /-- The host overwrites `x18`, as it may at any time. -/
  | host {s : State} (v : BitVec 64) : RustMove prog l s { s with regs := s.regs.write 18#5 v }

/-- A run: any number of moves. -/
inductive RustRun (prog : Program) (l : checker.Layout) : State → State → Prop where
  | refl (s : State) : RustRun prog l s s
  | move {s1 s2 s3 : State} (h1 : RustMove prog l s1 s2) (h2 : RustRun prog l s2 s3) :
      RustRun prog l s1 s3

/-- One move with the Rust checker is a run with the Lean rules. -/
theorem rustMove_run {l : checker.Layout} {L : Sfi.Layout} (hl : LayoutRel l L) (hL : Fits L)
    {prog : Program} {s s' : State} (h : Inv L s) (hm : RustMove prog l s s') :
    SfiArm64.Run prog L s s' := by
  cases hm with
  | step hs => exact .move (.step hs) (.refl _)
  | host v => exact .move (.host v) (.refl _)
  | install a w hpc hacc =>
    have h1 := valid_pc_spec hl a
    have h2 := accepts_word_spec hl a w
    rw [hpc] at h1
    rw [hacc] at h2
    simp only [WP.spec_ok] at h1 h2
    have hv : Sfi.validPc L a.bv.toNat := by simpa using h1.symm
    have ha : Sfi.acceptsWord L a.bv.toNat w.bv = true := by simpa using h2.symm
    have hr := SfiArm64.installWord_run hL prog h a.bv w.bv
    simpa only [SfiArm64.installWord, hv, ha, and_self, ↓reduceIte] using hr

/-- Safety of the whole system with the Rust checker. From a state that
satisfies the invariant, whatever the tenant executes, whatever words the
nucleus writes into the code cache after the Rust checker accepted them, and
whenever the host overwrites `x18`: the invariant holds at the end, memory
outside the tenant's region and the code cache is as it was, no permission
has changed, and `sp` is where it was. -/
theorem rust_run_safe {l : checker.Layout} {L : Sfi.Layout} (hl : LayoutRel l L) (hL : Fits L)
    {prog : Program} (hn : NoHooks L prog) {s s' : State} (h : Inv L s)
    (hr : RustRun prog l s s') : Inv L s' ∧ Frame L s s' := by
  induction hr with
  | refl s => exact ⟨h, Frame.refl L s⟩
  | move h1 _ ih =>
    obtain ⟨hi, hf⟩ := SfiArm64.run_safe hL hn h (rustMove_run hl hL h h1)
    obtain ⟨hi', hf'⟩ := ih hi
    exact ⟨hi', hf.trans hf'⟩

/-- info: 'CheckerProof.rust_run_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rust_run_safe

end CheckerProof
