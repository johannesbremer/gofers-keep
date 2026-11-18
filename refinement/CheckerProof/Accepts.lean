/-
  The Rust checker against the Lean rules: the rules.
-/
import CheckerProof.Decode

open Aeneas Aeneas.Std Result

set_option maxRecDepth 2048

namespace CheckerProof

/-- The Rust layout `l` is the rules' layout `L`, and the code cache does not
wrap around the end of the address space. -/
structure LayoutRel (l : checker.Layout) (L : Sfi.Layout) : Prop where
  base : L.base = l.base.val
  guard : L.guard = l.guard.val
  codeBase : L.codeBase = l.code_base.val
  noWrap : l.code_base.val + Sfi.codeSize ≤ 18446744073709551616

/-- `reserved` does not panic and decides as the rules do. -/
@[step]
theorem reserved_spec (r : U32) : checker.reserved r ⦃ b => b = Sfi.reserved r.val ⦄ := by
  unfold checker.reserved Sfi.reserved
  step*
  all_goals
    simp_all [UScalar.eq_equiv, checker.RT, checker.RS, checker.RA, checker.RC, checker.RB,
      checker.LR, checker.X18, checker.SP, Sfi.RT, Sfi.RS, Sfi.RA, Sfi.RC, Sfi.RB, Sfi.LR,
      Sfi.X18, Sfi.SP]
  rw [Bool.eq_iff_iff]
  simp [*]

/-- `valid_pc` does not panic and decides as the rules do. -/
@[step]
theorem valid_pc_spec {l : checker.Layout} {L : Sfi.Layout} (hl : LayoutRel l L) (a : U64) :
    checker.valid_pc l a ⦃ b => b = decide (Sfi.validPc L a.val) ⦄ := by
  unfold checker.valid_pc
  have hcs : checker.CODE_SIZE.val = 17179869184 := by simp [checker.CODE_SIZE]
  step*
  all_goals simp only [Sfi.validPc, hl.codeBase, Sfi.codeSize]
  · have h1 : l.code_base.val ≤ a.val := by scalar_tac
    have h2 : i.val < 17179869184 := by scalar_tac
    have h3 : (i1 = 0#u64) ↔ a.val % 4 = 0 := by rw [UScalar.eq_equiv]; simp [i1_post]
    rw [decide_eq_decide, h3]
    constructor
    · intro h; exact ⟨h1, by omega, h⟩
    · intro h; exact h.2.2
  · have h2 : ¬ i.val < 17179869184 := by scalar_tac
    symm; rw [decide_eq_false_iff_not]
    intro h; omega
  · have h1 : ¬ l.code_base.val ≤ a.val := by scalar_tac
    symm; rw [decide_eq_false_iff_not]
    intro h; exact h1 h.1

/-- `fall` does not panic and decides as the rules do. -/
@[step]
theorem fall_spec {l : checker.Layout} {L : Sfi.Layout} (hl : LayoutRel l L) (a : U64) :
    checker.fall l a ⦃ b => b = decide (Sfi.validPc L (a.val + 4)) ⦄ := by
  unfold checker.fall
  step*
  have ha : a.val > 18446744073709551611 := by scalar_tac
  have hw := hl.noWrap
  symm; rw [decide_eq_false_iff_not]
  simp only [Sfi.validPc, hl.codeBase, Sfi.codeSize] at *
  intro h; omega

/-- A non-negative `i64` keeps its value as a `u64`. -/
theorem hcast_i64_u64 (x : I64) (h : 0 ≤ x.val) :
    ((IScalar.hcast UScalarTy.U64 x).val : Int) = x.val := by
  have hs := IScalar.hcast_inBounds_spec .U64 x ⟨h, by scalar_tac⟩
  simpa [lift, WP.spec_ok] using hs

/-- `target_ok` does not panic and decides as the rules do. -/
@[step]
theorem target_ok_spec {l : checker.Layout} {L : Sfi.Layout} (hl : LayoutRel l L) (a : U64)
    (off : I64) :
    checker.target_ok l a off ⦃ b => b = decide (Sfi.validPc L (Sfi.target a.val off.val)) ⦄ := by
  unfold checker.target_ok Sfi.target
  have hw := hl.noWrap
  step*
  · -- forwards, past the end of the address space
    have hoff : 0 ≤ off.val := by scalar_tac
    have hm : (m.val : Int) = off.val := by rw [m_post]; exact hcast_i64_u64 off hoff
    have hgt : i.val < a.val := by scalar_tac
    have ht : ((a.val : Int) + off.val).toNat = a.val + m.val := by omega
    symm; rw [decide_eq_false_iff_not, ht]
    simp only [Sfi.validPc, hl.codeBase, Sfi.codeSize] at *
    intro h; omega
  · -- forwards
    have hoff : 0 ≤ off.val := by scalar_tac
    have hm : (m.val : Int) = off.val := by rw [m_post]; exact hcast_i64_u64 off hoff
    have ht : ((a.val : Int) + off.val).toNat = i1.val := by omega
    rw [b_post, ht]
  · -- the size of a backwards offset fits
    have hoff : off.val < 0 := by scalar_tac
    have hi2 : (i2.val : Int) = i1.val := by rw [i2_post]; exact hcast_i64_u64 i1 (by omega)
    scalar_tac
  · -- backwards
    have hoff : off.val < 0 := by scalar_tac
    have hi2 : (i2.val : Int) = i1.val := by rw [i2_post]; exact hcast_i64_u64 i1 (by omega)
    have ht : ((a.val : Int) + off.val).toNat = i3.val := by omega
    rw [b_post, ht]
  · -- backwards, before address zero
    have hoff : off.val < 0 := by scalar_tac
    have hi2 : (i2.val : Int) = i1.val := by rw [i2_post]; exact hcast_i64_u64 i1 (by omega)
    have hlt : a.val < m.val := by scalar_tac
    have ht : ((a.val : Int) + off.val).toNat = 0 := by omega
    rw [b_post, ht]

/-- `mode_ok` does not panic and decides as the rules do. -/
@[step]
theorem mode_ok_spec {l : checker.Layout} {L : Sfi.Layout} (hl : LayoutRel l L)
    (m : checker.Mode) : checker.mode_ok l m ⦃ b => b = Sfi.modeOk L (absMode m) ⦄ := by
  unfold checker.mode_ok
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  step*
  all_goals
    simp_all [Sfi.modeOk, absMode, UScalar.eq_equiv, hl.guard, Sfi.dataSize, checker.RA,
      checker.RS, checker.RB, Sfi.RA, Sfi.RS, Sfi.RB]
  all_goals first | omega | (rw [Bool.eq_iff_iff]; simp [*])

/-- `accepts` does not panic and decides as the rules do. -/
theorem accepts_spec {l : checker.Layout} {L : Sfi.Layout} (hl : LayoutRel l L) (a : U64)
    (i : checker.Instr) :
    checker.accepts l a i ⦃ b => b = Sfi.accepts L a.val (absInstr i) ⦄ := by
  unfold checker.accepts
  step*
  all_goals
    simp_all [Sfi.accepts, absInstr, UScalar.eq_equiv, checker.RT, checker.RS, checker.RA,
      checker.RC, checker.RB, checker.LR, Sfi.RT, Sfi.RS, Sfi.RA, Sfi.RC, Sfi.RB, Sfi.LR]
  all_goals (rw [Bool.eq_iff_iff]; simp [*])

/-- The checker is the rules. `accepts_word` does not panic, and for every
instruction word and address it decides exactly as `Sfi.acceptsWord`, the
definition the sandbox proof is about. -/
theorem accepts_word_spec {l : checker.Layout} {L : Sfi.Layout} (hl : LayoutRel l L)
    (a : U64) (w : U32) :
    checker.accepts_word l a w ⦃ b => b = Sfi.acceptsWord L a.val w.bv ⦄ := by
  unfold checker.accepts_word Sfi.acceptsWord
  step with decode_spec w as ⟨o, ho⟩
  rw [← ho]
  cases o with
  | none => simp [WP.spec_ok]
  | some i => exact accepts_spec hl a i

end CheckerProof
