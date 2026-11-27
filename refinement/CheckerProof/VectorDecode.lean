/-
  The Rust checker against the Lean rules: the decoder of floating-point
  and vector instructions (`decode_fp`, `decode_vec` and their conditions
  in `checker/src/lib.rs`, `decodeFp` and `decodeVec` in `sfi/Sfi/Word.lean`).
-/
import CheckerProof.Basic

open Aeneas Aeneas.Std Result

set_option maxRecDepth 4096

namespace CheckerProof

/-- Close a condition that is one Boolean expression on both sides. -/
macro "bool_close" : tactic => `(tactic| (
  rw [Bool.eq_iff_iff]
  simp [UScalar.eq_equiv, UScalar.lt_equiv, UScalar.le_equiv]))

@[step]
theorem ok_three_same_spec (q u size op : U32) :
    checker.ok_three_same q u size op ⦃ r => r = Sfi.okThreeSame q.val u.val size.val op.val ⦄ := by
  unfold checker.ok_three_same Sfi.okThreeSame
  simp only [WP.spec_ok]
  bool_close

@[step]
theorem ok_two_misc_spec (q u size op : U32) :
    checker.ok_two_misc q u size op ⦃ r => r = Sfi.okTwoMisc q.val u.val size.val op.val ⦄ := by
  unfold checker.ok_two_misc Sfi.okTwoMisc
  simp only [WP.spec_ok]
  bool_close

@[step]
theorem ok_across_spec (q u size op : U32) :
    checker.ok_across q u size op ⦃ r => r = Sfi.okAcross q.val u.val size.val op.val ⦄ := by
  unfold checker.ok_across Sfi.okAcross
  simp only [WP.spec_ok]
  bool_close

@[step]
theorem ok_imm_shift_spec (q op immh opc : U32) :
    checker.ok_imm_shift q op immh opc ⦃ r => r = Sfi.okImmShift q.val op.val immh.val opc.val ⦄ := by
  unfold checker.ok_imm_shift Sfi.okImmShift
  split
  · next h =>
    have h0 : immh.val = 0 := by scalar_tac
    step*
  · next h =>
    have h0 : immh.val ≠ 0 := by
      intro hc; apply h; scalar_tac
    simp only [WP.spec_ok, beq_iff_eq, h0, ↓reduceIte]
    bool_close

@[step]
theorem ins_size_spec (imm5 : U32) :
    checker.ins_size imm5 ⦃ r => r.val = Sfi.insSize imm5.val ⦄ := by
  unfold checker.ins_size Sfi.insSize
  step*

@[step]
theorem ins_to_gpr_spec (q op imm5 imm4 : U32) :
    checker.ins_to_gpr q op imm5 imm4 ⦃ r => r = Sfi.insToGpr q.val op.val imm5.val imm4.val ⦄ := by
  unfold checker.ins_to_gpr Sfi.insToGpr
  step*
  rw [← size_post]
  bool_close
  simp_all

@[step]
theorem ins_from_gpr_spec (q op imm5 imm4 : U32) :
    checker.ins_from_gpr q op imm5 imm4 ⦃ r => r = Sfi.insFromGpr q.val op.val imm5.val imm4.val ⦄ := by
  unfold checker.ins_from_gpr Sfi.insFromGpr
  step*
  rw [← size_post]
  bool_close
  simp_all

@[step]
theorem ins_vec_spec (q op imm5 imm4 : U32) :
    checker.ins_vec q op imm5 imm4 ⦃ r => r = Sfi.insVec q.val op.val imm5.val imm4.val ⦄ := by
  unfold checker.ins_vec Sfi.insVec
  step*
  rw [← size_post]
  bool_close
  simp_all

@[step]
theorem fmov_pair_spec (sf ftype rmode : U32) :
    checker.fmov_pair sf ftype rmode ⦃ r => r = Sfi.fmovPair sf.val ftype.val rmode.val ⦄ := by
  unfold checker.fmov_pair Sfi.fmovPair
  simp only [WP.spec_ok]
  bool_close

@[step]
theorem fmov_to_gpr_spec (sf ftype rmode op : U32) :
    checker.fmov_to_gpr sf ftype rmode op ⦃ r => r = Sfi.fmovToGpr sf.val ftype.val rmode.val op.val ⦄ := by
  unfold checker.fmov_to_gpr Sfi.fmovToGpr
  step*
  rw [b_post]
  bool_close

@[step]
theorem fmov_from_gpr_spec (sf ftype rmode op : U32) :
    checker.fmov_from_gpr sf ftype rmode op ⦃ r => r = Sfi.fmovFromGpr sf.val ftype.val rmode.val op.val ⦄ := by
  unfold checker.fmov_from_gpr Sfi.fmovFromGpr
  step*
  rw [b_post]
  bool_close

@[step]
theorem ok_fixed_spec (toGpr : Bool) (sf ftype rmode op scale : U32) :
    checker.ok_fixed toGpr sf ftype rmode op scale ⦃ r =>
      r = Sfi.okFixed toGpr sf.val ftype.val rmode.val op.val scale.val ⦄ := by
  unfold checker.ok_fixed Sfi.okFixed
  simp only [WP.spec_ok]
  cases toGpr <;> bool_close

@[step]
theorem ok_fp1_spec (ftype op : U32) :
    checker.ok_fp1 ftype op ⦃ r => r = Sfi.okFp1 ftype.val op.val ⦄ := by
  unfold checker.ok_fp1 Sfi.okFp1
  simp only [WP.spec_ok]
  bool_close

@[step]
theorem vector_spec (w : U32) :
    checker.vector w ⦃ r => absInstr r = .alu w.bv.toNat Sfi.XZR Sfi.XZR Sfi.XZR ⦄ := by
  unfold checker.vector
  simp [absInstr, checker.XZR, Sfi.XZR]

@[step]
theorem vector_to_gpr_spec (w : U32) :
    checker.vector_to_gpr w ⦃ r => absInstr r = .alu w.bv.toNat (Sfi.regZr w.bv 0) Sfi.XZR Sfi.XZR ⦄ := by
  unfold checker.vector_to_gpr
  step*
  simp [absInstr, checker.XZR, Sfi.XZR, *]

@[step]
theorem vector_from_gpr_spec (w : U32) :
    checker.vector_from_gpr w ⦃ r =>
      absInstr r = .alu w.bv.toNat Sfi.XZR (Sfi.regZr w.bv 5) (Sfi.regZr w.bv 5) ⦄ := by
  unfold checker.vector_from_gpr
  step*
  simp [absInstr, checker.XZR, Sfi.XZR, *]

@[step]
theorem vector_if_spec (ok1 : Bool) (w : U32) :
    checker.vector_if ok1 w ⦃ r =>
      r.map absInstr = if ok1 then some (.alu w.bv.toNat Sfi.XZR Sfi.XZR Sfi.XZR) else none ⦄ := by
  unfold checker.vector_if
  cases ok1 <;> step* <;> simp [*]

set_option maxHeartbeats 4000000 in
/-- `decode_vec` does not panic and decodes as the rules do. -/
@[step]
theorem decode_vec_spec (w : U32) :
    checker.decode_vec w ⦃ r => r.map absInstr = Sfi.decodeVec w.bv ⦄ := by
  unfold checker.decode_vec
  step*
  all_goals
    unfold Sfi.decodeVec
    simp_all [UScalar.eq_equiv, bv_and_eq_iff, absInstr, absMode]
  -- What is left: the same condition, written another way on each side.
  all_goals (split <;> split <;> first | rfl | (exfalso; omega))

set_option maxHeartbeats 4000000 in
/-- `decode_fp` does not panic and decodes as the rules do. -/
@[step]
theorem decode_fp_spec (w : U32) :
    checker.decode_fp w ⦃ r => r.map absInstr = Sfi.decodeFp w.bv ⦄ := by
  unfold checker.decode_fp
  step*
  all_goals
    unfold Sfi.decodeFp
    simp_all [UScalar.eq_equiv, bv_and_eq_iff, absInstr, absMode]
  -- What is left: the same condition, written another way on each side.
  all_goals (split <;> split <;> first | rfl | (exfalso; omega))

end CheckerProof
