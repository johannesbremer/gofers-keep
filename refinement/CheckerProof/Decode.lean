/-
  The Rust checker against the Lean rules: the decoder.
-/
import CheckerProof.VectorDecode

open Aeneas Aeneas.Std Result

set_option maxRecDepth 2048

namespace CheckerProof

/-- `load_store` does not panic and picks load or store as the rules do. -/
@[step]
theorem load_store_spec (w : U32) (m : checker.Mode) :
    checker.load_store w m ⦃ r => r.map absInstr =
      if Sfi.fld w.bv 22 2 = 0 then some (.str (Sfi.regZr w.bv 0) (absMode m))
      else if Sfi.fld w.bv 22 2 = 1 then some (.ldr (Sfi.regZr w.bv 0) (absMode m))
      else none ⦄ := by
  unfold checker.load_store
  step*
  · have h0 : opc.val = 0 := by scalar_tac
    simp [opc_post, t_post, absInstr, h0]
  · have h0 : opc.val ≠ 0 := by scalar_tac
    have h1 : opc.val = 1 := by scalar_tac
    simp [opc_post, t_post, absInstr, h1]
  · have h0 : opc.val ≠ 0 := by scalar_tac
    have h1 : opc.val ≠ 1 := by scalar_tac
    simp [opc_post, h0, h1]

/-- `mask_levels` does not panic and gives the size of the rules. -/
@[step]
theorem mask_levels_spec (n imms : U32) :
    checker.mask_levels n imms ⦃ r => r.val = Sfi.maskLevels n.val imms.val ⦄ := by
  unfold checker.mask_levels Sfi.maskLevels
  step*

/-- `mask_ok` does not panic and says what the rules say: whether a
logical immediate has a bit mask. -/
@[step]
theorem mask_ok_spec (n imms immr : U32) :
    checker.mask_ok n imms immr ⦃ r => r = Sfi.maskOk n.val imms.val immr.val ⦄ := by
  unfold checker.mask_ok Sfi.maskOk
  have hl : Sfi.maskLevels n.val imms.val ≤ 63 := by
    unfold Sfi.maskLevels
    repeat' split
    all_goals omega
  step*

set_option maxHeartbeats 2000000 in
/-- `decode_rest` does not panic and decodes as the rules do. -/
@[step]
theorem decode_rest_spec (w : U32) :
    checker.decode_rest w ⦃ r => r.map absInstr = Sfi.decodeRest w.bv ⦄ := by
  unfold checker.decode_rest
  step*
  all_goals
    unfold Sfi.decodeRest
    simp_all [UScalar.eq_equiv, bv_and_eq_iff, bv_eq_iff, absInstr, absMode, checker.XZR, Sfi.XZR]

set_option maxHeartbeats 2000000 in
/-- `decode_more` does not panic and decodes as the rules do. -/
@[step]
theorem decode_more_spec (w : U32) :
    checker.decode_more w ⦃ r => r.map absInstr = Sfi.decodeMore w.bv ⦄ := by
  unfold checker.decode_more
  step*
  all_goals
    unfold Sfi.decodeMore
    simp_all [UScalar.eq_equiv, bv_and_eq_iff, bv_eq_iff, absInstr, absMode]

set_option maxHeartbeats 2000000 in
/-- `decode` does not panic and decodes as the rules do. -/
theorem decode_spec (w : U32) :
    checker.decode w ⦃ r => r.map absInstr = Sfi.decode w.bv ⦄ := by
  unfold checker.decode
  step*
  all_goals
    unfold Sfi.decode
    simp_all [UScalar.eq_equiv, bv_and_eq_iff, bv_eq_iff, absInstr, absMode]

end CheckerProof
