/-
  The Rust checker against the Lean rules: the decoder.
-/
import CheckerProof.Basic

open Aeneas Aeneas.Std Result

set_option maxRecDepth 2048

namespace CheckerProof

/-- The rules' addressing mode for a mode of the Rust checker. -/
def absMode : checker.Mode → Sfi.Mode
  | .Imm b off => .imm b.val off.val
  | .Uxtw b n => .uxtw b.val n.val

/-- The rules' instruction for an instruction of the Rust checker. -/
def absInstr : checker.Instr → Sfi.Instr
  | .Ldr t m => .ldr t.val (absMode m)
  | .Str t m => .str t.val (absMode m)
  | .AddUxtw d b n sh => .addUxtw d.val b.val n.val sh.val
  | .Mov d n => .mov d.val n.val
  | .Alu op d a b => .alu op.val d.val a.val b.val
  | .B off => .b off.val
  | .Bcond c off => .bcond c.val off.val
  | .Bl off => .bl off.val
  | .Br r => .br r.val
  | .Blr r => .blr r.val
  | .Ret => .ret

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
