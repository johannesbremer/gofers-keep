/-
  The Rust checker against the Lean rules: bit fields.

  `checker` is the Rust crate as translated by Aeneas, `Sfi` the rules.
-/
import Aeneas
import Checker
import Sfi.Word

open Aeneas Aeneas.Std Result

set_option maxRecDepth 2048

namespace CheckerProof

theorem two_pow_lt {n : Nat} (h : n < 32) : 2 ^ n < 4294967296 := by
  have : 2 ^ n < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) h
  simpa using this

theorem fld_lt (w : BitVec 32) (lo len : Nat) : Sfi.fld w lo len < 2 ^ len := by
  simp only [Sfi.fld, BitVec.extractLsb'_toNat]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- `fld` does not panic and extracts the bit field. -/
@[step]
theorem fld_spec (w lo len : U32) (hlo : lo.val < 32) (hlen : len.val < 32) :
    checker.fld w lo len ⦃ r => Sfi.fld w.bv lo.val len.val = r.val ∧ r.val < 2 ^ len.val ⦄ := by
  have hpos : 0 < 2 ^ len.val := Nat.two_pow_pos _
  have hsz : (1 <<< len.val) % U32.size = 2 ^ len.val := by
    rw [Nat.one_shiftLeft]
    apply Nat.mod_eq_of_lt
    have h32 : U32.size = 4294967296 := by scalar_tac
    rw [h32]
    exact two_pow_lt hlen
  unfold checker.fld
  step*
  have hi2 : i2.val = 2 ^ len.val - 1 := by rw [i2_post, i1_post, hsz]
  have heq : Sfi.fld w.bv lo.val len.val = (i &&& i2).val := by
    simp only [Sfi.fld, BitVec.extractLsb'_toNat, UScalar.bv_toNat]
    rw [UScalar.val_and, i_post, hi2, Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨heq, heq ▸ fld_lt _ _ _⟩


/-- `reg_sp` does not panic and reads a register field where 31 means `sp`. -/
@[step]
theorem reg_sp_spec (w lo : U32) (hlo : lo.val < 32) :
    checker.reg_sp w lo ⦃ r => Sfi.regSp w.bv lo.val = r.map (·.val) ⦄ := by
  unfold checker.reg_sp Sfi.regSp
  step*
  · have hv : r.val = 31 := by scalar_tac
    simp [r_post, hv]
  · have hv : r.val ≠ 31 := by scalar_tac
    simp [r_post, hv]

/-- `reg_zr` does not panic and reads a register field where 31 means the
zero register. -/
@[step]
theorem reg_zr_spec (w lo : U32) (hlo : lo.val < 32) :
    checker.reg_zr w lo ⦃ r => Sfi.regZr w.bv lo.val = r.val ⦄ := by
  unfold checker.reg_zr Sfi.regZr
  step*
  have hv : r.val = 31 := by scalar_tac
  simp [r_post, hv, checker.XZR]

/-- A `u32` keeps its value as an `i64`. -/
@[simp, scalar_tac_simps]
theorem hcast_u32_i64 (x : U32) : (UScalar.hcast IScalarTy.I64 x).val = x.val := by
  have h := UScalar.hcast_inBounds_spec .I64 x (by scalar_tac)
  simpa [lift, WP.spec_ok] using h

/-- `br_off` does not panic and reads a signed branch offset in bytes. -/
@[step]
theorem br_off_spec (w lo len : U32) (hlo : lo.val < 32) (hlen1 : 1 ≤ len.val)
    (hlen : len.val < 32) :
    checker.br_off w lo len ⦃ r => Sfi.brOff w.bv lo.val len.val = r.val ⦄ := by
  unfold checker.br_off Sfi.brOff
  step as ⟨x, hx, hxb⟩
  have hp := two_pow_lt hlen
  have hp1 : 2 ^ (len.val - 1) < 4294967296 := two_pow_lt (by omega)
  have hdbl : 2 ^ len.val = 2 * 2 ^ (len.val - 1) := by
    conv_lhs => rw [show len.val = (len.val - 1) + 1 by omega]
    rw [Nat.pow_succ]; omega
  step*
  all_goals
    have hhalf : half.val = 2 ^ (len.val - 1) := by
      rw [half_post, i_post, Nat.one_shiftLeft]
      apply Nat.mod_eq_of_lt
      have h32 : U32.size = 4294967296 := by scalar_tac
      rw [h32]; exact hp1
  all_goals
    have hnat : (BitVec.extractLsb' lo.val len.val w.bv).toNat = x.val := by rw [← hx]; rfl
  all_goals have hpow : 2 ^ len.val = 2 * half.val := by rw [hhalf]; exact hdbl
  · have hge : half.val ≤ x.val := by scalar_tac
    have hi1 : i1.val = x.val := by rw [i1_post]; simp
    have hi2 : i2.val = half.val := by rw [i2_post]; simp
    have hcond : ¬ (2 * x.val < 2 ^ len.val) := by rw [hpow]; omega
    rw [BitVec.toInt_eq_toNat_cond, hnat]
    simp only [hcond, ↓reduceIte]
    rw [hpow, r_post, i4_post, i3_post, hi1, hi2]
    push_cast
    rfl
  · have hlt : x.val < half.val := by scalar_tac
    have hi4 : i4.val = x.val := by rw [i4_post]; simp
    have hcond : 2 * x.val < 2 ^ len.val := by rw [hpow]; omega
    rw [BitVec.toInt_eq_toNat_cond, hnat]
    simp only [hcond, ↓reduceIte]
    rw [r_post, hi4]

/-- `scaled` does not panic and multiplies by the access size. -/
@[step]
theorem scaled_spec (x size : U32) (hx : x.val < 4096) (hs : size.val < 4) :
    checker.scaled x size ⦃ r => r.val = x.val * 2 ^ size.val ⦄ := by
  have hp : 2 ^ size.val ≤ 8 := by
    have : 2 ^ size.val ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have hsz : (1 <<< size.val) % U64.size = 2 ^ size.val := by
    rw [Nat.one_shiftLeft]
    apply Nat.mod_eq_of_lt
    have h64 : U64.size = 18446744073709551616 := by scalar_tac
    omega
  unfold checker.scaled
  step*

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

/-- A masked comparison of a word, as a comparison of numbers. -/
theorem bv_and_eq_iff (w : U32) (m v : Nat) (hm : m < 4294967296) (hv : v < 4294967296) :
    (w.bv &&& BitVec.ofNat 32 m = BitVec.ofNat 32 v) ↔ (w.val &&& m = v) := by
  rw [← BitVec.toNat_inj]
  simp [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hv]

/-- A comparison of a word with a constant, as a comparison of numbers. -/
theorem bv_eq_iff (w : U32) (v : Nat) (hv : v < 4294967296) :
    (w.bv = BitVec.ofNat 32 v) ↔ (w.val = v) := by
  rw [← BitVec.toNat_inj]
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

end CheckerProof
