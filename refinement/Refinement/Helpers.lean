import Refinement.Basic

open Aeneas Aeneas.Std Result

set_option maxRecDepth 2048

namespace Refinement
open nucleus

/-- Saturating subtraction on `u32` is subtraction on natural numbers. -/
theorem u32_saturating_sub_val (x y : U32) :
    (core.num.U32.saturating_sub x y).val = x.val - y.val := by
  have hx : x.val - y.val < 2 ^ 32 := by scalar_tac
  unfold core.num.U32.saturating_sub UScalar.saturating_sub
  show (BitVec.ofNat _ (Max.max 0 (x.val - y.val))).toNat = x.val - y.val
  rw [BitVec.toNat_ofNat, Nat.zero_max]
  exact Nat.mod_eq_of_lt hx

@[step]
theorem u32_saturating_sub_spec (x y : U32) :
    lift (core.num.U32.saturating_sub x y) ⦃ r => r.val = x.val - y.val ⦄ := by
  simp [lift, u32_saturating_sub_val]

/-- `is_free` does not panic and says whether the frame is free. -/
@[step]
theorem is_free_spec (n : Nucleus) (f : Usize) (hf : f.val < 8) :
    Nucleus.is_free n f ⦃ b => b = decide (ownerAt n.owner f.val = .free) ⦄ := by
  unfold Nucleus.is_free
  step as ⟨o, ho⟩
  have hv : ownerAt n.owner f.val = absOwner o := readD_eq ho
  cases o <;> simp_all [absOwner]

/-- `owned_by` does not panic and says whether the tenant owns the frame. -/
@[step]
theorem owned_by_spec (n : Nucleus) (f t : Usize) (hf : f.val < 8) :
    Nucleus.owned_by n f t ⦃ b => b = decide (ownerAt n.owner f.val = .tenant t.val) ⦄ := by
  unfold Nucleus.owned_by
  step as ⟨o, ho⟩
  have hv : ownerAt n.owner f.val = absOwner o := readD_eq ho
  cases o <;> simp_all [absOwner]
  scalar_tac

/-- `give_back` does not panic. It frees the frame and lowers the tenant's
frame count and debt by one, stopping at zero. -/
@[step]
theorem give_back_spec (n : Nucleus) (t f : Usize) (ht : t.val < 3) (hf : f.val < 8) :
    Nucleus.give_back n t f ⦃ n' => ∃ u d : U32,
      u.val = u32At n.used t.val - 1 ∧ d.val = u32At n.debt t.val - 1 ∧
      n' = { n with owner := n.owner.set f Owner.Free, used := n.used.set t u,
                    debt := n.debt.set t d } ⦄ := by
  unfold Nucleus.give_back
  step as ⟨a, ha⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨a1, ha1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨a2, ha2⟩
  have hvu : u32At n.used t.val = i.val := readD_eq hi
  have hvd : u32At n.debt t.val = i2.val := readD_eq hi2
  refine ⟨i1, i3, ?_, ?_, ?_⟩
  · rw [hvu]; exact hi1
  · rw [hvd]; exact hi3
  · subst ha ha1 ha2; rfl

end Refinement
