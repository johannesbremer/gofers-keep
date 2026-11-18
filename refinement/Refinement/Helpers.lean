import Refinement.Basic

open Aeneas Aeneas.Std Result

set_option maxRecDepth 2048

namespace Refinement
open nucleus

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

end Refinement
