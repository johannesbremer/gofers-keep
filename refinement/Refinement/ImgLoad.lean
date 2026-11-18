import Refinement.Helpers

open Aeneas Aeneas.Std Result

set_option maxRecDepth 2048

namespace Refinement
open nucleus

/-- `img_load` does not panic and does what the model's `imgLoad` does. -/
theorem img_load_spec {n : Nucleus} {m : Machine} {s : HostAbi.State} (h : Sim n m s)
    (i f : Usize) (d : U64) (hi : i.val < 2) (hf : f.val < 8) :
    Nucleus.img_load hwModel n i f d m ⦃ _ n' m' =>
      Sim n' m' (HostAbi.imgLoad s i.val f.val d.val) ⦄ := by
  have ho := h.owner f.val
  have hf8 : f.val < (8#usize).val := by scalar_tac
  unfold Nucleus.img_load HostAbi.imgLoad
  simp only [hwModel]
  step*
  have hb : b = true := by assumption
  have hc : s.owner f.val = HostAbi.Owner.free := by rw [ho]; simpa [hb] using b_post
  simp only [hc, ite_true]
  exact { h with
    owner := by
      intro g
      by_cases hg : g = f.val <;>
        simp [HostAbi.update, a_post, readD_set _ _ _ _ _ _ hf8, hg, h.owner g, absOwner]
    image := by
      intro g j hgj
      rw [a_post, Array.set_val_eq, List.getElem?_set] at hgj
      by_cases hg : f.val = g
      · simp [hg] at hgj; rw [← hgj.2]; exact hi
      · simp [hg] at hgj; exact h.image g j hgj
    nmap := by
      intro g hg8
      by_cases hg : g = f.val <;>
        simp [HostAbi.update, a1_post, readD_set _ _ _ _ _ _ hf8, hg, h.nmap g hg8]
    rnodup := by
      intro g
      by_cases hg : g = f.val <;> simp [HostAbi.update, hg, h.rnodup g]
    rexact := by
      intro g l hl
      by_cases hg : g = f.val
      · simp [HostAbi.update, hg] at hl
      · simp [HostAbi.update, hg] at hl; exact h.rexact g l hl
    mem := by simp [h.mem] }

end Refinement
