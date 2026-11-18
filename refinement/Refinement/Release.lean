import Refinement.Helpers

open Aeneas Aeneas.Std Result

set_option maxRecDepth 2048

namespace Refinement
open nucleus

/-- `release` does not panic and does what the model's `release` does. -/
theorem release_spec {n : Nucleus} {m : Machine} {s : HostAbi.State} (h : Sim n m s)
    (t f : Usize) (ht : t.val < 3) (hf : f.val < 8) :
    Nucleus.release n t f ⦃ _ n' => Sim n' m (HostAbi.release s t.val f.val) ⦄ := by
  have hu := h.used t.val ht
  have hd := h.debt t.val ht
  have ho := h.owner f.val
  have hn := h.nmap f.val hf
  have hf8 : f.val < (8#usize).val := by scalar_tac
  have ht3 : t.val < (3#usize).val := by scalar_tac
  unfold Nucleus.release HostAbi.release
  step*
  · -- still mapped
    have hvn : u32At n.nmap f.val = i.val := readD_eq i_post
    have hi0 : i.val ≠ 0 := by scalar_tac
    have : ¬ (s.rmap f.val = []) := by
      intro he; rw [he, hvn] at hn; simp at hn; omega
    simpa [this] using h
  · -- released
    have hvn : u32At n.nmap f.val = i.val := readD_eq i_post
    have hi0 : i.val = 0 := by scalar_tac
    have hb : b = true := by assumption
    have hu' := self1_post
    have hd' := self1_post1
    subst self1_post2
    have hc : s.owner f.val = HostAbi.Owner.tenant t.val ∧ s.rmap f.val = [] := by
      refine ⟨?_, ?_⟩
      · rw [ho]; simpa [hb] using b_post
      · apply List.eq_nil_of_length_eq_zero; rw [hn, hvn]; exact hi0
    simp only [hc, and_self, ite_true]
    exact { h with
      owner := by
        intro g
        by_cases hg : g = f.val <;>
          simp [HostAbi.update, readD_set _ _ _ _ _ _ hf8, hg, h.owner g, absOwner]
      image := by
        intro g j hgj
        rw [Array.set_val_eq, List.getElem?_set] at hgj
        by_cases hg : f.val = g
        · simp [hg] at hgj
        · simp [hg] at hgj; exact h.image g j hgj
      used := by
        intro t' ht'
        by_cases hg : t' = t.val <;>
          simp [HostAbi.update, readD_set _ _ _ _ _ _ ht3, hg, h.used t' ht']
        rw [hu, hu']
      debt := by
        intro t' ht'
        by_cases hg : t' = t.val <;>
          simp [HostAbi.update, readD_set _ _ _ _ _ _ ht3, hg, h.debt t' ht']
        rw [hd, hd'] }

end Refinement
