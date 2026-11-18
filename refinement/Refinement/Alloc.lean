import Refinement.Helpers

open Aeneas Aeneas.Std Result

set_option maxRecDepth 2048

namespace Refinement
open nucleus

/-- `alloc` does not panic and does what the model's `alloc` does. -/
theorem alloc_spec {n : Nucleus} {m : Machine} {s : HostAbi.State} (h : Sim n m s)
    (t f : Usize) (ht : t.val < 3) (hf : f.val < 8) :
    Nucleus.alloc hwModel n t f m ⦃ _ n' m' => Sim n' m' (HostAbi.alloc s t.val f.val) ⦄ := by
  have hu := h.used t.val ht
  have hl := h.limit t.val ht
  have hs := h.stopped t.val ht
  have ho := h.owner f.val
  have hf8 : f.val < (8#usize).val := by scalar_tac
  have ht3 : t.val < (3#usize).val := by scalar_tac
  unfold Nucleus.alloc HostAbi.alloc
  simp only [hwModel]
  step*
  · -- over the limit
    have hvu : u32At n.used t.val = i.val := readD_eq i_post
    have hvl : u32At n.limit t.val = i1.val := readD_eq i1_post
    have : ¬ (s.used t.val < s.limit t.val) := by rw [hu, hl, hvu, hvl]; scalar_tac
    simpa [this] using h
  · -- stopped
    have hb1 : b1 = true := by assumption
    have hvs : boolAt n.stopped t.val = b1 := readD_eq b1_post
    have : ¬ (s.stopped t.val = false) := by rw [hs, hvs]; simp [hb1]
    simpa [this] using h
  · -- granted
    have hvu : u32At n.used t.val = i.val := readD_eq i_post
    have hvl : u32At n.limit t.val = i1.val := readD_eq i1_post
    have hvs : boolAt n.stopped t.val = b1 := readD_eq b1_post
    have hlt : i.val < i1.val := by scalar_tac
    have hb : b = true := by assumption
    have hb1 : ¬ b1 = true := by assumption
    have hc : s.owner f.val = HostAbi.Owner.free ∧ s.used t.val < s.limit t.val ∧
        s.stopped t.val = false := by
      refine ⟨?_, ?_, ?_⟩
      · rw [ho]; simpa [hb] using b_post
      · rw [hu, hl, hvu, hvl]; exact hlt
      · rw [hs, hvs]; simpa using hb1
    simp only [hc, and_self, ite_true]
    exact { h with
      owner := by
        intro g
        by_cases hg : g = f.val <;>
          simp [HostAbi.update, a_post, readD_set _ _ _ _ _ _ hf8, hg, h.owner g, absOwner]
      image := by
        intro g j hgj
        rw [a_post, Array.set_val_eq, List.getElem?_set] at hgj
        by_cases hg : f.val = g
        · simp [hg] at hgj
        · simp [hg] at hgj; exact h.image g j hgj
      used := by
        intro t' ht'
        by_cases hg : t' = t.val <;>
          simp [HostAbi.update, a2_post, readD_set _ _ _ _ _ _ ht3, hg, h.used t' ht']
        rw [hu, hvu]; omega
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
