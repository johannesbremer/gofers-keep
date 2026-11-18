import Refinement.PageTable

open Aeneas Aeneas.Std Result

set_option maxRecDepth 2048

namespace Refinement
open nucleus

/-- `map` does not panic and does what the model's `map` does. -/
theorem map_spec {n : Nucleus} {m : Machine} {s : HostAbi.State} (h : Sim n m s)
    (l : Loc) (f : Usize) (p : Perms)
    (ht : l.t.val < 3) (ha : l.a.val < 2) (hv : l.v.val < 3) (hf : f.val < 8) :
    Nucleus.map n l f p ⦃ _ n' =>
      Sim n' m (HostAbi.map s l.t.val l.a.val l.v.val f.val (absPerms p)) ⦄ := by
  have hlen := rmap_length_le h f.val
  have hn := h.nmap f.val hf
  have hpt := h.pt ⟨l.t.val, l.a.val, l.v.val⟩
  have ht3 : l.t.val < (3#usize).val := by scalar_tac
  have ha2 : l.a.val < (2#usize).val := by scalar_tac
  have hv3 : l.v.val < (3#usize).val := by scalar_tac
  have hf8 : f.val < (8#usize).val := by scalar_tac
  unfold Nucleus.map HostAbi.map
  step with may_map_spec h as ⟨b, hb⟩
  step*
  · -- already mapped
    have hsome : old.isSome = true := by assumption
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hsome
    have : ¬ (s.pt ⟨l.t.val, l.a.val, l.v.val⟩ = none) := by
      rw [hpt, ptAt_eq a_post a1_post old_post, he]; simp
    simpa [this] using h
  · -- the count does not overflow
    have hvn : u32At n.nmap f.val = i.val := readD_eq i_post
    have : i.val ≤ 18 := by rw [← hvn, ← hn]; exact hlen
    scalar_tac
  · -- mapped
    have hvn : u32At n.nmap f.val = i.val := readD_eq i_post
    have hbt : b = true := by assumption
    have hold : old = none := Option.not_isSome_iff_eq_none.mp (by assumption)
    have hnone : s.pt ⟨l.t.val, l.a.val, l.v.val⟩ = none := by
      rw [hpt, ptAt_eq a_post a1_post old_post, hold]; rfl
    have hc : HostAbi.mayMap s l.t.val f.val (absPerms p) = true ∧
        s.pt ⟨l.t.val, l.a.val, l.v.val⟩ = none := ⟨by rw [← hb, hbt], hnone⟩
    simp only [hc, and_self, ite_true]
    subst index_mut_back_post index_mut_back1_post a4_post a5_post
    exact { h with
      pt := by
        intro l'
        rw [ptAt_set _ l' a2_post a3_post ht3 ha2 hv3]
        by_cases hl : l' = ⟨l.t.val, l.a.val, l.v.val⟩ <;>
          simp [HostAbi.update, hl, h.pt l', absPte]
      nmap := by
        intro g hg8
        by_cases hg : g = f.val <;>
          simp [HostAbi.update, readD_set _ _ _ _ _ _ hf8, hg, h.nmap g hg8]
        rw [hn, hvn, i1_post]
      rnodup := by
        intro g
        by_cases hg : g = f.val
        · simp only [HostAbi.update, hg, ite_true, List.nodup_cons]
          refine ⟨?_, h.rnodup f.val⟩
          intro hmem
          obtain ⟨e, he, _⟩ := h.rexact f.val _ hmem
          rw [hnone] at he; cases he
        · simp [HostAbi.update, hg, h.rnodup g]
      rexact := by
        intro g l' hl'
        by_cases hl : l' = ⟨l.t.val, l.a.val, l.v.val⟩
        · subst hl
          by_cases hg : g = f.val
          · exact ⟨⟨f.val, absPerms p⟩, by simp [HostAbi.update], hg.symm⟩
          · simp only [HostAbi.update, hg, ite_false] at hl'
            obtain ⟨e, he, _⟩ := h.rexact g _ hl'
            rw [hnone] at he; cases he
        · have hold' : l' ∈ s.rmap g := by
            by_cases hg : g = f.val
            · simp only [HostAbi.update, hg, ite_true, List.mem_cons] at hl'
              rcases hl' with h1 | h1
              · exact absurd h1 hl
              · rw [hg]; exact h1
            · simpa [HostAbi.update, hg] using hl'
          obtain ⟨e, he, hef⟩ := h.rexact g l' hold'
          exact ⟨e, by simp [HostAbi.update, hl, he], hef⟩ }

end Refinement
