import Refinement.PageTable

open Aeneas Aeneas.Std Result

set_option maxRecDepth 2048

namespace Refinement
open nucleus

/-- A frame that some page maps lies inside the core's sizes. -/
theorem mapped_frame_lt {n : Nucleus} {m : Machine} {s : HostAbi.State} (hinv : HostAbi.Inv s)
    (h : Sim n m s) {l : HostAbi.Loc} {e : HostAbi.Pte} (he : s.pt l = some e) : e.frame < 8 := by
  by_contra hge
  have hfree : ownerAt n.owner e.frame = HostAbi.Owner.free :=
    readD_outside _ _ _ _ (by simpa using Nat.le_of_not_lt hge)
  exact HostAbi.mayMap_not_free (hinv.own l e he) (by rw [h.owner, hfree])

/-- `unmap` does not panic and does what the model's `unmap` does. -/
theorem unmap_spec {n : Nucleus} {m : Machine} {s : HostAbi.State} (hinv : HostAbi.Inv s)
    (h : Sim n m s) (l : Loc) (ht : l.t.val < 3) (ha : l.a.val < 2) (hv : l.v.val < 3) :
    Nucleus.unmap hwModel n l m ⦃ _ n' m' =>
      Sim n' m' (HostAbi.unmap s l.t.val l.a.val l.v.val) ⦄ := by
  have hpt := h.pt ⟨l.t.val, l.a.val, l.v.val⟩
  have ht3 : l.t.val < (3#usize).val := by scalar_tac
  have ha2 : l.a.val < (2#usize).val := by scalar_tac
  have hv3 : l.v.val < (3#usize).val := by scalar_tac
  unfold Nucleus.unmap HostAbi.unmap
  simp only [hwModel]
  step as ⟨a, a_post⟩
  step as ⟨a1, a1_post⟩
  step as ⟨old, old_post⟩
  have hvo : ptAt n.pt ⟨l.t.val, l.a.val, l.v.val⟩ = old.map absPte :=
    ptAt_eq a_post a1_post old_post
  rcases old with _ | e
  · have : s.pt ⟨l.t.val, l.a.val, l.v.val⟩ = none := by rw [hpt, hvo]; rfl
    simpa [this] using h
  · have hse : s.pt ⟨l.t.val, l.a.val, l.v.val⟩ = some (absPte e) := by rw [hpt, hvo]; rfl
    have hfr : e.frame.val < 8 := mapped_frame_lt hinv h hse
    have hf8 : e.frame.val < (8#usize).val := by scalar_tac
    have hmem : (⟨l.t.val, l.a.val, l.v.val⟩ : HostAbi.Loc) ∈ s.rmap e.frame.val :=
      hinv.rmap _ _ hse
    have hn := h.nmap e.frame.val hfr
    have hpos : 0 < (s.rmap e.frame.val).length := List.length_pos_of_mem hmem
    simp only [hse]
    step*
    · -- the count is at least one
      have hvn : u32At n.nmap e.frame.val = i.val := readD_eq i_post
      have : 0 < i.val := by rw [← hvn, ← hn]; exact hpos
      scalar_tac
    · -- unmapped
      have hvn : u32At n.nmap e.frame.val = i.val := readD_eq i_post
      subst index_mut_back_post index_mut_back1_post a4_post a5_post
      exact { h with
        pt := by
          intro l'
          rw [ptAt_set _ l' a2_post a3_post ht3 ha2 hv3]
          by_cases hl : l' = ⟨l.t.val, l.a.val, l.v.val⟩ <;>
            simp [HostAbi.update, hl, h.pt l']
        nmap := by
          intro g hg8
          by_cases hg : g = e.frame.val
          · have hlen := length_filter_ne (s.rmap e.frame.val) ⟨l.t.val, l.a.val, l.v.val⟩
              (h.rnodup _) hmem
            simp only [HostAbi.update, absPte, hg, ite_true, readD_set _ _ _ _ _ _ hf8]
            rw [hn, hvn] at hlen
            omega
          · simp [HostAbi.update, absPte, readD_set _ _ _ _ _ _ hf8, hg, h.nmap g hg8]
        rnodup := by
          intro g
          by_cases hg : g = e.frame.val
          · simp only [HostAbi.update, absPte, hg, ite_true]
            exact (h.rnodup _).filter _
          · simp [HostAbi.update, absPte, hg, h.rnodup g]
        rexact := by
          intro g l' hl'
          by_cases hg : g = e.frame.val
          · simp only [HostAbi.update, absPte, hg, ite_true, List.mem_filter,
              decide_eq_true_eq] at hl'
            obtain ⟨e', he', hef⟩ := h.rexact _ l' hl'.1
            exact ⟨e', by simp [HostAbi.update, hl'.2, he'], by rw [hef, hg]⟩
          · have hold' : l' ∈ s.rmap g := by simpa [HostAbi.update, absPte, hg] using hl'
            obtain ⟨e', he', hef⟩ := h.rexact g l' hold'
            have hne : l' ≠ ⟨l.t.val, l.a.val, l.v.val⟩ := by
              rintro rfl
              rw [hse] at he'
              cases he'
              exact hg hef.symm
            exact ⟨e', by simp [HostAbi.update, hne, he'], hef⟩
        tlb := by
          funext c l'
          simp only [h.tlb, absLoc]
          by_cases hl : l' = ⟨l.t.val, l.a.val, l.v.val⟩ <;> simp [hl] }

end Refinement
