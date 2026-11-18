import Refinement.Helpers

open Aeneas Aeneas.Std Result

set_option maxRecDepth 2048

namespace Refinement
open nucleus

/-- `dispatch` does not panic and does what the model's `dispatch` does. -/
theorem dispatch_spec {n : Nucleus} {m : Machine} {s : HostAbi.State} (h : Sim n m s)
    (c t k : Usize) (hc : c.val < 2) (ht : t.val < 3) (hk : k.val < 2) :
    Nucleus.dispatch hwModel n c t k m ⦃ _ n' m' =>
      Sim n' m' (HostAbi.dispatch s c.val t.val k.val) ⦄ := by
  have hsv := h.saved t.val k.val ht hk
  have hcur := h.cur c.val hc
  have hst := h.stopped t.val ht
  have hc2 : c.val < (2#usize).val := by scalar_tac
  have ht3 : t.val < (3#usize).val := by scalar_tac
  have hk2 : k.val < (2#usize).val := by scalar_tac
  unfold Nucleus.dispatch HostAbi.dispatch
  simp only [hwModel]
  step*
  all_goals have hv : savedAt n.saved t.val k.val = regs.map (·.val) :=
    (readD_eq a_post).trans (readD_eq regs_post)
  · -- no saved state
    have hr : regs = none := by assumption
    have : s.saved t.val k.val = none := by rw [hsv, hv, hr]; rfl
    simpa [this] using h
  all_goals have hr : regs = some r := by assumption
  all_goals have hsr : s.saved t.val k.val = some r.val := by rw [hsv, hv, hr]; rfl
  all_goals have hvc : curAt n.cur c.val = absCur running := readD_eq running_post
  all_goals simp only [hsr]
  · -- the core is not idle
    have hsome : running.isSome = true := by assumption
    obtain ⟨⟨t1, k1⟩, hp⟩ := Option.isSome_iff_exists.mp hsome
    have : ¬ (s.cur c.val = none) := by rw [hcur, hvc, hp]; simp [absCur]
    simpa [this] using h
  all_goals have hnone : running = none := Option.not_isSome_iff_eq_none.mp (by assumption)
  all_goals have hrun : s.cur c.val = none := by rw [hcur, hvc, hnone]; rfl
  all_goals have hvs : boolAt n.stopped t.val = b1 := readD_eq b1_post
  · -- stopped
    have hb1 : b1 = true := by assumption
    have : ¬ (s.stopped t.val = false) := by rw [hst, hvs]; simp [hb1]
    simpa [this] using h
  · -- dispatched
    have hb1 : ¬ b1 = true := by assumption
    have hns : s.stopped t.val = false := by rw [hst, hvs]; simpa using hb1
    simp only [hrun, hns, and_self, ite_true]
    subst index_mut_back_post a3_post a1_post
    exact { h with
      cur := by
        intro c' hc'
        by_cases hg : c' = c.val <;>
          simp [HostAbi.update, readD_set _ _ _ _ _ _ hc2, hg, h.cur c' hc', absCur]
      curOk := by
        intro c' t' k' hck
        rw [Array.set_val_eq, List.getElem?_set] at hck
        by_cases hg : c.val = c'
        · simp [hg] at hck; rw [← hck.2.2]; exact hk
        · simp [hg] at hck; exact h.curOk c' t' k' hck
      saved := by
        intro t' k' ht' hk'
        by_cases hg : t' = t.val
        · subst hg
          have hrow : savedAt n.saved t.val k' = readD a2 k' none (Option.map (·.val)) :=
            readD_eq a2_post
          by_cases hgk : k' = k.val <;>
            simp [readD_set _ _ _ _ _ _ ht3, readD_set _ _ _ _ _ _ hk2, hgk,
              h.saved t.val k' ht hk', hrow]
        · simp [readD_set _ _ _ _ _ _ ht3, hg, h.saved t' k' ht' hk']
      creg := by
        intro c'
        by_cases hg : c' = c.val <;> simp [HostAbi.update, hg, h.creg c'] }

end Refinement
