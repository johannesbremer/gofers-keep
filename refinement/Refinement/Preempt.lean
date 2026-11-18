import Refinement.Helpers

open Aeneas Aeneas.Std Result

set_option maxRecDepth 2048

namespace Refinement
open nucleus

/-- `preempt` does not panic and does what the model's `preempt` does. -/
theorem preempt_spec {n : Nucleus} {m : Machine} {s : HostAbi.State} (h : Sim n m s)
    (t c : Usize) (ht : t.val < 3) (hc : c.val < 2) :
    Nucleus.preempt hwModel n t c m ⦃ _ n' m' =>
      Sim n' m' (HostAbi.preempt s t.val c.val) ⦄ := by
  have hcur := h.cur c.val hc
  have hc2 : c.val < (2#usize).val := by scalar_tac
  have ht3 : t.val < (3#usize).val := by scalar_tac
  unfold Nucleus.preempt HostAbi.preempt
  simp only [hwModel]
  step as ⟨running, hrunning⟩
  have hvc : curAt n.cur c.val = absCur running := readD_eq hrunning
  rcases running with _ | ⟨t1, k⟩
  · -- idle
    have : s.cur c.val = none := by rw [hcur, hvc]; rfl
    simpa [this] using h
  · have hsc : s.cur c.val = some (t1.val, k.val) := by rw [hcur, hvc]; rfl
    have hk : k.val < 2 := h.curOk c.val t1 k (by
      rw [List.getElem?_eq_getElem (by scalar_tac), ← hrunning])
    have hk2 : k.val < (2#usize).val := by scalar_tac
    simp only [hsc]
    step*
    have ht1 : t1 = t := by assumption
    subst ht1
    subst index_mut_back_post a1_post a2_post
    exact { h with
      cur := by
        intro c' hc'
        by_cases hg : c' = c.val <;>
          simp [HostAbi.update, readD_set _ _ _ _ _ _ hc2, hg, h.cur c' hc', absCur]
      curOk := by
        intro c' t' k' hck
        rw [Array.set_val_eq, List.getElem?_set] at hck
        by_cases hg : c.val = c'
        · simp [hg] at hck
        · simp [hg] at hck; exact h.curOk c' t' k' hck
      saved := by
        intro t' k' ht' hk'
        by_cases hg : t' = t1.val
        · subst hg
          have hrow : savedAt n.saved t1.val k' = readD a k' none (Option.map (·.val)) :=
            readD_eq a_post
          by_cases hgk : k' = k.val <;>
            simp [readD_set _ _ _ _ _ _ ht3, readD_set _ _ _ _ _ _ hk2, hgk,
              h.saved t1.val k' ht hk', hrow, h.creg c.val]
        · simp [readD_set _ _ _ _ _ _ ht3, hg, h.saved t' k' ht' hk'] }

end Refinement
