import Refinement.Basic

open Aeneas Aeneas.Std Result

set_option maxRecDepth 2048

namespace Refinement
open nucleus

/-- `stop` does not panic and does what the model's `stop` does. -/
theorem stop_spec {n : Nucleus} {m : Machine} {s : HostAbi.State} (h : Sim n m s)
    (t : Usize) (ht : t.val < 3) :
    Nucleus.stop n t ⦃ _ n' => Sim n' m (HostAbi.stop s t.val) ⦄ := by
  have hd := h.debt t.val ht
  unfold Nucleus.stop HostAbi.stop
  step*
  all_goals have hv : u32At n.debt t.val = i.val := readD_eq i_post
  · rename_i hz
    have : s.debt t.val = 0 := by rw [hd, hv, hz]; rfl
    simpa [this] using h
  · rename_i hz
    have hpos : 0 < s.debt t.val := by rw [hd, hv]; scalar_tac
    simp only [hpos, ite_true]
    exact { h with
      stopped := by
        intro t' ht'
        simp [HostAbi.update, a_post, readD_set _ _ _ _ _ _ (by scalar_tac : t.val < (3#usize).val),
          h.stopped t' ht'] }

end Refinement
