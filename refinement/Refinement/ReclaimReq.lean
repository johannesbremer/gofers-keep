import Refinement.Basic

open Aeneas Aeneas.Std Result

set_option maxRecDepth 2048

namespace Refinement
open nucleus

/-- `reclaim_req` does not panic and does what the model's `reclaimReq` does. -/
theorem reclaim_req_spec {n : Nucleus} {m : Machine} {s : HostAbi.State} (h : Sim n m s)
    (t : Usize) (k : U32) (ht : t.val < 3) :
    Nucleus.reclaim_req n t k ⦃ _ n' => Sim n' m (HostAbi.reclaimReq s t.val k.val) ⦄ := by
  have hu := h.used t.val ht
  have hf := h.floor t.val ht
  have hd := h.debt t.val ht
  unfold Nucleus.reclaim_req HostAbi.reclaimReq
  step*
  all_goals have hvu : u32At n.used t.val = i.val := readD_eq i_post
  all_goals have hvf : u32At n.floor t.val = i1.val := readD_eq i1_post
  · have : ¬ (s.floor t.val + s.debt t.val + k.val ≤ s.used t.val) := by
      rw [hu, hf, hvu, hvf]; scalar_tac
    simpa [this] using h
  all_goals have hvd : u32At n.debt t.val = i2.val := readD_eq i2_post
  · have : ¬ (s.floor t.val + s.debt t.val + k.val ≤ s.used t.val) := by
      rw [hu, hf, hd, hvu, hvf, hvd]; scalar_tac
    simpa [this] using h
  · have : ¬ (s.floor t.val + s.debt t.val + k.val ≤ s.used t.val) := by
      rw [hu, hf, hd, hvu, hvf, hvd]; scalar_tac
    simpa [this] using h
  · have : s.floor t.val + s.debt t.val + k.val ≤ s.used t.val := by
      rw [hu, hf, hd, hvu, hvf, hvd]; scalar_tac
    simp only [this, ite_true]
    exact { h with
      debt := by
        intro t' ht'
        by_cases ht'' : t' = t.val <;>
          simp [HostAbi.update, a_post, readD_set _ _ _ _ _ _ (by scalar_tac : t.val < (3#usize).val),
            h.debt t' ht', ht'']
        rw [hd, hvd]; scalar_tac }

end Refinement
