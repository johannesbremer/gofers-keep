import Refinement.Stop
import Refinement.ReclaimReq
import Refinement.Alloc
import Refinement.Release
import Refinement.ImgLoad
import Refinement.Dispatch
import Refinement.Preempt
import Refinement.Map
import Refinement.Reap

/-! The core's `step` against the model. -/

open Aeneas Aeneas.Std Result

set_option maxRecDepth 2048

namespace Refinement
open nucleus

/-- The model's operation for an operation of the core. -/
def absOp : Op → HostAbi.Op
  | .Alloc t f => .alloc t.val f.val
  | .Release t f => .release t.val f.val
  | .Map l f p => .map l.t.val l.a.val l.v.val f.val (absPerms p)
  | .Unmap l => .unmap l.t.val l.a.val l.v.val
  | .Preempt t c => .preempt t.val c.val
  | .Dispatch c t k => .dispatch c.val t.val k.val
  | .ReclaimReq t k => .reclaimReq t.val k.val
  | .Stop t => .stop t.val
  | .Reap t f => .reap t.val f.val
  | .ImgLoad i f d => .imgLoad i.val f.val d.val

/-- Every index of the operation is inside the core's sizes. -/
def InRange : Op → Prop
  | .Alloc t f | .Release t f | .Reap t f => t.val < 3 ∧ f.val < 8
  | .Map l f _ => (l.t.val < 3 ∧ l.a.val < 2 ∧ l.v.val < 3) ∧ f.val < 8
  | .Unmap l => l.t.val < 3 ∧ l.a.val < 2 ∧ l.v.val < 3
  | .Preempt t c => t.val < 3 ∧ c.val < 2
  | .Dispatch c t k => c.val < 2 ∧ t.val < 3 ∧ k.val < 2
  | .ReclaimReq t _ | .Stop t => t.val < 3
  | .ImgLoad i f _ => i.val < 2 ∧ f.val < 8

theorem loc_in_range_spec (l : Loc) :
    Loc.in_range l ⦃ b => b = true ↔ (l.t.val < 3 ∧ l.a.val < 2 ∧ l.v.val < 3) ⦄ := by
  unfold Loc.in_range
  simp only [NTENANTS, NAS, NPAGES]
  split <;> (try split) <;> simp only [WP.spec_ok] <;> simp <;> scalar_tac

theorem op_in_range_spec (op : Op) : Op.in_range op ⦃ b => b = true ↔ InRange op ⦄ := by
  unfold Op.in_range
  cases op <;> simp only [InRange, NTENANTS, NFRAMES, NCORES, NVCPUS, NIMAGES]
  case Map l f p =>
    step with loc_in_range_spec as ⟨b, hb⟩
    split <;> simp only [WP.spec_ok] <;> simp_all
  case Unmap l => exact loc_in_range_spec l
  all_goals (repeat' split) <;> simp only [WP.spec_ok] <;> simp <;> scalar_tac

/-- The core's `step` does not panic. If the operation is inside the core's
sizes, it does what the model's `step` does; otherwise it changes nothing. -/
theorem step_spec {n : Nucleus} {m : Machine} {s : HostAbi.State} (hinv : HostAbi.Inv s)
    (h : Sim n m s) (op : Op) :
    Nucleus.step hwModel n op m ⦃ _ n' m' =>
      (InRange op ∧ Sim n' m' (HostAbi.step s (absOp op))) ∨
      (¬ InRange op ∧ n' = n ∧ m' = m) ⦄ := by
  unfold Nucleus.step
  step with op_in_range_spec as ⟨b, hb⟩
  split
  · rename_i hbt
    have hr : InRange op := hb.mp hbt
    cases op <;> simp only [InRange] at hr <;> simp only [absOp, HostAbi.step]
    case Alloc t f =>
      step with alloc_spec h t f hr.1 hr.2 as ⟨r, n', m', hs⟩
      exact Or.inl ⟨hb.mp hbt, hs⟩
    case Release t f =>
      step with release_spec h t f hr.1 hr.2 as ⟨r, n', hs⟩
      exact Or.inl ⟨hb.mp hbt, hs⟩
    case Map l f p =>
      step with map_spec h l f p hr.1.1 hr.1.2.1 hr.1.2.2 hr.2 as ⟨r, n', hs⟩
      exact Or.inl ⟨hb.mp hbt, hs⟩
    case Unmap l =>
      step with unmap_spec hinv h l hr.1 hr.2.1 hr.2.2 as ⟨r, n', m', hs⟩
      exact Or.inl ⟨hb.mp hbt, hs⟩
    case Preempt t c =>
      step with preempt_spec h t c hr.1 hr.2 as ⟨r, n', m', hs⟩
      exact Or.inl ⟨hb.mp hbt, hs⟩
    case Dispatch c t k =>
      step with dispatch_spec h c t k hr.1 hr.2.1 hr.2.2 as ⟨r, n', m', hs⟩
      exact Or.inl ⟨hb.mp hbt, hs⟩
    case ReclaimReq t k =>
      step with reclaim_req_spec h t k hr as ⟨r, n', hs⟩
      exact Or.inl ⟨hb.mp hbt, hs⟩
    case Stop t =>
      step with stop_spec h t hr as ⟨r, n', hs⟩
      exact Or.inl ⟨hb.mp hbt, hs⟩
    case Reap t f =>
      step with reap_spec hinv h t f hr.1 hr.2 as ⟨r, n', m', hs⟩
      exact Or.inl ⟨hb.mp hbt, hs⟩
    case ImgLoad i f d =>
      step with img_load_spec h i f d hr.1 hr.2 as ⟨r, n', m', hs⟩
      exact Or.inl ⟨hb.mp hbt, hs⟩
  · rename_i hbf
    have hr : ¬ InRange op := fun hin => hbf (hb.mpr hin)
    simp only [WP.spec_ok]
    exact Or.inr ⟨hr, rfl, rfl⟩

end Refinement
