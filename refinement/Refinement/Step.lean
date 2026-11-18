import Refinement.Stop
import Refinement.ReclaimReq
import Refinement.Alloc
import Refinement.Release
import Refinement.ImgLoad
import Refinement.Dispatch
import Refinement.Preempt
import Refinement.Map
import Refinement.Reap

/-! The core's `step`, and runs of it, against the model. -/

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

/-! ## Runs -/

/-- The core run on a list of operations, with the hardware of `hwModel`. -/
def runCore (n : Nucleus) (m : Machine) : List Op → Result (Nucleus × Machine)
  | [] => ok (n, m)
  | op :: ops => do
    let (_, n', m') ← Nucleus.step hwModel n op m
    runCore n' m' ops

instance : DecidablePred InRange := fun op => by
  cases op <;> simp only [InRange] <;> infer_instance

/-- The model's operations for a run of the core: operations outside the
core's sizes are refused by the core and do not appear. -/
def modelOps (ops : List Op) : List HostAbi.Op :=
  (ops.filter (fun op => decide (InRange op))).map absOp

/-- Refinement. A run of the core from a state related to a model state that
satisfies the model's invariant never panics, and ends in a state related to
the model's run on the same operations. -/
theorem run_spec {n : Nucleus} {m : Machine} {s : HostAbi.State} (hinv : HostAbi.Inv s)
    (h : Sim n m s) (ops : List Op) :
    runCore n m ops ⦃ r =>
      Sim r.1 r.2 (HostAbi.run s (modelOps ops)) ∧ HostAbi.Inv (HostAbi.run s (modelOps ops)) ⦄ := by
  induction ops generalizing n m s with
  | nil =>
    simp only [runCore, WP.spec_ok]
    exact ⟨h, hinv⟩
  | cons op ops ih =>
    unfold runCore
    step with step_spec hinv h op as ⟨r, n', m', hs⟩
    rcases hs with ⟨hin, hsim⟩ | ⟨hout, rfl, rfl⟩
    · have hm : modelOps (op :: ops) = absOp op :: modelOps ops := by simp [modelOps, hin]
      rw [hm]
      exact ih (HostAbi.step_inv hinv (absOp op)) hsim
    · have hm : modelOps (op :: ops) = modelOps ops := by simp [modelOps, hout]
      rw [hm]
      exact ih hinv h

/-- Noninterference for the Rust core. Take two runs of the core that start
in states related to model states which tenant `u` cannot tell apart, and
whose operations, as the model sees them, are the same where `u` can see them.
Then neither run panics, and the final states are related to model states
that `u` cannot tell apart.

This is `HostAbi.noninterference` carried over to the code by `run_spec`. -/
theorem core_noninterference (u : HostAbi.TenantId) {n n' : Nucleus} {m m' : Machine}
    {s s' : HostAbi.State} (hinv : HostAbi.Inv s) (hinv' : HostAbi.Inv s')
    (h : Sim n m s) (h' : Sim n' m' s') (he : HostAbi.Eqv u s s') (ops ops' : List Op)
    (hv : HostAbi.Valid s (modelOps ops)) (hv' : HostAbi.Valid s' (modelOps ops'))
    (hp : (modelOps ops).filter (HostAbi.vis u) = (modelOps ops').filter (HostAbi.vis u)) :
    runCore n m ops ⦃ r => runCore n' m' ops' ⦃ r' =>
      ∃ t t', Sim r.1 r.2 t ∧ Sim r'.1 r'.2 t' ∧ HostAbi.Eqv u t t' ⦄ ⦄ :=
  WP.spec_mono (run_spec hinv h ops) fun _ hr =>
    WP.spec_mono (run_spec hinv' h' ops') fun _ hr' =>
      ⟨_, _, hr.1, hr'.1,
        HostAbi.noninterference (modelOps ops) (modelOps ops') hinv hinv' he hv hv' hp⟩

/-- What "cannot tell apart" means for the core's own state: tenant `u` has
the same page tables, the same TLB entries, the same frames with the same
contents, the same saved registers and the same frame count in both. -/
theorem same_view {u : HostAbi.TenantId} (hu : u < 3) {n n' : Nucleus} {m m' : Machine}
    {s s' : HostAbi.State} (h : Sim n m s) (h' : Sim n' m' s') (he : HostAbi.Eqv u s s') :
    (∀ l : HostAbi.Loc, l.t = u → ptAt n.pt l = ptAt n'.pt l) ∧
    (∀ c (l : HostAbi.Loc), l.t = u → m.tlb c l = m'.tlb c l) ∧
    (∀ f, ownerAt n.owner f = .tenant u ↔ ownerAt n'.owner f = .tenant u) ∧
    (∀ f, ownerAt n.owner f = .tenant u → m.mem f = m'.mem f) ∧
    (∀ k, k < 2 → savedAt n.saved u k = savedAt n'.saved u k) ∧
    u32At n.used u = u32At n'.used u := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl; rw [← h.pt l, ← h'.pt l]; exact he.pt l hl
  · intro c l hl; rw [← h.tlb, ← h'.tlb]; exact he.tlb c l hl
  · intro f; rw [← h.owner f, ← h'.owner f]; exact (he.fr f).1
  · intro f hf
    rw [← h.owner f] at hf
    rw [← h.mem, ← h'.mem]
    exact ((he.fr f).2.1 hf).1
  · intro k hk; rw [← h.saved u k hu hk, ← h'.saved u k hu hk]; exact he.saved k
  · rw [← h.used u hu, ← h'.used u hu]; exact he.used

end Refinement
