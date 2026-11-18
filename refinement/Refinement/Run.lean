import Refinement.Step

/-! Runs of the whole system against the model: operations of the core,
interleaved with what the hardware does on its own while tenant code runs. -/

open Aeneas Aeneas.Std Result

set_option maxRecDepth 2048

namespace Refinement
open nucleus

/-! ## What the hardware does on its own -/

/-- Translation on core `c` as the hardware does it: a cached TLB entry if
there is one, else the core's page table. -/
def mTranslate (n : Nucleus) (m : Machine) (c : Nat) (l : HostAbi.Loc) : Option HostAbi.Pte :=
  match m.tlb c l with
  | some e => some e
  | none => ptAt n.pt l

/-- Steps of the hardware while tenant code runs: a store, a change of the
registers, and filling or evicting a TLB entry. -/
inductive HwEvent where
  | write (t : Nat) (c : Nat) (a v : Nat) (d : Nat)
  | compute (t : Nat) (c : Usize) (r : U64)
  | tlbFill (c : Nat) (l : HostAbi.Loc)
  | tlbEvict (c : Nat) (l : HostAbi.Loc)

/-- Registers only change on cores that exist. -/
def HwEvent.ok : HwEvent → Prop
  | .compute _ c _ => c.val < 2
  | _ => True

def hwStep (n : Nucleus) (m : Machine) : HwEvent → Machine
  | .write t c a v d =>
    match mTranslate n m c ⟨t, a, v⟩ with
    | some e => if e.perms.w = true then { m with mem := HostAbi.update m.mem e.frame d } else m
    | none => m
  | .compute t c r =>
    match curAt n.cur c.val with
    | some (t', _) => if t' = t then { m with creg := HostAbi.update m.creg c.val r } else m
    | none => m
  | .tlbFill c l =>
    { m with tlb := fun c' l' => if c' = c ∧ l' = l then ptAt n.pt l else m.tlb c' l' }
  | .tlbEvict c l =>
    { m with tlb := fun c' l' => if c' = c ∧ l' = l then none else m.tlb c' l' }

/-- The model's operation for a step of the hardware. -/
def absHw : HwEvent → HostAbi.Op
  | .write t c a v d => .write t c a v d
  | .compute t c r => .compute t c.val r.val
  | .tlbFill c l => .tlbFill c l
  | .tlbEvict c l => .tlbEvict c l

/-- A step of the hardware keeps core and model related. -/
theorem hwStep_spec {n : Nucleus} {m : Machine} {s : HostAbi.State} (h : Sim n m s)
    (ev : HwEvent) (hok : ev.ok) : Sim n (hwStep n m ev) (HostAbi.step s (absHw ev)) := by
  cases ev with
  | write t c a v d =>
    have htr : mTranslate n m c ⟨t, a, v⟩ = HostAbi.translate s c ⟨t, a, v⟩ := by
      unfold mTranslate HostAbi.translate
      rw [h.tlb, h.pt]
      cases m.tlb c ⟨t, a, v⟩ <;> rfl
    simp only [hwStep, absHw, HostAbi.step, HostAbi.tenantWrite, htr]
    cases HostAbi.translate s c ⟨t, a, v⟩ with
    | none => exact h
    | some e =>
      by_cases hw : e.perms.w = true
      · simp only [hw, ite_true]
        exact { h with mem := by simp [h.mem] }
      · simp only [hw]
        exact h
  | compute t c r =>
    have hc : c.val < 2 := hok
    have hcur := h.cur c.val hc
    simp only [hwStep, absHw, HostAbi.step, HostAbi.compute, hcur]
    cases curAt n.cur c.val with
    | none => exact h
    | some p =>
      obtain ⟨t', k⟩ := p
      by_cases ht : t' = t
      · simp only [ht, ite_true]
        exact { h with
          creg := by
            intro c'
            by_cases hg : c' = c.val <;> simp [HostAbi.update, hg, h.creg c'] }
      · simp only [ht]
        exact h
  | tlbFill c l =>
    simp only [hwStep, absHw, HostAbi.step, HostAbi.tlbFill]
    exact { h with tlb := by funext c' l'; simp [h.tlb, h.pt] }
  | tlbEvict c l =>
    simp only [hwStep, absHw, HostAbi.step, HostAbi.tlbEvict]
    exact { h with tlb := by funext c' l'; simp [h.tlb] }

/-! ## Runs -/

/-- One event of a run: an operation of the core, or a step of the hardware. -/
inductive Event where
  | core (op : Op)
  | hw (ev : HwEvent)

/-- The system run on a list of events. -/
def runSys (n : Nucleus) (m : Machine) : List Event → Result (Nucleus × Machine)
  | [] => ok (n, m)
  | .core op :: es => do
    let (_, n', m') ← Nucleus.step hwModel n op m
    runSys n' m' es
  | .hw ev :: es => runSys n (hwStep n m ev) es

instance : DecidablePred InRange := fun op => by
  cases op <;> simp only [InRange] <;> infer_instance

/-- The model's operations for one event. Operations outside the core's
sizes are refused by the core and do not appear. -/
def modelOp : Event → List HostAbi.Op
  | .core op => if InRange op then [absOp op] else []
  | .hw ev => [absHw ev]

/-- The model's operations for a run. -/
def modelOps (es : List Event) : List HostAbi.Op := es.flatMap modelOp

/-- Every step of the hardware in the run is on a core that exists. -/
def EventsOk (es : List Event) : Prop := ∀ ev, Event.hw ev ∈ es → ev.ok

/-- Refinement. A run of the system from a state related to a model state
that satisfies the model's invariant never panics, and ends in a state
related to the model's run on the same events. -/
theorem run_spec {n : Nucleus} {m : Machine} {s : HostAbi.State} (hinv : HostAbi.Inv s)
    (h : Sim n m s) (es : List Event) (hok : EventsOk es) :
    runSys n m es ⦃ r =>
      Sim r.1 r.2 (HostAbi.run s (modelOps es)) ∧ HostAbi.Inv (HostAbi.run s (modelOps es)) ⦄ := by
  induction es generalizing n m s with
  | nil =>
    simp only [runSys, WP.spec_ok]
    exact ⟨h, hinv⟩
  | cons e es ih =>
    have hok' : EventsOk es := fun ev hev => hok ev (List.mem_cons_of_mem _ hev)
    cases e with
    | core op =>
      unfold runSys
      step with step_spec hinv h op as ⟨r, n', m', hs⟩
      rcases hs with ⟨hin, hsim⟩ | ⟨hout, rfl, rfl⟩
      · have hm : modelOps (.core op :: es) = absOp op :: modelOps es := by
          simp [modelOps, modelOp, hin]
        rw [hm]
        exact ih (HostAbi.step_inv hinv (absOp op)) hsim hok'
      · have hm : modelOps (.core op :: es) = modelOps es := by
          simp [modelOps, modelOp, hout]
        rw [hm]
        exact ih hinv h hok'
    | hw ev =>
      have hm : modelOps (.hw ev :: es) = absHw ev :: modelOps es := by
        simp [modelOps, modelOp]
      unfold runSys
      rw [hm]
      exact ih (HostAbi.step_inv hinv (absHw ev))
        (hwStep_spec h ev (hok ev (List.mem_cons_self ..))) hok'

/-- Noninterference for the Rust core. Take two runs of the system that
start in states related to model states which tenant `u` cannot tell apart,
and whose events, as the model sees them, are the same where `u` can see them.
Then neither run panics, and the final states are related to model states
that `u` cannot tell apart.

This is `HostAbi.noninterference` carried over to the code by `run_spec`. -/
theorem core_noninterference (u : HostAbi.TenantId) {n n' : Nucleus} {m m' : Machine}
    {s s' : HostAbi.State} (hinv : HostAbi.Inv s) (hinv' : HostAbi.Inv s')
    (h : Sim n m s) (h' : Sim n' m' s') (he : HostAbi.Eqv u s s') (es es' : List Event)
    (hok : EventsOk es) (hok' : EventsOk es')
    (hv : HostAbi.Valid s (modelOps es)) (hv' : HostAbi.Valid s' (modelOps es'))
    (hp : (modelOps es).filter (HostAbi.vis u) = (modelOps es').filter (HostAbi.vis u)) :
    runSys n m es ⦃ r => runSys n' m' es' ⦃ r' =>
      ∃ t t', Sim r.1 r.2 t ∧ Sim r'.1 r'.2 t' ∧ HostAbi.Eqv u t t' ⦄ ⦄ :=
  WP.spec_mono (run_spec hinv h es hok) fun _ hr =>
    WP.spec_mono (run_spec hinv' h' es' hok') fun _ hr' =>
      ⟨_, _, hr.1, hr'.1,
        HostAbi.noninterference (modelOps es) (modelOps es') hinv hinv' he hv hv' hp⟩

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
