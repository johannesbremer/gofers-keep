/-
  Abstract model of the nucleus's memory isolation, for the `map` and `unmap`
  calls of the host ABI, the MMU's handling of tenant loads and stores, and the
  control plane's `assign`.

  Main results:
  * every operation preserves `Inv` (each mapping points at a frame owned by
    the tenant whose page table holds it);
  * an operation by any actor other than `u` leaves `view s u` unchanged;
  * what `u` reads is determined by `view s u`;
  * hence (`reads_unaffected`) no sequence of operations by other actors
    changes anything `u` can read.

  Core Lean 4 only; check with `lean HostAbi.lean`.
-/
namespace HostAbi

abbrev TenantId := Nat
abbrev Frame := Nat
/-- Virtual page number (address >> 12). -/
abbrev VPage := Nat
/-- Contents of one frame, abstracted to a single value. -/
abbrev Data := Nat

structure Perms where
  r : Bool
  w : Bool
  x : Bool
deriving DecidableEq, Repr

structure Pte where
  frame : Frame
  perms : Perms
deriving DecidableEq, Repr

structure State where
  /-- `none` means the frame is in the free pool. -/
  owner : Frame → Option TenantId
  /-- One address space per tenant, to keep the model small. -/
  pt : TenantId → VPage → Option Pte
  mem : Frame → Data

def update {α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else g x

@[simp] theorem update_same {α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β) :
    update g a b a = b := by simp [update]

@[simp] theorem update_other {α β : Type} [DecidableEq α] (g : α → β) {a x : α} (b : β)
    (h : x ≠ a) : update g a b x = g x := by simp [update, h]

/-- Every mapping points at a frame owned by the tenant whose page table holds it. -/
def Inv (s : State) : Prop :=
  ∀ t v e, s.pt t v = some e → s.owner e.frame = some t

/-- What tenant `u` can observe: its page table and the contents of the frames it owns. -/
def view (s : State) (u : TenantId) : (VPage → Option Pte) × (Frame → Option Data) :=
  (s.pt u, fun f => if s.owner f = some u then some (s.mem f) else none)

/-! ## Host ABI calls (made by tenant `t`'s Sentry) -/

/-- `map`: install a mapping to a frame the caller owns. Fails, leaving the
state unchanged, if the frame is not the caller's or the page is already mapped. -/
def map (s : State) (t : TenantId) (v : VPage) (f : Frame) (p : Perms) : State :=
  if s.owner f = some t ∧ s.pt t v = none then
    { s with pt := update s.pt t (update (s.pt t) v (some ⟨f, p⟩)) }
  else s

/-- `unmap`: remove a mapping from the caller's page table. -/
def unmap (s : State) (t : TenantId) (v : VPage) : State :=
  { s with pt := update s.pt t (update (s.pt t) v none) }

/-! ## The MMU, executing tenant `t`'s own code -/

/-- A store by tenant code, translated through the tenant's own page table.
Without a writable mapping it faults, which leaves the state unchanged. -/
def tenantWrite (s : State) (t : TenantId) (v : VPage) (d : Data) : State :=
  match s.pt t v with
  | some e => if e.perms.w then { s with mem := update s.mem e.frame d } else s
  | none => s

/-- A load by tenant code; `none` is a fault. -/
def tenantRead (s : State) (t : TenantId) (v : VPage) : Option Data :=
  match s.pt t v with
  | some e => if e.perms.r then some (s.mem e.frame) else none
  | none => none

/-! ## Control plane -/

/-- Give a free frame to tenant `t`, scrubbing it first. -/
def assign (s : State) (f : Frame) (t : TenantId) : State :=
  if s.owner f = none then
    { s with owner := update s.owner f (some t), mem := update s.mem f 0 }
  else s

/-! ## Invariant preservation -/

theorem map_inv {s : State} (h : Inv s) (t v f p) : Inv (map s t v f p) := by
  unfold map
  split
  · next hc =>
    intro t' v' e he
    simp only at he ⊢
    by_cases ht : t' = t
    · subst ht
      by_cases hv : v' = v
      · subst hv; simp at he; subst he; exact hc.1
      · simp [hv] at he; exact h _ _ _ he
    · simp [ht] at he; exact h _ _ _ he
  · exact h

theorem unmap_inv {s : State} (h : Inv s) (t v) : Inv (unmap s t v) := by
  intro t' v' e he
  simp only [unmap] at he ⊢
  by_cases ht : t' = t
  · subst ht
    by_cases hv : v' = v
    · subst hv; simp at he
    · simp [hv] at he; exact h _ _ _ he
  · simp [ht] at he; exact h _ _ _ he

theorem tenantWrite_inv {s : State} (h : Inv s) (t v d) : Inv (tenantWrite s t v d) := by
  unfold tenantWrite
  split
  · split
    · exact h
    · exact h
  · exact h

theorem assign_inv {s : State} (h : Inv s) (f t) : Inv (assign s f t) := by
  unfold assign
  split
  · next hfree =>
    intro t' v' e he
    simp only at he ⊢
    have ho := h _ _ _ he
    have hne : e.frame ≠ f := by
      intro heq; rw [heq, hfree] at ho; cases ho
    simp [hne, ho]
  · exact h

/-! ## Isolation: other actors cannot change what `u` observes -/

theorem map_isolated (s : State) {t u} (hu : u ≠ t) (v f p) :
    view (map s t v f p) u = view s u := by
  unfold map
  split
  · simp [view, hu]
  · rfl

theorem unmap_isolated (s : State) {t u} (hu : u ≠ t) (v) :
    view (unmap s t v) u = view s u := by
  simp only [view, unmap]
  rw [update_other _ _ hu]
  rfl

/-- This is the case that needs `Inv`: the store lands in a frame the writer owns. -/
theorem tenantWrite_isolated {s : State} (h : Inv s) {t u} (hu : u ≠ t) (v d) :
    view (tenantWrite s t v d) u = view s u := by
  unfold tenantWrite
  split
  · next e he =>
    split
    · have ho := h _ _ _ he
      simp only [view, Prod.mk.injEq, true_and]
      funext f
      by_cases hf : f = e.frame
      · subst hf
        have : ¬ (some t = some u) := by intro heq; cases heq; exact hu rfl
        simp [ho, this]
      · simp [hf]
    · rfl
  · rfl

theorem assign_isolated (s : State) {t u} (hu : u ≠ t) (f) :
    view (assign s f t) u = view s u := by
  unfold assign
  split
  · next hfree =>
    simp only [view, Prod.mk.injEq, true_and]
    funext g
    by_cases hg : g = f
    · subst hg
      have : ¬ (some t = some u) := by intro heq; cases heq; exact hu rfl
      simp [hfree, this]
    · simp [hg]
  · rfl

/-! ## Observations are determined by the view -/

theorem tenantRead_of_view {s s' : State} (h : Inv s) (h' : Inv s') {u}
    (hv : view s' u = view s u) (v) : tenantRead s' u v = tenantRead s u v := by
  have hpt : s'.pt u = s.pt u := congrArg Prod.fst hv
  have hmem := congrArg Prod.snd hv
  unfold tenantRead
  rw [hpt]
  split
  · next e he =>
    split
    · have ho := h _ _ _ he
      have ho' := h' _ _ _ (hpt ▸ he)
      have := congrFun hmem e.frame
      simp [view, ho, ho'] at this
      rw [this]
    · rfl
  · rfl

/-! ## Arbitrary interleavings -/

inductive Op where
  | map (t : TenantId) (v : VPage) (f : Frame) (p : Perms)
  | unmap (t : TenantId) (v : VPage)
  | write (t : TenantId) (v : VPage) (d : Data)
  /-- Control-plane action on behalf of tenant `t`. -/
  | assign (f : Frame) (t : TenantId)

def Op.actor : Op → TenantId
  | .map t .. | .unmap t .. | .write t .. | .assign _ t => t

def step (s : State) : Op → State
  | .map t v f p => map s t v f p
  | .unmap t v => unmap s t v
  | .write t v d => tenantWrite s t v d
  | .assign f t => assign s f t

def run (s : State) (ops : List Op) : State := ops.foldl step s

theorem step_inv {s : State} (h : Inv s) (op : Op) : Inv (step s op) := by
  cases op with
  | map t v f p => exact map_inv h t v f p
  | unmap t v => exact unmap_inv h t v
  | write t v d => exact tenantWrite_inv h t v d
  | assign f t => exact assign_inv h f t

theorem step_isolated {s : State} (h : Inv s) {u} (op : Op) (hu : u ≠ op.actor) :
    view (step s op) u = view s u := by
  cases op with
  | map t v f p => exact map_isolated s hu v f p
  | unmap t v => exact unmap_isolated s hu v
  | write t v d => exact tenantWrite_isolated h hu v d
  | assign f t => exact assign_isolated s hu f

theorem run_inv {s : State} (h : Inv s) (ops : List Op) : Inv (run s ops) := by
  induction ops generalizing s with
  | nil => exact h
  | cons op ops ih => exact ih (step_inv h op)

theorem run_isolated {s : State} (h : Inv s) {u} (ops : List Op)
    (hu : ∀ op ∈ ops, u ≠ op.actor) : view (run s ops) u = view s u := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    have h1 := step_isolated h op (hu op (List.mem_cons_self ..))
    have h2 := ih (step_inv h op) (fun o ho => hu o (List.mem_cons_of_mem _ ho))
    simp only [run, List.foldl_cons] at h2 ⊢
    rw [h2, h1]

/-- No sequence of operations by other tenants or by the control plane on their
behalf changes anything tenant `u` can read. -/
theorem reads_unaffected {s : State} (h : Inv s) {u} (ops : List Op)
    (hu : ∀ op ∈ ops, u ≠ op.actor) (v : VPage) :
    tenantRead (run s ops) u v = tenantRead s u v :=
  tenantRead_of_view h (run_inv h ops) (run_isolated h ops hu) v

end HostAbi
