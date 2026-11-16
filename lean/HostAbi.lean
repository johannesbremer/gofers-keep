/-
  Abstract model of the nucleus's memory isolation, for the `map`, `unmap` and
  `release` calls of the host ABI, the MMU's handling of tenant loads and
  stores through a TLB, the hardware filling and evicting TLB entries at any
  time, and the control plane's `assign`.

  A tenant has any number of address spaces (its Sentry's own and those of its
  applications). The nucleus keeps a reverse map from each frame to the
  locations that map it, and `release` returns a frame to the free pool only
  when that list is empty. `unmap` invalidates the TLB entry it removes;
  without that, the proof of `unmap_inv` fails.

  Main results:
  * every operation preserves `Inv`: each page-table entry points at a frame
    owned by the tenant that holds it, every TLB entry agrees with the current
    page table, and the reverse map lists every page-table entry;
  * hence (`free_unreachable`) no translation, cached or not, reaches a frame
    in the free pool: a released frame cannot be used after it is freed;
  * an operation by any actor other than `u` leaves `view s u` unchanged;
  * what `u` reads is determined by `view s u`;
  * hence (`reads_unaffected`) no sequence of operations by other actors
    changes anything `u` can read.

  Core Lean 4 only; check with `lean HostAbi.lean`.
-/
namespace HostAbi

abbrev TenantId := Nat
/-- An address space of a tenant, numbered within that tenant. -/
abbrev AsIdx := Nat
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

/-- A virtual page in one address space of one tenant. -/
structure Loc where
  t : TenantId
  a : AsIdx
  v : VPage
deriving DecidableEq, Repr

structure State where
  /-- `none` means the frame is in the free pool. -/
  owner : Frame → Option TenantId
  pt : Loc → Option Pte
  /-- Translations cached by the hardware, tagged by tenant and address space.
  They may outlive the page-table entry they came from until invalidated. -/
  tlb : Loc → Option Pte
  /-- The nucleus's reverse map: the locations that map each frame. -/
  rmap : Frame → List Loc
  mem : Frame → Data

def update {α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else g x

@[simp] theorem update_same {α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β) :
    update g a b a = b := by simp [update]

@[simp] theorem update_other {α β : Type} [DecidableEq α] (g : α → β) {a x : α} (b : β)
    (h : x ≠ a) : update g a b x = g x := by simp [update, h]

structure Inv (s : State) : Prop where
  /-- Every mapping points at a frame owned by the tenant that holds it. -/
  own : ∀ l e, s.pt l = some e → s.owner e.frame = some l.t
  /-- Every TLB entry is backed by the same page-table entry. -/
  coh : ∀ l e, s.tlb l = some e → s.pt l = some e
  /-- The reverse map lists every mapping of a frame. -/
  rmap : ∀ l e, s.pt l = some e → l ∈ s.rmap e.frame

/-- What tenant `u` can observe: its page tables, its TLB entries and the
contents of the frames it owns. -/
def view (s : State) (u : TenantId) :
    (AsIdx → VPage → Option Pte) × (AsIdx → VPage → Option Pte) × (Frame → Option Data) :=
  (fun a v => s.pt ⟨u, a, v⟩, fun a v => s.tlb ⟨u, a, v⟩,
   fun f => if s.owner f = some u then some (s.mem f) else none)

/-! ## Host ABI calls (made by tenant `t`'s Sentry) -/

/-- `map`: install a mapping to a frame the caller owns, and record it in the
reverse map. Fails, leaving the state unchanged, if the frame is not the
caller's or the page is already mapped. -/
def map (s : State) (t : TenantId) (a : AsIdx) (v : VPage) (f : Frame) (p : Perms) : State :=
  if s.owner f = some t ∧ s.pt ⟨t, a, v⟩ = none then
    { s with pt := update s.pt ⟨t, a, v⟩ (some ⟨f, p⟩),
             rmap := update s.rmap f (⟨t, a, v⟩ :: s.rmap f) }
  else s

/-- `unmap`: remove a mapping from one of the caller's address spaces,
invalidate its TLB entry, and drop it from the frame's reverse map. -/
def unmap (s : State) (t : TenantId) (a : AsIdx) (v : VPage) : State :=
  match s.pt ⟨t, a, v⟩ with
  | none => s
  | some e =>
    { s with pt := update s.pt ⟨t, a, v⟩ none,
             tlb := update s.tlb ⟨t, a, v⟩ none,
             rmap := update s.rmap e.frame
               ((s.rmap e.frame).filter (fun x => decide (x ≠ ⟨t, a, v⟩))) }

/-- `release`: return a frame the caller owns to the free pool. Fails if the
reverse map shows the frame is still mapped anywhere. -/
def release (s : State) (t : TenantId) (f : Frame) : State :=
  if s.owner f = some t ∧ s.rmap f = [] then
    { s with owner := update s.owner f none }
  else s

/-! ## The MMU and TLB, executing tenant `t`'s own code -/

/-- Translation: a cached TLB entry if there is one, else a page-table walk. -/
def translate (s : State) (l : Loc) : Option Pte :=
  match s.tlb l with
  | some e => some e
  | none => s.pt l

/-- A store by tenant code. Without a writable translation it faults, which
leaves the state unchanged. -/
def tenantWrite (s : State) (t : TenantId) (a : AsIdx) (v : VPage) (d : Data) : State :=
  match translate s ⟨t, a, v⟩ with
  | some e => if e.perms.w then { s with mem := update s.mem e.frame d } else s
  | none => s

/-- A load by tenant code; `none` is a fault. -/
def tenantRead (s : State) (t : TenantId) (a : AsIdx) (v : VPage) : Option Data :=
  match translate s ⟨t, a, v⟩ with
  | some e => if e.perms.r then some (s.mem e.frame) else none
  | none => none

/-- The hardware caches the current translation of a page, at any time. -/
def tlbFill (s : State) (l : Loc) : State :=
  { s with tlb := update s.tlb l (s.pt l) }

/-- The hardware drops a cached translation, at any time. -/
def tlbEvict (s : State) (l : Loc) : State :=
  { s with tlb := update s.tlb l none }

/-! ## Control plane -/

/-- Give a free frame to tenant `t`, scrubbing it first. -/
def assign (s : State) (f : Frame) (t : TenantId) : State :=
  if s.owner f = none then
    { s with owner := update s.owner f (some t), mem := update s.mem f 0 }
  else s

/-! ## Invariant preservation -/

theorem map_inv {s : State} (h : Inv s) (t a v f p) : Inv (map s t a v f p) := by
  unfold map
  split
  · next hc =>
    constructor
    · intro l e he
      simp only at he ⊢
      by_cases hl : l = ⟨t, a, v⟩
      · subst hl; simp at he; subst he; exact hc.1
      · simp [hl] at he; exact h.own _ _ he
    · intro l e he
      simp only at he ⊢
      by_cases hl : l = ⟨t, a, v⟩
      · subst hl; have := h.coh _ _ he; rw [hc.2] at this; cases this
      · simp [hl]; exact h.coh _ _ he
    · intro l e he
      simp only at he ⊢
      by_cases hl : l = ⟨t, a, v⟩
      · subst hl; simp at he; subst he; simp
      · simp [hl] at he
        have hm := h.rmap _ _ he
        by_cases hf : e.frame = f
        · rw [hf] at hm ⊢; simp [hm]
        · simp [hf, hm]
  · exact h

theorem unmap_inv {s : State} (h : Inv s) (t a v) : Inv (unmap s t a v) := by
  unfold unmap
  split
  · exact h
  · next e0 _ =>
    constructor
    · intro l e he
      simp only at he ⊢
      by_cases hl : l = ⟨t, a, v⟩
      · subst hl; simp at he
      · simp [hl] at he; exact h.own _ _ he
    · intro l e he
      simp only at he ⊢
      by_cases hl : l = ⟨t, a, v⟩
      · subst hl; simp at he
      · simp [hl] at he ⊢; exact h.coh _ _ he
    · intro l e he
      simp only at he ⊢
      by_cases hl : l = ⟨t, a, v⟩
      · subst hl; simp at he
      · simp [hl] at he
        have hm := h.rmap _ _ he
        by_cases hf : e.frame = e0.frame
        · rw [hf] at hm ⊢; simp [List.mem_filter, hm, hl]
        · simp [hf, hm]

theorem release_inv {s : State} (h : Inv s) (t f) : Inv (release s t f) := by
  unfold release
  split
  · next hc =>
    constructor
    · intro l e he
      simp only at he ⊢
      have hne : e.frame ≠ f := by
        intro heq
        have hm := h.rmap _ _ he
        rw [heq, hc.2] at hm
        cases hm
      simp [hne, h.own _ _ he]
    · exact h.coh
    · exact h.rmap
  · exact h

theorem tenantWrite_inv {s : State} (h : Inv s) (t a v d) : Inv (tenantWrite s t a v d) := by
  unfold tenantWrite
  split
  · split
    · exact ⟨h.own, h.coh, h.rmap⟩
    · exact h
  · exact h

theorem tlbFill_inv {s : State} (h : Inv s) (l) : Inv (tlbFill s l) := by
  refine ⟨h.own, ?_, h.rmap⟩
  intro l' e he
  simp only [tlbFill] at he ⊢
  by_cases hl : l' = l
  · subst hl; simpa using he
  · simp [hl] at he; exact h.coh _ _ he

theorem tlbEvict_inv {s : State} (h : Inv s) (l) : Inv (tlbEvict s l) := by
  refine ⟨h.own, ?_, h.rmap⟩
  intro l' e he
  simp only [tlbEvict] at he ⊢
  by_cases hl : l' = l
  · subst hl; simp at he
  · simp [hl] at he; exact h.coh _ _ he

theorem assign_inv {s : State} (h : Inv s) (f t) : Inv (assign s f t) := by
  unfold assign
  split
  · next hfree =>
    refine ⟨?_, h.coh, h.rmap⟩
    intro l e he
    simp only at he ⊢
    have ho := h.own _ _ he
    have hne : e.frame ≠ f := by
      intro heq; rw [heq, hfree] at ho; cases ho
    simp [hne, ho]
  · exact h

/-! ## No use after free -/

/-- Under `Inv` the TLB never disagrees with the page tables, so translation
is a page-table lookup. -/
theorem translate_eq_pt {s : State} (h : Inv s) (l : Loc) : translate s l = s.pt l := by
  unfold translate
  split
  · next e he => exact (h.coh _ _ he).symm
  · rfl

/-- No translation, through the page tables or the TLB, reaches a free frame. -/
theorem free_unreachable {s : State} (h : Inv s) {f} (hf : s.owner f = none) (l : Loc)
    {e : Pte} (he : translate s l = some e) : e.frame ≠ f := by
  rw [translate_eq_pt h] at he
  intro heq
  have ho := h.own _ _ he
  rw [heq, hf] at ho
  cases ho

/-! ## Isolation: other actors cannot change what `u` observes -/

theorem map_isolated (s : State) {t u} (hu : u ≠ t) (a v f p) :
    view (map s t a v f p) u = view s u := by
  unfold map
  split
  · simp [view, update, hu]
  · rfl

theorem unmap_isolated (s : State) {t u} (hu : u ≠ t) (a v) :
    view (unmap s t a v) u = view s u := by
  unfold unmap
  split
  · rfl
  · simp [view, update, hu]

theorem release_isolated (s : State) {t u} (hu : u ≠ t) (f) :
    view (release s t f) u = view s u := by
  unfold release
  split
  · next hc =>
    simp only [view, Prod.mk.injEq, true_and]
    funext g
    by_cases hg : g = f
    · subst hg
      have : ¬ (some t = some u) := by intro heq; cases heq; exact hu rfl
      simp [hc.1, this]
    · simp [hg]
  · rfl

/-- This is the case that needs `Inv`: the store lands in a frame the writer owns. -/
theorem tenantWrite_isolated {s : State} (h : Inv s) {t u} (hu : u ≠ t) (a v d) :
    view (tenantWrite s t a v d) u = view s u := by
  unfold tenantWrite
  split
  · next e he =>
    split
    · rw [translate_eq_pt h] at he
      have ho := h.own _ _ he
      simp only [view, Prod.mk.injEq, true_and]
      funext f
      by_cases hf : f = e.frame
      · subst hf
        have : ¬ (some t = some u) := by intro heq; cases heq; exact hu rfl
        simp [ho, this]
      · simp [hf]
    · rfl
  · rfl

theorem tlbFill_isolated (s : State) {l : Loc} {u} (hu : u ≠ l.t) :
    view (tlbFill s l) u = view s u := by
  have : ∀ a v, (⟨u, a, v⟩ : Loc) ≠ l := by intro a v heq; subst heq; exact hu rfl
  simp [view, tlbFill, this]; rfl

theorem tlbEvict_isolated (s : State) {l : Loc} {u} (hu : u ≠ l.t) :
    view (tlbEvict s l) u = view s u := by
  have : ∀ a v, (⟨u, a, v⟩ : Loc) ≠ l := by intro a v heq; subst heq; exact hu rfl
  simp [view, tlbEvict, this]; rfl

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
    (hv : view s' u = view s u) (a v) : tenantRead s' u a v = tenantRead s u a v := by
  have hpt : s'.pt ⟨u, a, v⟩ = s.pt ⟨u, a, v⟩ := congrFun (congrFun (congrArg Prod.fst hv) a) v
  have hmem := congrArg (fun x => x.2.2) hv
  unfold tenantRead
  rw [translate_eq_pt h', translate_eq_pt h, hpt]
  split
  · next e he =>
    split
    · have ho := h.own _ _ he
      have ho' := h'.own _ _ (hpt ▸ he)
      have := congrFun hmem e.frame
      simp [view, ho, ho'] at this
      rw [this]
    · rfl
  · rfl

/-! ## Arbitrary interleavings -/

inductive Op where
  | map (t : TenantId) (a : AsIdx) (v : VPage) (f : Frame) (p : Perms)
  | unmap (t : TenantId) (a : AsIdx) (v : VPage)
  | release (t : TenantId) (f : Frame)
  | write (t : TenantId) (a : AsIdx) (v : VPage) (d : Data)
  /-- The hardware, while running tenant `l.t`'s code. -/
  | tlbFill (l : Loc)
  | tlbEvict (l : Loc)
  /-- Control-plane action on behalf of tenant `t`. -/
  | assign (f : Frame) (t : TenantId)

def Op.actor : Op → TenantId
  | .map t .. | .unmap t .. | .release t _ | .write t .. | .assign _ t => t
  | .tlbFill l | .tlbEvict l => l.t

def step (s : State) : Op → State
  | .map t a v f p => map s t a v f p
  | .unmap t a v => unmap s t a v
  | .release t f => release s t f
  | .write t a v d => tenantWrite s t a v d
  | .tlbFill l => tlbFill s l
  | .tlbEvict l => tlbEvict s l
  | .assign f t => assign s f t

def run (s : State) (ops : List Op) : State := ops.foldl step s

theorem step_inv {s : State} (h : Inv s) (op : Op) : Inv (step s op) := by
  cases op with
  | map t a v f p => exact map_inv h t a v f p
  | unmap t a v => exact unmap_inv h t a v
  | release t f => exact release_inv h t f
  | write t a v d => exact tenantWrite_inv h t a v d
  | tlbFill l => exact tlbFill_inv h l
  | tlbEvict l => exact tlbEvict_inv h l
  | assign f t => exact assign_inv h f t

theorem step_isolated {s : State} (h : Inv s) {u} (op : Op) (hu : u ≠ op.actor) :
    view (step s op) u = view s u := by
  cases op with
  | map t a v f p => exact map_isolated s hu a v f p
  | unmap t a v => exact unmap_isolated s hu a v
  | release t f => exact release_isolated s hu f
  | write t a v d => exact tenantWrite_isolated h hu a v d
  | tlbFill l => exact tlbFill_isolated s hu
  | tlbEvict l => exact tlbEvict_isolated s hu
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

/-- No sequence of operations by other tenants, by the hardware while running
them, or by the control plane on their behalf changes anything tenant `u` can
read, in any of its address spaces. -/
theorem reads_unaffected {s : State} (h : Inv s) {u} (ops : List Op)
    (hu : ∀ op ∈ ops, u ≠ op.actor) (a : AsIdx) (v : VPage) :
    tenantRead (run s ops) u a v = tenantRead s u a v :=
  tenantRead_of_view h (run_inv h ops) (run_isolated h ops hu) a v

end HostAbi
