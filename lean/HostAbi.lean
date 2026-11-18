/-
  Abstract model of the nucleus, for the design in `docs/DESIGN.md`.

  What is modelled:
  * several cores, each with its own TLB that the hardware fills and evicts
    at any time, and its own register file;
  * tenants with several address spaces and several virtual CPUs;
  * the memory calls `alloc`, `release`, `map` and `unmap`, with a reverse map
    from each frame to the locations that map it;
  * the context switch (`preempt`, `dispatch`), with scheduling decisions as
    inputs from an unproven policy layer;
  * memory reclaim: the policy asks a tenant above its reserved floor to
    return frames, may stop a tenant that owes frames, and takes a stopped
    tenant's frames back (`reap`);
  * read-only image frames shared by the tenants that hold a grant.

  Main results:
  * every operation preserves `Inv`;
  * `noninterference`: two runs that start in states tenant `u` cannot tell
    apart, and that contain the same operations visible to `u`, end in states
    `u` cannot tell apart. The operations visible to `u` are its own, the
    policy's decisions about `u` (when it runs, whether it gets a frame, how
    many frames it must return), and image loads. So nothing else about other
    tenants, neither their data nor their actions, reaches `u`;
  * `unaffected`: operations invisible to `u` change nothing `u` can observe;
  * `reach_owned`, `free_unreachable`, `image_readonly`: what a translation,
    cached or not, can reach;
  * `stop_above_floor`, `keeps_frames`: a tenant at or below its floor is
    never stopped, and a tenant loses a frame only by releasing it or by
    being stopped.

  Simplifications are listed in the README under "Not modelled yet".

  Core Lean 4 only; check with `lean HostAbi.lean`.
-/
namespace HostAbi

abbrev TenantId := Nat
/-- An address space of a tenant, numbered within that tenant. -/
abbrev AsIdx := Nat
/-- A virtual CPU of a tenant, numbered within that tenant. -/
abbrev VcpuIdx := Nat
abbrev Core := Nat
abbrev ImageId := Nat
abbrev Frame := Nat
/-- Virtual page number (address >> 12). -/
abbrev VPage := Nat
/-- Contents of one frame, abstracted to a single value. -/
abbrev Data := Nat
/-- Every register tenant code can read or write, abstracted to one value. -/
abbrev Regs := Nat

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

inductive Owner where
  | free
  | tenant (t : TenantId)
  /-- Read-only data of an image layer, shared by the tenants granted it. -/
  | image (i : ImageId)
deriving DecidableEq, Repr

structure State where
  /-- Configuration, fixed at tenant creation: the most frames a tenant may
  hold, the number it is guaranteed, and the images it may map. -/
  limit : TenantId → Nat
  floor : TenantId → Nat
  grant : TenantId → ImageId → Bool
  owner : Frame → Owner
  /-- Frames held by a tenant, as counted by the nucleus. -/
  used : TenantId → Nat
  /-- Frames a tenant has been asked to return and has not returned yet. -/
  debt : TenantId → Nat
  stopped : TenantId → Bool
  pt : Loc → Option Pte
  /-- Translations cached by each core, tagged by tenant and address space.
  They may outlive the page-table entry they came from until invalidated. -/
  tlb : Core → Loc → Option Pte
  /-- The nucleus's reverse map: the locations that map each frame. -/
  rmap : Frame → List Loc
  mem : Frame → Data
  /-- The virtual CPU a core is running, if any. -/
  cur : Core → Option (TenantId × VcpuIdx)
  /-- A core's register file. It keeps its contents while the core is idle. -/
  creg : Core → Regs
  /-- Registers of a virtual CPU that is not running; `none` while it runs. -/
  saved : TenantId → VcpuIdx → Option Regs

@[grind] def update {α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else g x

@[simp] theorem update_same {α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β) :
    update g a b a = b := by simp [update]

@[simp] theorem update_other {α β : Type} [DecidableEq α] (g : α → β) {a x : α} (b : β)
    (h : x ≠ a) : update g a b x = g x := by simp [update, h]

/-- Whether tenant `t` may map frame `f` with permissions `p`: its own frames
with any permissions, frames of an image it was granted without write. -/
def mayMap (s : State) (t : TenantId) (f : Frame) (p : Perms) : Bool :=
  match s.owner f with
  | .tenant t' => decide (t' = t)
  | .image i => s.grant t i && !p.w
  | .free => false

/-- Remove a translation if it points at frame `f`. -/
def dropFrame (f : Frame) (o : Option Pte) : Option Pte :=
  match o with
  | some e => if e.frame = f then none else some e
  | none => none

structure Inv (s : State) : Prop where
  /-- Every mapping points at a frame its holder may map that way. -/
  own : ∀ l e, s.pt l = some e → mayMap s l.t e.frame e.perms = true
  /-- Every TLB entry, on every core, is backed by the same page-table entry. -/
  coh : ∀ c l e, s.tlb c l = some e → s.pt l = some e
  /-- The reverse map lists every mapping of a frame. -/
  rmap : ∀ l e, s.pt l = some e → l ∈ s.rmap e.frame
  /-- Frames are only asked back from above the floor. -/
  debt : ∀ t, 0 < s.debt t → s.floor t + s.debt t ≤ s.used t

/-! ## Memory calls (made by tenant `t`) -/

/-- `alloc`: the nucleus gives tenant `t` the free frame `f`, zeroed. Which
frame, and whether one is available at all, is not up to the tenant. -/
def alloc (s : State) (t : TenantId) (f : Frame) : State :=
  if s.owner f = .free ∧ s.used t < s.limit t ∧ s.stopped t = false then
    { s with owner := update s.owner f (.tenant t),
             mem := update s.mem f 0,
             rmap := update s.rmap f [],
             used := update s.used t (s.used t + 1) }
  else s

/-- `release`: return a frame the caller owns to the free pool. Fails if the
reverse map shows the frame is still mapped anywhere. -/
def release (s : State) (t : TenantId) (f : Frame) : State :=
  if s.owner f = .tenant t ∧ s.rmap f = [] then
    { s with owner := update s.owner f .free,
             used := update s.used t (s.used t - 1),
             debt := update s.debt t (s.debt t - 1) }
  else s

/-- `map`: install a mapping and record it in the reverse map. Fails, leaving
the state unchanged, if the caller may not map the frame that way or the page
is already mapped. -/
def map (s : State) (t : TenantId) (a : AsIdx) (v : VPage) (f : Frame) (p : Perms) : State :=
  if mayMap s t f p = true ∧ s.pt ⟨t, a, v⟩ = none then
    { s with pt := update s.pt ⟨t, a, v⟩ (some ⟨f, p⟩),
             rmap := update s.rmap f (⟨t, a, v⟩ :: s.rmap f) }
  else s

/-- `unmap`: remove a mapping from one of the caller's address spaces,
invalidate its TLB entry on every core, and drop it from the reverse map. -/
def unmap (s : State) (t : TenantId) (a : AsIdx) (v : VPage) : State :=
  match s.pt ⟨t, a, v⟩ with
  | none => s
  | some e =>
    { s with pt := update s.pt ⟨t, a, v⟩ none,
             tlb := fun c l => if l = ⟨t, a, v⟩ then none else s.tlb c l,
             rmap := update s.rmap e.frame
               ((s.rmap e.frame).filter (fun x => decide (x ≠ ⟨t, a, v⟩))) }

/-! ## Tenant code and the hardware

Loads and stores are more permissive than real hardware: tenant `t` may use
any core's TLB and any of its address spaces, whether or not it is scheduled
there. Memory isolation does not depend on scheduling. -/

/-- Translation on core `c`: a cached TLB entry if there is one, else a
page-table walk. -/
def translate (s : State) (c : Core) (l : Loc) : Option Pte :=
  match s.tlb c l with
  | some e => some e
  | none => s.pt l

/-- A store by tenant code. Without a writable translation it faults, which
leaves the state unchanged. -/
def tenantWrite (s : State) (t : TenantId) (c : Core) (a : AsIdx) (v : VPage) (d : Data) :
    State :=
  match translate s c ⟨t, a, v⟩ with
  | some e => if e.perms.w = true then { s with mem := update s.mem e.frame d } else s
  | none => s

/-- A load by tenant code; `none` is a fault. -/
def tenantRead (s : State) (t : TenantId) (c : Core) (a : AsIdx) (v : VPage) : Option Data :=
  match translate s c ⟨t, a, v⟩ with
  | some e => if e.perms.r = true then some (s.mem e.frame) else none
  | none => none

/-- The hardware caches the current translation of a page, at any time. -/
def tlbFill (s : State) (c : Core) (l : Loc) : State :=
  { s with tlb := fun c' l' => if c' = c ∧ l' = l then s.pt l else s.tlb c' l' }

/-- The hardware drops a cached translation, at any time. -/
def tlbEvict (s : State) (c : Core) (l : Loc) : State :=
  { s with tlb := fun c' l' => if c' = c ∧ l' = l then none else s.tlb c' l' }

/-- Tenant code changes its registers. It can only do so on a core that is
running one of its virtual CPUs. -/
def compute (s : State) (t : TenantId) (c : Core) (r : Regs) : State :=
  match s.cur c with
  | some (t', _) => if t' = t then { s with creg := update s.creg c r } else s
  | none => s

/-- What tenant code can read of core `c`'s registers. -/
def regRead (s : State) (t : TenantId) (c : Core) : Option Regs :=
  match s.cur c with
  | some (t', _) => if t' = t then some (s.creg c) else none
  | none => none

/-! ## Policy decisions, checked by the nucleus -/

/-- Take core `c` away from tenant `t`: save the registers of the virtual CPU
it was running. The register file keeps its contents. -/
def preempt (s : State) (t : TenantId) (c : Core) : State :=
  match s.cur c with
  | some (t', k) =>
    if t' = t then
      { s with cur := update s.cur c none,
               saved := fun t' k' => if t' = t ∧ k' = k then some (s.creg c) else s.saved t' k' }
    else s
  | none => s

/-- Run virtual CPU `k` of tenant `t` on the idle core `c`, loading every
register from the saved state. -/
def dispatch (s : State) (c : Core) (t : TenantId) (k : VcpuIdx) : State :=
  match s.saved t k with
  | some r =>
    if s.cur c = none ∧ s.stopped t = false then
      { s with cur := update s.cur c (some (t, k)),
               creg := update s.creg c r,
               saved := fun t' k' => if t' = t ∧ k' = k then none else s.saved t' k' }
    else s
  | none => s

/-- Ask tenant `t` to return `n` more frames. Refused if that would take it
below its floor. -/
def reclaimReq (s : State) (t : TenantId) (n : Nat) : State :=
  if s.floor t + s.debt t + n ≤ s.used t then
    { s with debt := update s.debt t (s.debt t + n) }
  else s

/-- Stop a tenant that still owes frames. When the deadline has passed is the
policy's decision; time is not modelled. -/
def stop (s : State) (t : TenantId) : State :=
  if 0 < s.debt t then { s with stopped := update s.stopped t true } else s

/-- Take frame `f` back from the stopped tenant `t`: remove every mapping of
it, invalidate them on every core, and return it to the free pool. -/
def reap (s : State) (t : TenantId) (f : Frame) : State :=
  if s.stopped t = true ∧ s.owner f = .tenant t then
    { s with pt := fun l => dropFrame f (s.pt l),
             tlb := fun c l => dropFrame f (s.tlb c l),
             rmap := update s.rmap f [],
             owner := update s.owner f .free,
             used := update s.used t (s.used t - 1),
             debt := update s.debt t (s.debt t - 1) }
  else s

/-! ## Control plane -/

/-- Fill the free frame `f` with data `d` of image `i`. -/
def imgLoad (s : State) (i : ImageId) (f : Frame) (d : Data) : State :=
  if s.owner f = .free then
    { s with owner := update s.owner f (.image i),
             mem := update s.mem f d,
             rmap := update s.rmap f [] }
  else s

/-! ## Invariant preservation -/

@[grind =] theorem dropFrame_eq_some (f : Frame) (o : Option Pte) (e : Pte) :
    dropFrame f o = some e ↔ o = some e ∧ e.frame ≠ f := by
  unfold dropFrame; grind

/-- A mapped frame is not free. -/
theorem mayMap_not_free {s : State} {t f p} (h : mayMap s t f p = true) : s.owner f ≠ .free := by
  unfold mayMap at h; grind

theorem mayMap_iff {s : State} {t f p} : mayMap s t f p = true ↔
    (s.owner f = .tenant t ∨
     ∃ i, s.owner f = .image i ∧ s.grant t i = true ∧ p.w = false) := by
  unfold mayMap; cases s.owner f <;> simp

theorem dropFrame_keep {f : Frame} {o : Option Pte} (h : ∀ e, o = some e → e.frame ≠ f) :
    dropFrame f o = o := by
  unfold dropFrame; grind

theorem alloc_inv {s : State} (h : Inv s) (t f) : Inv (alloc s t f) := by
  unfold alloc
  split
  · next hc =>
    have hne : ∀ l e, s.pt l = some e → e.frame ≠ f := fun l e he heq =>
      mayMap_not_free (h.own l e he) (heq ▸ hc.1)
    constructor
    · intro l e he; have := h.own l e he; have := hne l e he; grind [mayMap]
    · exact h.coh
    · intro l e he; have := h.rmap l e he; have := hne l e he; grind
    · intro t' ht; have := h.debt t'; grind
  · exact h

theorem release_inv {s : State} (h : Inv s) (t f) : Inv (release s t f) := by
  unfold release
  split
  · next hc =>
    have hne : ∀ l e, s.pt l = some e → e.frame ≠ f := by
      intro l e he heq; have := h.rmap l e he; grind
    constructor
    · intro l e he; have := h.own l e he; have := hne l e he; grind [mayMap]
    · exact h.coh
    · exact h.rmap
    · intro t' ht; have := h.debt t'; grind
  · exact h

theorem map_inv {s : State} (h : Inv s) (t a v f p) : Inv (map s t a v f p) := by
  unfold map
  split
  · next hc =>
    constructor
    · intro l e he; have := h.own l; grind [mayMap]
    · intro c l e he; have := h.coh c l e he; grind
    · intro l e he; have := h.rmap l; grind
    · exact h.debt
  · exact h

theorem unmap_inv {s : State} (h : Inv s) (t a v) : Inv (unmap s t a v) := by
  unfold unmap
  split
  · exact h
  · next e0 _ =>
    constructor
    · intro l e he; have := h.own l; grind [mayMap]
    · intro c l e he; have := h.coh c l; grind
    · intro l e he; have := h.rmap l; grind
    · exact h.debt

theorem tenantWrite_inv {s : State} (h : Inv s) (t c a v d) :
    Inv (tenantWrite s t c a v d) := by
  unfold tenantWrite
  split
  · split
    · exact ⟨h.own, h.coh, h.rmap, h.debt⟩
    · exact h
  · exact h

theorem tlbFill_inv {s : State} (h : Inv s) (c l) : Inv (tlbFill s c l) := by
  refine ⟨h.own, ?_, h.rmap, h.debt⟩
  intro c' l' e he; have := h.coh c' l' e; simp only [tlbFill] at he ⊢; grind

theorem tlbEvict_inv {s : State} (h : Inv s) (c l) : Inv (tlbEvict s c l) := by
  refine ⟨h.own, ?_, h.rmap, h.debt⟩
  intro c' l' e he; have := h.coh c' l' e; simp only [tlbEvict] at he ⊢; grind

theorem compute_inv {s : State} (h : Inv s) (t c r) : Inv (compute s t c r) := by
  unfold compute
  split
  · split
    · exact ⟨h.own, h.coh, h.rmap, h.debt⟩
    · exact h
  · exact h

theorem preempt_inv {s : State} (h : Inv s) (t c) : Inv (preempt s t c) := by
  unfold preempt
  split
  · split
    · exact ⟨h.own, h.coh, h.rmap, h.debt⟩
    · exact h
  · exact h

theorem dispatch_inv {s : State} (h : Inv s) (c t k) : Inv (dispatch s c t k) := by
  unfold dispatch
  split
  · split
    · exact ⟨h.own, h.coh, h.rmap, h.debt⟩
    · exact h
  · exact h

theorem reclaimReq_inv {s : State} (h : Inv s) (t n) : Inv (reclaimReq s t n) := by
  unfold reclaimReq
  split
  · refine ⟨h.own, h.coh, h.rmap, ?_⟩
    intro t' ht; have := h.debt t'; grind
  · exact h

theorem stop_inv {s : State} (h : Inv s) (t) : Inv (stop s t) := by
  unfold stop
  split
  · exact ⟨h.own, h.coh, h.rmap, h.debt⟩
  · exact h

theorem reap_inv {s : State} (h : Inv s) (t f) : Inv (reap s t f) := by
  unfold reap
  split
  · next hc =>
    constructor
    · intro l e he; have := h.own l e; grind [mayMap]
    · intro c l e he; have := h.coh c l e; grind
    · intro l e he; have := h.rmap l e; grind
    · intro t' ht; have := h.debt t'; grind
  · exact h

theorem imgLoad_inv {s : State} (h : Inv s) (i f d) : Inv (imgLoad s i f d) := by
  unfold imgLoad
  split
  · next hc =>
    have hne : ∀ l e, s.pt l = some e → e.frame ≠ f := fun l e he heq =>
      mayMap_not_free (h.own l e he) (heq ▸ hc)
    constructor
    · intro l e he; have := h.own l e he; have := hne l e he; grind [mayMap]
    · exact h.coh
    · intro l e he; have := h.rmap l e he; have := hne l e he; grind
    · exact h.debt
  · exact h

/-! ## What a translation can reach -/

/-- Under `Inv` the TLBs never disagree with the page tables, so translation
on any core is a page-table lookup. -/
theorem translate_eq_pt {s : State} (h : Inv s) (c : Core) (l : Loc) :
    translate s c l = s.pt l := by
  unfold translate
  split
  · next e he => exact (h.coh _ _ _ he).symm
  · rfl

/-- A translation, cached or not, reaches only a frame of the tenant it
belongs to, or read-only a frame of an image that tenant was granted. -/
theorem reach_owned {s : State} (h : Inv s) {c l e} (he : translate s c l = some e) :
    s.owner e.frame = .tenant l.t ∨
    ∃ i, s.owner e.frame = .image i ∧ s.grant l.t i = true ∧ e.perms.w = false := by
  rw [translate_eq_pt h] at he
  have := h.own l e he
  unfold mayMap at this
  grind

/-- No translation reaches a free frame: no use after `release` or `reap`. -/
theorem free_unreachable {s : State} (h : Inv s) {f} (hf : s.owner f = .free) {c l e}
    (he : translate s c l = some e) : e.frame ≠ f := by
  have := reach_owned h he
  grind

/-- No writable translation reaches an image frame. -/
theorem image_readonly {s : State} (h : Inv s) {c l e i} (he : translate s c l = some e)
    (hi : s.owner e.frame = .image i) : e.perms.w = false := by
  have := reach_owned h he
  grind

/-- Only a tenant above its floor can be stopped. -/
theorem stop_above_floor {s : State} (h : Inv s) {t} (hn : s.stopped t = false)
    (hs : (stop s t).stopped t = true) : s.floor t < s.used t := by
  have := h.debt t
  unfold stop at hs
  grind

/-! ## What a tenant can observe -/

/-- What tenant `u` can observe of a frame. Image data is treated as public
here; `reach_owned` is what restricts mapping it to tenants with a grant. -/
inductive FObs where
  | mine (d : Data) (r : List Loc)
  | img (i : ImageId) (d : Data)
  | hidden

def fobs (s : State) (u : TenantId) (f : Frame) : FObs :=
  match s.owner f with
  | .tenant t => if t = u then .mine (s.mem f) (s.rmap f) else .hidden
  | .image i => .img i (s.mem f)
  | .free => .hidden

/-- What tenant `u` can observe of a core: nothing, unless the core is
running one of its virtual CPUs. -/
def cobs (s : State) (u : TenantId) (c : Core) : Option (VcpuIdx × Regs) :=
  match s.cur c with
  | some (t, k) => if t = u then some (k, s.creg c) else none
  | none => none

/-- `Eqv u s s'`: tenant `u` cannot tell `s` and `s'` apart. -/
structure Eqv (u : TenantId) (s s' : State) : Prop where
  limit : s.limit u = s'.limit u
  floor : s.floor u = s'.floor u
  grant : s.grant u = s'.grant u
  used : s.used u = s'.used u
  debt : s.debt u = s'.debt u
  stopped : s.stopped u = s'.stopped u
  pt : ∀ l : Loc, l.t = u → s.pt l = s'.pt l
  tlb : ∀ (c : Core) (l : Loc), l.t = u → s.tlb c l = s'.tlb c l
  frames : ∀ f, fobs s u f = fobs s' u f
  cores : ∀ c, cobs s u c = cobs s' u c
  saved : ∀ k, s.saved u k = s'.saved u k

/-- Two states show tenant `u` the same of frame `f` exactly when they agree
on whether `u` owns it and which image it belongs to, and on its contents (and
reverse map, for a frame `u` owns) in those cases. -/
theorem fobs_eq_iff {s s' : State} {u : TenantId} {f : Frame} :
    fobs s u f = fobs s' u f ↔
    ((s.owner f = .tenant u ↔ s'.owner f = .tenant u) ∧
     (s.owner f = .tenant u → s.mem f = s'.mem f ∧ s.rmap f = s'.rmap f) ∧
     (∀ i, s.owner f = .image i ↔ s'.owner f = .image i) ∧
     (∀ i, s.owner f = .image i → s.mem f = s'.mem f)) := by
  unfold fobs
  cases h : s.owner f <;> cases h' : s'.owner f <;> simp
  case image.image i j =>
    intro _
    exact ⟨fun hij k => by rw [hij], fun hk => ((hk i).mp rfl).symm⟩
  all_goals grind

theorem Eqv.fr {u : TenantId} {s s' : State} (h : Eqv u s s') (f : Frame) :
    (s.owner f = .tenant u ↔ s'.owner f = .tenant u) ∧
    (s.owner f = .tenant u → s.mem f = s'.mem f ∧ s.rmap f = s'.rmap f) ∧
    (∀ i, s.owner f = .image i ↔ s'.owner f = .image i) ∧
    (∀ i, s.owner f = .image i → s.mem f = s'.mem f) :=
  fobs_eq_iff.mp (h.frames f)

theorem Eqv.refl (u : TenantId) (s : State) : Eqv u s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl,
   fun _ => rfl⟩

theorem Eqv.symm {u : TenantId} {s s' : State} (h : Eqv u s s') : Eqv u s' s :=
  ⟨h.limit.symm, h.floor.symm, h.grant.symm, h.used.symm, h.debt.symm, h.stopped.symm,
   fun l hl => (h.pt l hl).symm, fun c l hl => (h.tlb c l hl).symm, fun f => (h.frames f).symm,
   fun c => (h.cores c).symm, fun k => (h.saved k).symm⟩

theorem Eqv.trans {u : TenantId} {s₁ s₂ s₃ : State} (h : Eqv u s₁ s₂) (g : Eqv u s₂ s₃) :
    Eqv u s₁ s₃ :=
  ⟨h.limit.trans g.limit, h.floor.trans g.floor, h.grant.trans g.grant, h.used.trans g.used,
   h.debt.trans g.debt, h.stopped.trans g.stopped,
   fun l hl => (h.pt l hl).trans (g.pt l hl), fun c l hl => (h.tlb c l hl).trans (g.tlb c l hl),
   fun f => (h.frames f).trans (g.frames f), fun c => (h.cores c).trans (g.cores c),
   fun k => (h.saved k).trans (g.saved k)⟩

/-- Prove `Eqv u (op s ..) s` field by field, after `op` is unfolded. -/
macro "eqv_hidden" : tactic => `(tactic|
  (repeat' split
   all_goals constructor
   all_goals first
   | (intro c l hl; grind)
   | (intro l hl; grind)
   | (intro x; try rw [fobs_eq_iff]
      grind [cobs, mayMap_iff])
   | grind))

/-- Prove `Eqv u (op s ..) (op s' ..)` from `he : Eqv u s s'`, field by field,
after `op` is unfolded. Branches where the two sides took different paths are
closed by contradiction from the hypotheses in scope. -/
macro "eqv_cong" he:ident : tactic => `(tactic|
  (have := ($he).limit; have := ($he).floor; have := ($he).grant; have := ($he).used
   have := ($he).debt; have := ($he).stopped
   repeat' split
   all_goals constructor
   all_goals first
   | (intro c l hl; have := ($he).tlb c l hl; have := ($he).pt l hl
      grind [mayMap_iff, dropFrame])
   | (intro l hl; have := ($he).pt l hl; grind [mayMap_iff, dropFrame])
   | (intro x; have := ($he).fr x; have := ($he).cores x; have := ($he).saved x
      try rw [fobs_eq_iff]
      grind [cobs, mayMap_iff])
   | grind [mayMap_iff]))

/-! ## Operations of other tenants are invisible -/

section Hidden
variable {s : State} {t u : TenantId}

theorem alloc_hidden (hu : u ≠ t) (f) : Eqv u (alloc s t f) s := by
  unfold alloc; eqv_hidden

theorem release_hidden (hu : u ≠ t) (f) : Eqv u (release s t f) s := by
  unfold release; eqv_hidden

theorem map_hidden (hu : u ≠ t) (a v f p) : Eqv u (map s t a v f p) s := by
  unfold map; eqv_hidden

theorem unmap_hidden (h : Inv s) (hu : u ≠ t) (a v) : Eqv u (unmap s t a v) s := by
  have := h.own ⟨t, a, v⟩
  unfold unmap; eqv_hidden

theorem tenantWrite_hidden (h : Inv s) (hu : u ≠ t) (c a v d) :
    Eqv u (tenantWrite s t c a v d) s := by
  have := h.own ⟨t, a, v⟩
  unfold tenantWrite; rw [translate_eq_pt h]; eqv_hidden

theorem tlbFill_hidden {l : Loc} (hu : u ≠ l.t) (c) : Eqv u (tlbFill s c l) s := by
  unfold tlbFill; eqv_hidden

theorem tlbEvict_hidden {l : Loc} (hu : u ≠ l.t) (c) : Eqv u (tlbEvict s c l) s := by
  unfold tlbEvict; eqv_hidden

theorem compute_hidden (hu : u ≠ t) (c r) : Eqv u (compute s t c r) s := by
  unfold compute; eqv_hidden

theorem preempt_hidden (hu : u ≠ t) (c) : Eqv u (preempt s t c) s := by
  unfold preempt; eqv_hidden

theorem dispatch_hidden (hu : u ≠ t) (c k) : Eqv u (dispatch s c t k) s := by
  unfold dispatch; eqv_hidden

theorem reclaimReq_hidden (hu : u ≠ t) (n) : Eqv u (reclaimReq s t n) s := by
  unfold reclaimReq; eqv_hidden

theorem stop_hidden (hu : u ≠ t) : Eqv u (stop s t) s := by
  unfold stop; eqv_hidden

theorem reap_hidden (h : Inv s) (hu : u ≠ t) (f) : Eqv u (reap s t f) s := by
  unfold reap
  split
  · constructor
    case pt =>
      intro l hl; apply dropFrame_keep
      intro e he; have := h.own l e he; grind [mayMap_iff]
    case tlb =>
      intro c l hl; apply dropFrame_keep
      intro e he; have := h.own l e (h.coh c l e he); grind [mayMap_iff]
    all_goals first | (intro x; try rw [fobs_eq_iff]
                       grind [cobs]) | grind
  · exact Eqv.refl u s

end Hidden

/-! ## A tenant's own operations depend only on what it can observe -/

section Cong
variable {s s' : State} {u : TenantId}

theorem alloc_cong (he : Eqv u s s') (f) (en : s.owner f = .free) (en' : s'.owner f = .free) :
    Eqv u (alloc s u f) (alloc s' u f) := by
  unfold alloc; eqv_cong he

theorem release_cong (he : Eqv u s s') (f) : Eqv u (release s u f) (release s' u f) := by
  have := he.fr f
  unfold release; eqv_cong he

theorem map_cong (he : Eqv u s s') (a v f p) : Eqv u (map s u a v f p) (map s' u a v f p) := by
  have := he.fr f
  have := he.pt ⟨u, a, v⟩ rfl
  unfold map; eqv_cong he

theorem unmap_cong (he : Eqv u s s') (a v) : Eqv u (unmap s u a v) (unmap s' u a v) := by
  have := he.pt ⟨u, a, v⟩ rfl
  unfold unmap; eqv_cong he

theorem tenantWrite_cong (he : Eqv u s s') (c a v d) :
    Eqv u (tenantWrite s u c a v d) (tenantWrite s' u c a v d) := by
  have ht : translate s c ⟨u, a, v⟩ = translate s' c ⟨u, a, v⟩ := by
    unfold translate; rw [he.pt ⟨u, a, v⟩ rfl, he.tlb c ⟨u, a, v⟩ rfl]
  unfold tenantWrite; rw [ht]; eqv_cong he

theorem tlbFill_cong (he : Eqv u s s') (c) {l : Loc} (hl : l.t = u) :
    Eqv u (tlbFill s c l) (tlbFill s' c l) := by
  have := he.pt l hl
  unfold tlbFill; eqv_cong he

theorem tlbEvict_cong (he : Eqv u s s') (c) (l : Loc) :
    Eqv u (tlbEvict s c l) (tlbEvict s' c l) := by
  unfold tlbEvict; eqv_cong he

theorem compute_cong (he : Eqv u s s') (c r) : Eqv u (compute s u c r) (compute s' u c r) := by
  have := he.cores c
  unfold compute; eqv_cong he

theorem preempt_cong (he : Eqv u s s') (c) : Eqv u (preempt s u c) (preempt s' u c) := by
  have := he.cores c
  unfold preempt; eqv_cong he

theorem dispatch_cong (he : Eqv u s s') (c k) (en : s.cur c = none) (en' : s'.cur c = none) :
    Eqv u (dispatch s c u k) (dispatch s' c u k) := by
  have := he.saved k
  unfold dispatch; eqv_cong he

theorem reclaimReq_cong (he : Eqv u s s') (n) :
    Eqv u (reclaimReq s u n) (reclaimReq s' u n) := by
  unfold reclaimReq; eqv_cong he

theorem stop_cong (he : Eqv u s s') : Eqv u (stop s u) (stop s' u) := by
  unfold stop; eqv_cong he

theorem reap_cong (he : Eqv u s s') (f) : Eqv u (reap s u f) (reap s' u f) := by
  have := he.fr f
  unfold reap; eqv_cong he

/-- Image loads are visible to every tenant. -/
theorem imgLoad_cong (he : Eqv u s s') (i f d) (en : s.owner f = .free)
    (en' : s'.owner f = .free) : Eqv u (imgLoad s i f d) (imgLoad s' i f d) := by
  unfold imgLoad; eqv_cong he

end Cong

/-! ## Arbitrary interleavings -/

inductive Op where
  | alloc (t : TenantId) (f : Frame)
  /-- The nucleus refused an allocation. The state does not change; the
  refusal is all tenant `t` learns about the free pool. -/
  | allocFail (t : TenantId)
  | release (t : TenantId) (f : Frame)
  | map (t : TenantId) (a : AsIdx) (v : VPage) (f : Frame) (p : Perms)
  | unmap (t : TenantId) (a : AsIdx) (v : VPage)
  | write (t : TenantId) (c : Core) (a : AsIdx) (v : VPage) (d : Data)
  | compute (t : TenantId) (c : Core) (r : Regs)
  /-- The hardware, on behalf of tenant `l.t`. -/
  | tlbFill (c : Core) (l : Loc)
  | tlbEvict (c : Core) (l : Loc)
  | preempt (t : TenantId) (c : Core)
  | dispatch (c : Core) (t : TenantId) (k : VcpuIdx)
  | reclaimReq (t : TenantId) (n : Nat)
  | stop (t : TenantId)
  | reap (t : TenantId) (f : Frame)
  | imgLoad (i : ImageId) (f : Frame) (d : Data)

/-- The tenant an operation is done by or to; `none` for image loads, which
every tenant may see. -/
def Op.subject : Op → Option TenantId
  | .alloc t _ | .allocFail t | .release t _ | .map t .. | .unmap t .. | .write t ..
  | .compute t .. | .preempt t _ | .dispatch _ t _ | .reclaimReq t _ | .stop t | .reap t _ =>
    some t
  | .tlbFill _ l | .tlbEvict _ l => some l.t
  | .imgLoad .. => none

/-- Whether tenant `u` sees an operation: its own calls and code, the
hardware acting for it, the policy's decisions about it, and image loads. -/
def vis (u : TenantId) (op : Op) : Bool :=
  match op.subject with
  | some t => decide (t = u)
  | none => true

def step (s : State) : Op → State
  | .alloc t f => alloc s t f
  | .allocFail _ => s
  | .release t f => release s t f
  | .map t a v f p => map s t a v f p
  | .unmap t a v => unmap s t a v
  | .write t c a v d => tenantWrite s t c a v d
  | .compute t c r => compute s t c r
  | .tlbFill c l => tlbFill s c l
  | .tlbEvict c l => tlbEvict s c l
  | .preempt t c => preempt s t c
  | .dispatch c t k => dispatch s c t k
  | .reclaimReq t n => reclaimReq s t n
  | .stop t => stop s t
  | .reap t f => reap s t f
  | .imgLoad i f d => imgLoad s i f d

def run (s : State) (ops : List Op) : State := ops.foldl step s

/-- The decisions that depend on state no single tenant observes: a frame
handed out is free, and a core given to a virtual CPU is idle. The nucleus
only ever takes such a decision when this holds. -/
def enabled (s : State) : Op → Prop
  | .alloc _ f => s.owner f = .free
  | .dispatch c _ _ => s.cur c = none
  | .imgLoad _ f _ => s.owner f = .free
  | _ => True

/-- A run in which every such decision was taken when it was enabled. -/
def Valid : State → List Op → Prop
  | _, [] => True
  | s, op :: ops => enabled s op ∧ Valid (step s op) ops

theorem step_inv {s : State} (h : Inv s) (op : Op) : Inv (step s op) := by
  cases op with
  | alloc t f => exact alloc_inv h t f
  | allocFail t => exact h
  | release t f => exact release_inv h t f
  | map t a v f p => exact map_inv h t a v f p
  | unmap t a v => exact unmap_inv h t a v
  | write t c a v d => exact tenantWrite_inv h t c a v d
  | compute t c r => exact compute_inv h t c r
  | tlbFill c l => exact tlbFill_inv h c l
  | tlbEvict c l => exact tlbEvict_inv h c l
  | preempt t c => exact preempt_inv h t c
  | dispatch c t k => exact dispatch_inv h c t k
  | reclaimReq t n => exact reclaimReq_inv h t n
  | stop t => exact stop_inv h t
  | reap t f => exact reap_inv h t f
  | imgLoad i f d => exact imgLoad_inv h i f d

theorem run_inv {s : State} (h : Inv s) (ops : List Op) : Inv (run s ops) := by
  induction ops generalizing s with
  | nil => exact h
  | cons op ops ih => exact ih (step_inv h op)

/-- A tenant loses a frame only by releasing it itself, or by `reap` after it
was stopped. With `stop_above_floor`: no frame is taken from a tenant that
stays at or below its floor. -/
theorem keeps_frames {s : State} {t : TenantId} {f : Frame} (op : Op)
    (ho : s.owner f = .tenant t) (hn : (step s op).owner f ≠ .tenant t) :
    op = .release t f ∨ (op = .reap t f ∧ s.stopped t = true) := by
  cases op <;>
    simp only [step, alloc, release, map, unmap, tenantWrite, compute, tlbFill, tlbEvict,
      preempt, dispatch, reclaimReq, stop, reap, imgLoad] at hn <;>
    (repeat' split at hn) <;>
    grind

/-- An operation tenant `u` does not see changes nothing `u` can observe. -/
theorem step_hidden {s : State} (h : Inv s) {u} (op : Op) (hv : vis u op = false) :
    Eqv u (step s op) s := by
  have hu : ∀ t, op.subject = some t → u ≠ t := by
    intro t ht heq; subst heq; simp [vis, ht] at hv
  cases op with
  | alloc t f => exact alloc_hidden (hu t rfl) f
  | allocFail t => exact Eqv.refl u s
  | release t f => exact release_hidden (hu t rfl) f
  | map t a v f p => exact map_hidden (hu t rfl) a v f p
  | unmap t a v => exact unmap_hidden h (hu t rfl) a v
  | write t c a v d => exact tenantWrite_hidden h (hu t rfl) c a v d
  | compute t c r => exact compute_hidden (hu t rfl) c r
  | tlbFill c l => exact tlbFill_hidden (hu l.t rfl) c
  | tlbEvict c l => exact tlbEvict_hidden (hu l.t rfl) c
  | preempt t c => exact preempt_hidden (hu t rfl) c
  | dispatch c t k => exact dispatch_hidden (hu t rfl) c k
  | reclaimReq t n => exact reclaimReq_hidden (hu t rfl) n
  | stop t => exact stop_hidden (hu t rfl)
  | reap t f => exact reap_hidden h (hu t rfl) f
  | imgLoad i f d => simp [vis, Op.subject] at hv

/-- An operation tenant `u` sees has an effect on `u` that depends only on
what `u` could observe before. -/
theorem step_cong {s s' : State} {u} (he : Eqv u s s') (op : Op) (hv : vis u op = true)
    (en : enabled s op) (en' : enabled s' op) : Eqv u (step s op) (step s' op) := by
  have hu : ∀ t, op.subject = some t → t = u := by
    intro t ht; simpa [vis, ht] using hv
  cases op with
  | alloc t f => cases hu t rfl; exact alloc_cong he f en en'
  | allocFail t => exact he
  | release t f => cases hu t rfl; exact release_cong he f
  | map t a v f p => cases hu t rfl; exact map_cong he a v f p
  | unmap t a v => cases hu t rfl; exact unmap_cong he a v
  | write t c a v d => cases hu t rfl; exact tenantWrite_cong he c a v d
  | compute t c r => cases hu t rfl; exact compute_cong he c r
  | tlbFill c l => exact tlbFill_cong he c (hu l.t rfl)
  | tlbEvict c l => exact tlbEvict_cong he c l
  | preempt t c => cases hu t rfl; exact preempt_cong he c
  | dispatch c t k => cases hu t rfl; exact dispatch_cong he c k en en'
  | reclaimReq t n => cases hu t rfl; exact reclaimReq_cong he n
  | stop t => cases hu t rfl; exact stop_cong he
  | reap t f => cases hu t rfl; exact reap_cong he f
  | imgLoad i f d => exact imgLoad_cong he i f d en en'

/-- Integrity: operations tenant `u` does not see change nothing `u` can
observe. -/
theorem unaffected {s : State} (h : Inv s) {u} (ops : List Op)
    (hv : ∀ op ∈ ops, vis u op = false) : Eqv u (run s ops) s := by
  induction ops generalizing s with
  | nil => exact Eqv.refl u s
  | cons op ops ih =>
    have h1 := step_hidden h op (hv op (List.mem_cons_self ..))
    have h2 := ih (step_inv h op) (fun o ho => hv o (List.mem_cons_of_mem _ ho))
    exact h2.trans h1

/-- Noninterference. Take two runs that start in states tenant `u` cannot
tell apart and contain the same operations visible to `u`, in the same order.
Whatever else happens in them, `u` cannot tell the final states apart.

So `u` learns nothing about other tenants beyond the policy's decisions about
`u` itself: when its virtual CPUs run, whether an allocation succeeds, how
many frames it is asked to return, and whether it is stopped. -/
theorem noninterference {u} (ops ops' : List Op) {s s' : State} (h : Inv s) (h' : Inv s')
    (he : Eqv u s s') (hv : Valid s ops) (hv' : Valid s' ops')
    (hp : ops.filter (vis u) = ops'.filter (vis u)) :
    Eqv u (run s ops) (run s' ops') := by
  induction ops generalizing s s' ops' with
  | nil =>
    have hall : ∀ op ∈ ops', vis u op = false := by
      intro op hop
      cases hvis : vis u op with
      | false => rfl
      | true =>
        have : op ∈ ops'.filter (vis u) := List.mem_filter.mpr ⟨hop, hvis⟩
        rw [← hp] at this; cases this
    exact he.trans (unaffected h' ops' hall).symm
  | cons op rest ih =>
    cases hvis : vis u op with
    | false =>
      have hp1 : rest.filter (vis u) = ops'.filter (vis u) := by
        simpa [List.filter_cons, hvis] using hp
      exact ih ops' (step_inv h op) h' ((step_hidden h op hvis).trans he) hv.2 hv' hp1
    | true =>
      induction ops' generalizing s' with
      | nil => simp [hvis] at hp
      | cons op' rest' ih' =>
        cases hvis' : vis u op' with
        | false =>
          have hp1 : (op :: rest).filter (vis u) = rest'.filter (vis u) := by
            simpa [List.filter_cons, hvis'] using hp
          exact ih' (step_inv h' op') (he.trans (step_hidden h' op' hvis').symm) hv'.2 hp1
        | true =>
          have hp1 : op = op' ∧ rest.filter (vis u) = rest'.filter (vis u) := by
            simpa [List.filter_cons, hvis, hvis'] using hp
          obtain ⟨rfl, hp2⟩ := hp1
          exact ih rest' (step_inv h op) (step_inv h' op)
            (step_cong he op hvis hv.1 hv'.1) hv.2 hv'.2 hp2

/-! ## Observations are determined by what a tenant can observe -/

theorem tenantRead_eqv {s s' : State} (h : Inv s) {u} (he : Eqv u s s') (c a v) :
    tenantRead s u c a v = tenantRead s' u c a v := by
  have ht : translate s c ⟨u, a, v⟩ = translate s' c ⟨u, a, v⟩ := by
    unfold translate; rw [he.pt ⟨u, a, v⟩ rfl, he.tlb c ⟨u, a, v⟩ rfl]
  unfold tenantRead
  rw [← ht]
  split
  · next e hte =>
    have := reach_owned h hte
    have := he.fr e.frame
    grind
  · rfl

theorem regRead_eqv {s s' : State} {u} (he : Eqv u s s') (c) :
    regRead s u c = regRead s' u c := by
  have := he.cores c
  unfold regRead; unfold cobs at this
  grind

/-- Confidentiality and integrity of loads: what `u` reads after a run is
the same in any other run that looks the same to `u`. -/
theorem reads_determined {u} (ops ops' : List Op) {s s' : State} (h : Inv s) (h' : Inv s')
    (he : Eqv u s s') (hv : Valid s ops) (hv' : Valid s' ops')
    (hp : ops.filter (vis u) = ops'.filter (vis u)) (c a v) :
    tenantRead (run s ops) u c a v = tenantRead (run s' ops') u c a v :=
  tenantRead_eqv (run_inv h ops) (noninterference ops ops' h h' he hv hv' hp) c a v

/-- The same for registers. -/
theorem regs_determined {u} (ops ops' : List Op) {s s' : State} (h : Inv s) (h' : Inv s')
    (he : Eqv u s s') (hv : Valid s ops) (hv' : Valid s' ops')
    (hp : ops.filter (vis u) = ops'.filter (vis u)) (c) :
    regRead (run s ops) u c = regRead (run s' ops') u c :=
  regRead_eqv (noninterference ops ops' h h' he hv hv' hp) c

/-- Integrity of loads: operations `u` does not see change nothing `u` reads. -/
theorem reads_unaffected {s : State} (h : Inv s) {u} (ops : List Op)
    (hv : ∀ op ∈ ops, vis u op = false) (c a v) :
    tenantRead (run s ops) u c a v = tenantRead s u c a v :=
  tenantRead_eqv (run_inv h ops) (unaffected h ops hv) c a v

end HostAbi
