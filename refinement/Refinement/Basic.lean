/-
  The Rust core against the Lean model: definitions.

  `Nucleus` is the Rust core as translated by Aeneas. `HostAbi` is the model.
  `Sim n m s` says that the core's state `n`, together with the hardware state
  `m`, describes the same system as the model's state `s`.

  The goal is one theorem per operation: from related states, the core's
  function does not panic and ends in a state related to the model's. The
  model's theorems then hold for the core.

  The hardware is the assumption here: `hwModel` says what the five hardware
  operations the core calls do. The shell has to implement them that way.
-/
import Aeneas
import Nucleus
import HostAbi

open Aeneas Aeneas.Std Result

namespace Refinement
open nucleus

/-! ## The hardware -/

/-- Hardware state: what the model keeps in `mem`, `tlb` and `creg`. -/
structure Machine where
  mem : Nat → Nat
  tlb : Nat → HostAbi.Loc → Option HostAbi.Pte
  creg : Nat → U64

def absLoc (l : Loc) : HostAbi.Loc := ⟨l.t.val, l.a.val, l.v.val⟩

/-- What the hardware operations do. -/
def hwModel : Hw Machine where
  zero_frame m f := ok { m with mem := HostAbi.update m.mem f.val 0 }
  write_frame m f d := ok { m with mem := HostAbi.update m.mem f.val d.val }
  tlb_invalidate m l :=
    ok { m with tlb := fun c l' => if l' = absLoc l then none else m.tlb c l' }
  read_regs m c := ok (m.creg c.val)
  load_regs m c r := ok { m with creg := HostAbi.update m.creg c.val r }

/-! ## Reading the core's state

`readD a i d f` reads index `i` of an array and applies `f`, or gives the
default `d` outside the array. The functions after it read one field each and
give the model's default outside the core's sizes. -/

def readD {α β : Type} {k : Usize} (a : Array α k) (i : Nat) (d : β) (f : α → β) : β :=
  match a.val[i]? with
  | some x => f x
  | none => d

theorem readD_getElem {α β : Type} {k : Usize} (a : Array α k) (i : Nat) (d : β) (f : α → β)
    (h : i < a.val.length) : readD a i d f = f a.val[i] := by
  unfold readD; rw [List.getElem?_eq_getElem h]

/-- For the facts Aeneas's `step` leaves behind: `x = a[i]`. -/
theorem readD_eq {α β : Type} {k : Usize} {a : Array α k} {i : Nat} {d : β} {f : α → β} {x : α}
    {hb : i < a.val.length} (hx : x = a.val[i]'hb) : readD a i d f = f x := by
  rw [readD_getElem a i d f hb, hx]

theorem readD_set {α β : Type} {k : Usize} (a : Array α k) (i : Usize) (x : α) (j : Nat) (d : β)
    (f : α → β) (h : i.val < k.val) :
    readD (a.set i x) j d f = if j = i.val then f x else readD a j d f := by
  unfold readD
  rw [Array.set_val_eq, List.getElem?_set]
  by_cases hj : j = i.val
  · subst hj; simp [h]
  · simp [hj, Ne.symm hj]

theorem readD_outside {α β : Type} {k : Usize} (a : Array α k) (i : Nat) (d : β) (f : α → β)
    (h : k.val ≤ i) : readD a i d f = d := by
  unfold readD
  rw [List.getElem?_eq_none (by simpa using h)]

def absPerms (p : Perms) : HostAbi.Perms := ⟨p.r, p.w, p.x⟩

def absPte (e : Pte) : HostAbi.Pte := ⟨e.frame.val, absPerms e.perms⟩

def absOwner : Owner → HostAbi.Owner
  | .Free => .free
  | .Tenant t => .tenant t.val
  | .Image i => .image i.val

def absCur : Option (Usize × Usize) → Option (Nat × Nat)
  | some (t, k) => some (t.val, k.val)
  | none => none

abbrev ownerAt {k : Usize} (a : Array Owner k) (f : Nat) : HostAbi.Owner :=
  readD a f .free absOwner

abbrev u32At {k : Usize} (a : Array U32 k) (i : Nat) : Nat := readD a i 0 (·.val)

abbrev boolAt {k : Usize} (a : Array Bool k) (i : Nat) : Bool := readD a i false id

abbrev grantAt {k j : Usize} (a : Array (Array Bool j) k) (t i : Nat) : Bool :=
  readD a t false (boolAt · i)

abbrev ptAt {k j i : Usize} (a : Array (Array (Array (Option Pte) i) j) k) (l : HostAbi.Loc) :
    Option HostAbi.Pte :=
  readD a l.t none (readD · l.a none (readD · l.v none (Option.map absPte)))

abbrev curAt {k : Usize} (a : Array (Option (Usize × Usize)) k) (c : Nat) : Option (Nat × Nat) :=
  readD a c none absCur

abbrev savedAt {k j : Usize} (a : Array (Array (Option U64) j) k) (t v : Nat) : Option Nat :=
  readD a t none (readD · v none (Option.map (·.val)))

/-! ## The relation between core and model -/

/-- The core's state `n` and the hardware `m` describe the same system as the
model's state `s`. Fields indexed by a tenant, core or virtual CPU are only
compared inside the core's sizes. -/
structure Sim (n : Nucleus) (m : Machine) (s : HostAbi.State) : Prop where
  limit : ∀ t, t < 3 → s.limit t = u32At n.limit t
  floor : ∀ t, t < 3 → s.floor t = u32At n.floor t
  grant : ∀ t i, t < 3 → i < 2 → s.grant t i = grantAt n.grant t i
  /-- Frames outside the core's sizes are free in the model. -/
  owner : ∀ f, s.owner f = ownerAt n.owner f
  /-- Images named by the core exist. -/
  image : ∀ (f : Nat) (i : Usize), n.owner.val[f]? = some (Owner.Image i) → i.val < 2
  used : ∀ t, t < 3 → s.used t = u32At n.used t
  debt : ∀ t, t < 3 → s.debt t = u32At n.debt t
  stopped : ∀ t, t < 3 → s.stopped t = boolAt n.stopped t
  /-- Pages outside the core's sizes are unmapped in the model. -/
  pt : ∀ l, s.pt l = ptAt n.pt l
  /-- The core counts what the model lists. -/
  nmap : ∀ f, f < 8 → (s.rmap f).length = u32At n.nmap f
  /-- The model's list holds each mapping of a frame once, and nothing else.
  This bounds the core's count. -/
  rnodup : ∀ f, (s.rmap f).Nodup
  rexact : ∀ f l, l ∈ s.rmap f → ∃ e, s.pt l = some e ∧ e.frame = f
  cur : ∀ c, c < 2 → s.cur c = curAt n.cur c
  /-- A running virtual CPU has an index inside the core's sizes. -/
  curOk : ∀ (c : Nat) (t k : Usize), n.cur.val[c]? = some (some (t, k)) → k.val < 2
  saved : ∀ t k, t < 3 → k < 2 → s.saved t k = savedAt n.saved t k
  mem : s.mem = m.mem
  tlb : s.tlb = m.tlb
  creg : ∀ c, s.creg c = (m.creg c).val

end Refinement
