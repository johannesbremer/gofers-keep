/-
  The Rust core against the Lean model: first step.

  `Nucleus` is the Rust core as translated by Aeneas. `HostAbi` is the model.
  `Sim n s` relates a state of the core to a state of the model. The goal is
  one theorem per operation: from related states, the core's `step` does not
  panic and ends in a state related to the model's `step`. The model's
  theorems then hold for the core.

  So far `Sim` covers ownership and grants only, and the one function proven
  is `may_map`, the check the isolation proof rests on.
-/
import Aeneas
import Nucleus
import HostAbi

open Aeneas Aeneas.Std Result

namespace Refinement
open nucleus

def absPerms (p : Perms) : HostAbi.Perms := ⟨p.r, p.w, p.x⟩

def absOwner : Owner → HostAbi.Owner
  | .Free => .free
  | .Tenant t => .tenant t.val
  | .Image i => .image i.val

/-- The core's state `n` and the model's state `s` describe the same system.
To be extended field by field. -/
structure Sim (n : Nucleus) (s : HostAbi.State) : Prop where
  /-- Inside the core's sizes, frames have the same owner. -/
  owner : ∀ f (h : f < n.owner.val.length), s.owner f = absOwner n.owner.val[f]
  /-- Images named by the core exist. -/
  image : ∀ f (h : f < n.owner.val.length) i,
    n.owner.val[f] = .Image i → i.val < NIMAGES.val
  /-- Inside the core's sizes, tenants hold the same grants. -/
  grant : ∀ t i (ht : t < n.grant.val.length) (hi : i < n.grant.val[t].val.length),
    s.grant t i = n.grant.val[t].val[i]

/-- The core's `may_map` does not panic and decides as the model's `mayMap`. -/
theorem may_map_spec {n : Nucleus} {s : HostAbi.State} (h : Sim n s)
    (t f : Usize) (p : Perms) (ht : t.val < NTENANTS.val) (hf : f.val < NFRAMES.val) :
    Nucleus.may_map n t f p ⦃ b => b = HostAbi.mayMap s t.val f.val (absPerms p) ⦄ := by
  have hfl : f.val < n.owner.val.length := by simp [NFRAMES] at hf; simpa using hf
  have ho := h.owner f.val hfl
  have hi := h.image f.val hfl
  unfold Nucleus.may_map HostAbi.mayMap
  step as ⟨owner, howner⟩
  subst howner
  rw [ho]
  cases hown : n.owner.val[f.val] with
  | Free => simp [absOwner]
  | Tenant o => simp [absOwner]; scalar_tac
  | Image i =>
    have hil := hi i hown
    simp [NIMAGES] at hil
    simp [NTENANTS] at ht
    simp only [absOwner]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have hg := h.grant t.val i.val (by simpa using ht) (by simpa using hil)
    subst ha hb
    simp [hg, absPerms]
    split <;> simp_all

end Refinement
