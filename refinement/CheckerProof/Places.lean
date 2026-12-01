/-
  Where the sandboxes of a tenant lie (`places` of the account, and
  `clear` and `place` in `checker/src/account.rs`).

  The account of a tenant notes the layout of every sandbox that the
  gate's `setup` gave. `place` notes one more only if it lies apart from
  each that is noted, which the Rust `apart` decides (`apart_total`). So
  the sandboxes that an account has noted lie apart, each from each other
  (`PlacesApart`), whatever is asked of the account: `place_spec`,
  `place_apart`.

  `Setup.lean` puts this together for the gate's `setup`, which asks
  `place` before it gives a gate: nobody else has to ask.
-/
import CheckerProof.Layout
import CheckerProof.Account

open Aeneas Aeneas.Std Result

namespace CheckerProof

open checker
open checker.account (Account)

instance : Inhabited Layout := ⟨⟨0#u64, 0#u64, 0#u64⟩⟩

/-- The sandboxes that an account has noted lie apart, each from each
other. -/
def PlacesApart (a : Account) : Prop := a.places.val.Pairwise ApartR

/-- `clear` does not panic. If it says yes, the sandbox lies apart from
each of the places from the `i`th on. -/
theorem clear_spec (places : alloc.vec.Vec Layout) (l : Layout) (i : Usize)
    (hi : i.val ≤ places.length) :
    account.clear places l i ⦃ r => r = true →
      ∀ j, i.val ≤ j → j < places.length → ApartR places.val[j]! l ⦄ := by
  unfold account.clear account.clear_loop
  apply loop.spec_decr_nat (fun (k : Usize) => places.length - k.val)
    (fun (k : Usize) => i.val ≤ k.val ∧ k.val ≤ places.length ∧
      ∀ j, i.val ≤ j → j < k.val → ApartR places.val[j]! l)
  · intro k ⟨hik, hkn, hbefore⟩
    unfold account.clear_loop.body
    simp only [alloc.vec.Vec.len]
    split
    · step as ⟨l1, hl1⟩
      step with apart_total l1 l as ⟨b, hb⟩
      split
      · rename_i hbt
        step*
        refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
        intro j hj1 hj2
        by_cases hjk : j = k.val
        · subst hjk
          rw [getElem!_pos places.val k.val (by scalar_tac), ← hl1]
          exact hb hbt
        · exact hbefore j hj1 (by scalar_tac)
      · simp
    · simp only [WP.spec_ok]
      intro _ j h1 h2
      exact hbefore j h1 (by scalar_tac)
  · exact ⟨Nat.le_refl _, hi, fun j h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩

/-- `place` does not panic. It changes nothing of the count of memory. If
it says yes, the sandbox lies apart from every sandbox that was noted, and
is noted now behind them; if it says no, nothing has changed. -/
theorem place_spec (a : Account) (l : Layout) :
    account.Account.place a l ⦃ b a' =>
      a'.limit = a.limit ∧ a'.rest = a.rest ∧ a'.used = a.used ∧ a'.marks = a.marks ∧
      (b = true → a'.places.val = a.places.val ++ [l] ∧ ∀ l0 ∈ a.places.val, ApartR l0 l) ∧
      (b = false → a' = a) ⦄ := by
  unfold account.Account.place
  have hsb : account.SANDBOXES.val = 64 := by simp [account.SANDBOXES]
  simp only [alloc.vec.Vec.len]
  split
  · step with clear_spec a.places l 0#usize (by scalar_tac) as ⟨b, hb⟩
    split
    · rename_i hbt
      step as ⟨v, hv⟩
      refine ⟨fun _ => ⟨hv, fun l0 hl0 => ?_⟩, fun h => by simp at h⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl0
      have := hb hbt j (Nat.zero_le _) (by scalar_tac)
      rwa [getElem!_pos a.places.val j hj] at this
    · simp
  · simp

/-- Sandboxes that lay apart before `place` still do afterwards, with the
new one among them. -/
theorem place_apart (a : Account) (l : Layout) (h : PlacesApart a) :
    account.Account.place a l ⦃ _ a' => PlacesApart a' ⦄ := by
  apply WP.spec_mono (place_spec a l)
  intro r hr
  obtain ⟨b, a'⟩ := r
  simp only [WP.uncurry'_pair] at hr ⊢
  obtain ⟨-, -, -, -, ht, hf⟩ := hr
  cases b with
  | false => rw [hf rfl]; exact h
  | true =>
    obtain ⟨hp, hall⟩ := ht rfl
    unfold PlacesApart
    rw [hp, List.pairwise_append]
    exact ⟨h, List.pairwise_singleton _ _, fun x hx y hy => by
      rw [List.mem_singleton] at hy; subst hy; exact hall x hx⟩

/-- Two different sandboxes that an account has noted lie apart. -/
theorem PlacesApart.of_mem {a : Account} (h : PlacesApart a) {l l' : Layout}
    (hl : l ∈ a.places.val) (hl' : l' ∈ a.places.val) (hne : l ≠ l') : ApartR l l' := by
  unfold PlacesApart at h
  exact List.Pairwise.forall_of_forall_of_flip (R := fun x y => x ≠ y → ApartR x y)
    (fun x _ hx => absurd rfl hx)
    (h.imp (S := fun x y => x ≠ y → ApartR x y) fun hxy _ => hxy)
    (h.imp (S := flip fun x y => x ≠ y → ApartR x y) fun hxy _ => hxy.symm) hl hl' hne

/-- A Rust layout is the layout of the rules in one way only. -/
theorem LayoutRel.unique {l : Layout} {L L' : Sfi.Layout} (h : LayoutRel l L)
    (h' : LayoutRel l L') : L = L' := by
  obtain ⟨b, g, _, c, _⟩ := L
  obtain ⟨b', g', _, c', _⟩ := L'
  have e1 : b = b' := h.base.trans h'.base.symm
  have e2 : g = g' := h.guard.trans h'.guard.symm
  have e3 : c = c' := h.codeBase.trans h'.codeBase.symm
  subst e1 e2 e3
  rfl

/-- Two sandboxes that an account has noted are the same place or lie
apart. This is what the theorem about a run asks of the sandboxes of a
tenant (`World.Ok.apart` in `WholeRun.lean`). -/
theorem PlacesApart.apart {a : Account} (h : PlacesApart a) {l l' : Layout}
    {L L' : Sfi.Layout} (hl : l ∈ a.places.val) (hl' : l' ∈ a.places.val)
    (hL : LayoutRel l L) (hL' : LayoutRel l' L') (hne : L ≠ L') : Apart L L' := by
  have hll : l ≠ l' := fun e => hne (by subst e; exact hL.unique hL')
  exact h.of_mem hl hl' hll L L' hL hL'

/-- info: 'CheckerProof.PlacesApart.apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PlacesApart.apart

/-- info: 'CheckerProof.place_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms place_spec

/-- info: 'CheckerProof.place_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms place_apart

/-- info: 'CheckerProof.PlacesApart.of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PlacesApart.of_mem

end CheckerProof
