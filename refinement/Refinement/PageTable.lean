import Refinement.Helpers

/-! Lemmas about the page-table array and the reverse map, shared by `map`,
`unmap` and `reap`. -/

open Aeneas Aeneas.Std Result

set_option maxRecDepth 2048

namespace Refinement
open nucleus

abbrev PtArray := Array (Array (Array (Option Pte) 3#usize) 2#usize) 3#usize

theorem readD_some {α β : Type} {k : Usize} {a : Array α k} {i : Nat} {f : α → Option β} {y : β}
    (h : readD a i none f = some y) : i < k.val ∧ ∃ x, f x = some y := by
  unfold readD at h
  split at h
  · next x hx =>
    have hlt := (List.getElem?_eq_some_iff.mp hx).1
    exact ⟨by simpa using hlt, x, h⟩
  · cases h

/-- A mapped page lies inside the core's sizes. -/
theorem ptAt_inrange {a : PtArray} {l : HostAbi.Loc} {e : HostAbi.Pte} (hl : ptAt a l = some e) :
    (l.t : Nat) < 3 ∧ (l.a : Nat) < 2 ∧ (l.v : Nat) < 3 := by
  obtain ⟨h1, sp, hl⟩ := readD_some hl
  obtain ⟨h2, pg, hl⟩ := readD_some hl
  obtain ⟨h3, _⟩ := readD_some hl
  exact ⟨h1, h2, h3⟩

theorem idx_inj (a b c a' b' c' : Nat) (hb : b < 2) (hc : c < 3) (hb' : b' < 2) (hc' : c' < 3)
    (h : (a * 2 + b) * 3 + c = (a' * 2 + b') * 3 + c') : a = a' ∧ b = b' ∧ c = c' := by
  omega

theorem idx_lt (a b c : Nat) (ha : a < 3) (hb : b < 2) (hc : c < 3) :
    (a * 2 + b) * 3 + c < 18 := by
  omega

/-- Reading the page table where the core just indexed it. -/
theorem ptAt_eq {a : PtArray} {lt la lv : Usize} {a2 : Array (Array (Option Pte) 3#usize) 2#usize}
    {a3 : Array (Option Pte) 3#usize} {x : Option Pte}
    {hb2 : lt.val < a.val.length} {hb3 : la.val < a2.val.length} {hbx : lv.val < a3.val.length}
    (h2 : a2 = a.val[lt.val]'hb2) (h3 : a3 = a2.val[la.val]'hb3) (hx : x = a3.val[lv.val]'hbx) :
    ptAt a ⟨lt.val, la.val, lv.val⟩ = x.map absPte :=
  ((readD_eq h2).trans (readD_eq h3)).trans (readD_eq hx)

/-- Reading the page table after the core stored `x` at one page. -/
theorem ptAt_set {a : PtArray} {lt la lv : Usize} {a2 : Array (Array (Option Pte) 3#usize) 2#usize}
    {a3 : Array (Option Pte) 3#usize} (x : Option Pte) (l : HostAbi.Loc)
    {hb2 : lt.val < a.val.length} {hb3 : la.val < a2.val.length}
    (h2 : a2 = a.val[lt.val]'hb2) (h3 : a3 = a2.val[la.val]'hb3)
    (ht : lt.val < (3#usize).val) (ha : la.val < (2#usize).val) (hv : lv.val < (3#usize).val) :
    ptAt (a.set lt (a2.set la (a3.set lv x))) l =
      if l = ⟨lt.val, la.val, lv.val⟩ then x.map absPte else ptAt a l := by
  obtain ⟨t, sp, v⟩ := l
  have hrow : ∀ sp' v', ptAt a ⟨lt.val, sp', v'⟩ =
      readD a2 sp' none (readD · v' none (Option.map absPte)) := fun _ _ => readD_eq h2
  have hpage : ∀ v', ptAt a ⟨lt.val, la.val, v'⟩ = readD a3 v' none (Option.map absPte) :=
    fun _ => (readD_eq h2).trans (readD_eq h3)
  by_cases h1 : t = lt.val
  · subst h1
    by_cases h2' : sp = la.val
    · subst h2'
      by_cases h3' : v = lv.val
      · subst h3'; simp [readD_set _ _ _ _ _ _ ht, readD_set _ _ _ _ _ _ ha, readD_set _ _ _ _ _ _ hv]
      · simp [readD_set _ _ _ _ _ _ ht, readD_set _ _ _ _ _ _ ha, readD_set _ _ _ _ _ _ hv, h3', hpage]
    · simp [readD_set _ _ _ _ _ _ ht, readD_set _ _ _ _ _ _ ha, h2', hrow]
  · simp [readD_set _ _ _ _ _ _ ht, h1]

/-- Removing one element from a list without duplicates shortens it by one. -/
theorem length_filter_ne {α : Type} [DecidableEq α] (L : List α) (a : α) (hnd : L.Nodup)
    (ha : a ∈ L) : (L.filter (fun x => decide (x ≠ a))).length + 1 = L.length := by
  induction L with
  | nil => cases ha
  | cons b L ih =>
    rw [List.nodup_cons] at hnd
    by_cases hb : b = a
    · subst hb
      have hL : L.filter (fun x => decide (x ≠ b)) = L := by
        rw [List.filter_eq_self]
        intro x hx
        simp only [decide_eq_true_eq]
        rintro rfl
        exact hnd.1 hx
      rw [List.filter_cons_of_neg (by simp), hL, List.length_cons]
    · have ha' : a ∈ L := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h.symm hb
        · exact h
      rw [List.filter_cons_of_pos (by simpa using hb), List.length_cons, ih hnd.2 ha',
        List.length_cons]

/-- The model's reverse map of a frame lists at most as many pages as the
core has. This is why the core's count cannot overflow. -/
theorem rmap_length_le {n : Nucleus} {m : Machine} {s : HostAbi.State} (h : Sim n m s) (f : Nat) :
    (s.rmap f).length ≤ 18 := by
  let idx : HostAbi.Loc → Nat := fun l => ((l.t : Nat) * 2 + (l.a : Nat)) * 3 + (l.v : Nat)
  have hin : ∀ l ∈ s.rmap f, (l.t : Nat) < 3 ∧ (l.a : Nat) < 2 ∧ (l.v : Nat) < 3 := by
    intro l hl
    obtain ⟨e, he, _⟩ := h.rexact f l hl
    rw [h.pt l] at he
    exact ptAt_inrange he
  have hnd : ((s.rmap f).map idx).Nodup := by
    apply List.Nodup.map_on _ (h.rnodup f)
    intro x hx y hy hxy
    obtain ⟨h1, h2, h3⟩ := hin x hx
    obtain ⟨h4, h5, h6⟩ := hin y hy
    obtain ⟨xt, xa, xv⟩ := x
    obtain ⟨yt, ya, yv⟩ := y
    have := idx_inj xt xa xv yt ya yv h2 h3 h5 h6 hxy
    simp only [HostAbi.Loc.mk.injEq]
    exact this
  have hsub : (s.rmap f).map idx ⊆ List.range 18 := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h1, h2, h3⟩ := hin l hl
    simp only [List.mem_range]
    exact idx_lt _ _ _ h1 h2 h3
  have := (List.subperm_of_subset hnd hsub).length_le
  simpa using this

/-- `may_map` does not panic and decides as the model's `mayMap`. This is the
check the isolation proof rests on. -/
theorem may_map_spec {n : Nucleus} {m : Machine} {s : HostAbi.State} (h : Sim n m s)
    (t f : Usize) (p : Perms) (ht : t.val < 3) (hf : f.val < 8) :
    Nucleus.may_map n t f p ⦃ b => b = HostAbi.mayMap s t.val f.val (absPerms p) ⦄ := by
  have ho := h.owner f.val
  unfold Nucleus.may_map HostAbi.mayMap
  step as ⟨owner, howner⟩
  have hv : ownerAt n.owner f.val = absOwner owner := readD_eq howner
  rw [ho, hv]
  cases hown : owner with
  | Free => simp [absOwner]
  | Tenant o => simp [absOwner]; scalar_tac
  | Image i =>
    have hil : i.val < 2 := h.image f.val i (by
      rw [List.getElem?_eq_getElem (by scalar_tac), ← howner, hown])
    simp only [absOwner]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have hg := h.grant t.val i.val ht hil
    have hvg : grantAt n.grant t.val i.val = b := (readD_eq ha).trans (readD_eq hb)
    simp [hg, hvg, absPerms]
    split <;> simp_all

end Refinement
