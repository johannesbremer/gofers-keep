/-
  The account of a tenant's memory (`checker/src/account.rs`) and the
  gate's table of the pages that are a tenant's own (`held` and `note` in
  `checker/src/gate.rs`).

  * `take_spec`: memory is taken exactly if the tenant then has no more
    than its limit, with what the host layer holds for it; and then
    exactly that much is taken.
  * `give_spec`, `reach_spec`: what giving back and counting a memory
    object do, exactly.
  * `InLimit`: what an account never leaves, whatever is called on it:
    what the gates have given is no more than the limit.
  * `held_spec`, `note_spec`: the two loops over the table count and
    write what they say.

  `Gate.lean` puts these together for the gate's methods.
-/
import Aeneas
import Checker

open Aeneas Aeneas.Std Result

namespace CheckerProof

open checker
open checker.account (Account)

/-! ## Counting in a table -/

/-- How many of the entries `a..b` of the table `l` are not zero: the pages
among them that are the tenant's own. -/
def cnt (l : List U8) (a : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => cnt l a b + (if a ≤ b ∧ l[b]!.val ≠ 0 then 1 else 0)

/-- How many pages of a table are the tenant's own. -/
def owned (l : List U8) : Nat := cnt l 0 l.length

theorem cnt_succ_pos (l : List U8) (a b : Nat) (h : a ≤ b ∧ l[b]!.val ≠ 0) :
    cnt l a (b + 1) = cnt l a b + 1 := by
  simp only [cnt]
  split
  · rfl
  · contradiction

theorem cnt_succ_neg (l : List U8) (a b : Nat) (h : ¬ (a ≤ b ∧ l[b]!.val ≠ 0)) :
    cnt l a (b + 1) = cnt l a b := by
  simp only [cnt]
  split
  · contradiction
  · rfl

theorem cnt_empty (l : List U8) (a b : Nat) (h : b ≤ a) : cnt l a b = 0 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [cnt_succ_neg l a b (fun x => by omega), ih (by omega)]

theorem cnt_le (l : List U8) (a b : Nat) : cnt l a b ≤ b - a := by
  induction b with
  | zero => simp [cnt]
  | succ b ih =>
    by_cases h : a ≤ b ∧ l[b]!.val ≠ 0
    · rw [cnt_succ_pos l a b h]; omega
    · rw [cnt_succ_neg l a b h]; omega

theorem cnt_congr (l l' : List U8) (a b : Nat)
    (h : ∀ j, a ≤ j → j < b → l'[j]! = l[j]!) : cnt l' a b = cnt l a b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have ih' := ih (fun j h1 h2 => h j h1 (by omega))
    by_cases hc : a ≤ b ∧ l[b]!.val ≠ 0
    · have hc' : a ≤ b ∧ l'[b]!.val ≠ 0 := ⟨hc.1, by rw [h b hc.1 (by omega)]; exact hc.2⟩
      rw [cnt_succ_pos l a b hc, cnt_succ_pos l' a b hc', ih']
    · have hc' : ¬ (a ≤ b ∧ l'[b]!.val ≠ 0) := fun x =>
        hc ⟨x.1, by rw [← h b x.1 (by omega)]; exact x.2⟩
      rw [cnt_succ_neg l a b hc, cnt_succ_neg l' a b hc', ih']

theorem cnt_split (l : List U8) (a m b : Nat) (h1 : a ≤ m) (h2 : m ≤ b) :
    cnt l a b = cnt l a m + cnt l m b := by
  induction b with
  | zero =>
    have : m = 0 := by omega
    subst this
    rfl
  | succ b ih =>
    by_cases hm : m = b + 1
    · subst hm
      rw [cnt_empty l (b + 1) (b + 1) (Nat.le_refl _)]
      rfl
    · have ih' := ih (by omega)
      by_cases hc : l[b]!.val ≠ 0
      · rw [cnt_succ_pos l a b ⟨by omega, hc⟩, cnt_succ_pos l m b ⟨by omega, hc⟩, ih']
        omega
      · rw [cnt_succ_neg l a b (fun x => hc x.2), cnt_succ_neg l m b (fun x => hc x.2), ih']

theorem cnt_all (l : List U8) (a b : Nat) (h : ∀ j, a ≤ j → j < b → l[j]!.val ≠ 0) :
    cnt l a b = b - a := by
  induction b with
  | zero => simp [cnt]
  | succ b ih =>
    have ih' := ih (fun j h1 h2 => h j h1 (by omega))
    by_cases hab : a ≤ b
    · rw [cnt_succ_pos l a b ⟨hab, h b hab (by omega)⟩, ih']
      omega
    · rw [cnt_succ_neg l a b (fun x => hab x.1), ih']
      omega

theorem cnt_none (l : List U8) (a b : Nat) (h : ∀ j, a ≤ j → j < b → l[j]!.val = 0) :
    cnt l a b = 0 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have ih' := ih (fun j h1 h2 => h j h1 (by omega))
    rw [cnt_succ_neg l a b (fun x => x.2 (h b x.1 (by omega))), ih']

/-- A table that is as another outside the entries `a..b`. -/
def Elsewhere (l l' : List U8) (a b : Nat) : Prop :=
  l'.length = l.length ∧ ∀ j, ¬ (a ≤ j ∧ j < b) → l'[j]! = l[j]!

/-- The pages a tenant owns after the entries `a..b` of its table were
written: those it owned outside them, and those it owns among them now. -/
theorem owned_outside (l l' : List U8) (a b : Nat) (hab : a ≤ b) (hb : b ≤ l.length)
    (h : Elsewhere l l' a b) :
    owned l' + cnt l a b = owned l + cnt l' a b := by
  obtain ⟨hlen, hout⟩ := h
  unfold owned
  rw [hlen, cnt_split l 0 a l.length (Nat.zero_le _) (by omega),
    cnt_split l a b l.length hab hb,
    cnt_split l' 0 a l.length (Nat.zero_le _) (by omega),
    cnt_split l' a b l.length hab hb,
    cnt_congr l l' 0 a (fun j _ h2 => hout j (by omega)),
    cnt_congr l l' b l.length (fun j h1 _ => hout j (by omega))]
  omega

/-! ## The two loops over the table -/

theorem usize_le (x : Usize) : x.val ≤ 18446744073709551615 := by
  have h := Usize.cMax_bound
  have hx : x.val ≤ Usize.max := by scalar_tac
  rcases System.Platform.numBits_eq with e | e <;> rw [e] at h <;> omega

/-- A number of pages of a region, as an index. -/
theorem cast_usize (x : U64) (h : x.val < 4294967296) :
    (UScalar.cast UScalarTy.Usize x).val = x.val := by
  have hb := Usize.cMax_bound
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e] <;> omega

theorem get_set_eq64 (l : List U64) (k : Nat) (v : U64) (h : k < l.length) :
    (l.set k v)[k]! = v := by
  simp [h]

theorem get_set_ne64 (l : List U64) (k j : Nat) (v : U64) (h : k ≠ j) :
    (l.set k v)[j]! = l[j]! := by
  simp [h]

theorem get_set_eq (l : List U8) (k : Nat) (v : U8) (h : k < l.length) :
    (l.set k v)[k]! = v := by
  simp [h]

theorem get_set_ne (l : List U8) (k j : Nat) (v : U8) (h : k ≠ j) :
    (l.set k v)[j]! = l[j]! := by
  simp [h]

/-- `whole` says whether a number is whole pages. -/
@[step]
theorem whole_spec (x : U64) :
    gate.whole x ⦃ b => (b = true ↔ x.val % 16384 = 0) ⦄ := by
  unfold gate.whole
  have hps : gate.PAGE_SIZE.val = 16384 := by simp [gate.PAGE_SIZE]
  step*

/-- `held` does not panic, and counts the pages `i..hi` that are the
tenant's own. -/
theorem held_spec (own : alloc.vec.Vec U8) (i hi : Usize) (h1 : i.val ≤ hi.val)
    (h2 : hi.val ≤ own.length) :
    gate.held own i hi ⦃ n => n.val = cnt own.val i.val hi.val ⦄ := by
  unfold gate.held gate.held_loop
  apply loop.spec_decr_nat (fun (p : Usize × U64) => hi.val - p.1.val)
    (fun (p : Usize × U64) => i.val ≤ p.1.val ∧ p.1.val ≤ hi.val ∧
      p.2.val = cnt own.val i.val p.1.val)
  · intro p hp
    obtain ⟨k, n⟩ := p
    obtain ⟨hik, hkt, hn⟩ := hp
    simp only at hik hkt hn
    simp only []
    unfold gate.held_loop.body
    have hle := cnt_le own.val i.val k.val
    split
    · step
      have hk : k.val < own.val.length := by scalar_tac
      have e : (own.val)[k.val]! = i1 := by rw [getElem!_pos own.val k.val hk, i1_post]
      split
      · rename_i hne
        have hne' : (own.val)[k.val]!.val ≠ 0 := by
          rw [e]
          intro h0
          have : i1 = 0#u8 := by scalar_tac
          simp [this] at hne
        have hu := usize_le hi
        have hmax : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
        have hnk : n.val + 1 ≤ U64.max := by
          have : k.val < hi.val := by scalar_tac
          omega
        step*
        refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
        rw [i2_post, cnt_succ_pos own.val i.val k.val ⟨hik, hne'⟩]
        scalar_tac
      · rename_i hne
        have hne' : ¬ (i.val ≤ k.val ∧ (own.val)[k.val]!.val ≠ 0) := by
          rw [e]
          intro h0
          apply hne
          have : i1 ≠ 0#u8 := by
            intro h1
            rw [h1] at h0
            exact h0.2 rfl
          simp [this]
        step*
        refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
        rw [i2_post, cnt_succ_neg own.val i.val k.val hne']
        exact hn
    · simp only [WP.spec_ok]
      have : k.val = hi.val := by scalar_tac
      rw [← this]
      exact hn
  · exact ⟨Nat.le_refl _, h1, by simp [cnt_empty]⟩

/-- `note` does not panic. It writes `v` for the pages `i..hi` and leaves
the others as they were. -/
theorem note_spec (own : alloc.vec.Vec U8) (i hi : Usize) (v : U8) (h1 : i.val ≤ hi.val)
    (h2 : hi.val ≤ own.length) :
    gate.note own i hi v ⦃ own' => own'.length = own.length ∧
      (∀ j, i.val ≤ j → j < hi.val → own'.val[j]! = v) ∧
      (∀ j, ¬ (i.val ≤ j ∧ j < hi.val) → own'.val[j]! = own.val[j]!) ⦄ := by
  unfold gate.note gate.note_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec U8 × Usize) => hi.val - p.2.val)
    (fun (p : alloc.vec.Vec U8 × Usize) => i.val ≤ p.2.val ∧ p.2.val ≤ hi.val ∧
      p.1.length = own.length ∧
      (∀ j, i.val ≤ j → j < p.2.val → p.1.val[j]! = v) ∧
      (∀ j, ¬ (i.val ≤ j ∧ j < p.2.val) → p.1.val[j]! = own.val[j]!))
  · intro p hp
    obtain ⟨t, k⟩ := p
    obtain ⟨hik, hkt, hlen, hin, hout⟩ := hp
    simp only at hik hkt hlen hin hout
    simp only []
    unfold gate.note_loop.body
    split
    · step*
      have hk : k.val < t.val.length := by scalar_tac
      rw [index_mut_back_post]
      refine ⟨by scalar_tac, by scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
      · rw [alloc.vec.Vec.set_length]; exact hlen
      · intro j hj1 hj2
        rw [alloc.vec.Vec.set_val_eq]
        by_cases hjk : j = k.val
        · subst hjk
          exact get_set_eq t.val k.val v hk
        · rw [get_set_ne t.val k.val j v (fun h => hjk h.symm)]
          exact hin j hj1 (by scalar_tac)
      · intro j hj
        rw [alloc.vec.Vec.set_val_eq, get_set_ne t.val k.val j v (by scalar_tac)]
        exact hout j (by scalar_tac)
    · simp only [WP.spec_ok]
      have : k.val = hi.val := by scalar_tac
      rw [← this]
      exact ⟨hlen, hin, hout⟩
  · exact ⟨Nat.le_refl _, h1, rfl, fun j a b => absurd b (Nat.not_lt.mpr a), fun j _ => rfl⟩

/-! ## The account -/

/-- What an account never leaves: the gates have given no more than the
tenant may have. -/
def InLimit (a : Account) : Prop := a.used.val ≤ a.limit.val

/-- A new account has the limit it was given, and nothing is taken from it:
no page, and no memory object is counted. No sandbox is noted. -/
theorem new_spec (limit : U64) :
    account.Account.new limit ⦃ a => a.limit = limit ∧ a.rest = 0#u64 ∧ a.used = 0#u64 ∧
      a.marks = Array.repeat 256#usize 0#u64 ∧ a.places.val = [] ⦄ := by
  unfold account.Account.new
  simp [WP.spec_ok]

/-- `set_rest` notes what the host layer holds, and changes nothing else. -/
theorem set_rest_spec (a : Account) (pages : U64) :
    account.Account.set_rest a pages ⦃ a' => a'.rest = pages ∧ a'.limit = a.limit ∧
      a'.used = a.used ∧ a'.marks = a.marks ∧ a'.places = a.places ⦄ := by
  unfold account.Account.set_rest
  simp [WP.spec_ok]

/-- `take` does not panic. It takes exactly if the tenant then has no more
than it may, with what the host layer holds for it; then it takes exactly
what was asked, and otherwise nothing. The sandboxes that are noted stay
as they are, here and in `give` and `reach`. -/
@[step]
theorem take_spec (a : Account) (pages : U64) :
    account.Account.take a pages ⦃ b a' =>
      a'.limit = a.limit ∧ a'.rest = a.rest ∧ a'.marks = a.marks ∧
      (b = true ↔ a.used.val + a.rest.val + pages.val ≤ a.limit.val) ∧
      (b = true → a'.used.val = a.used.val + pages.val) ∧
      (b = false → a' = a) ∧ a'.places = a.places ⦄ := by
  unfold account.Account.take
  step*

/-- `give` does not panic, and gives back what it is told to. -/
@[step]
theorem give_spec (a : Account) (pages : U64) :
    account.Account.give a pages ⦃ a' =>
      a'.limit = a.limit ∧ a'.rest = a.rest ∧ a'.marks = a.marks ∧
      a'.used.val = a.used.val - pages.val ∧ a'.places = a.places ⦄ := by
  unfold account.Account.give
  step*

/-- `reach` does not panic for an object the account counts. It says yes
exactly if the object is counted that far already, or the tenant may have
the pages up to there; then the object is counted up to there, and the
pages that were missing are taken. Otherwise nothing changes. -/
theorem reach_spec (a : Account) (object e : U64) (ho : object.val < 256) :
    account.Account.reach a object e ⦃ b a' =>
      a'.limit = a.limit ∧ a'.rest = a.rest ∧
      (b = true ↔ e.val ≤ (a.marks.val[object.val]!).val ∨
        a.used.val + a.rest.val + (e.val - (a.marks.val[object.val]!).val) ≤ a.limit.val) ∧
      (b = true →
        a'.used.val + (a.marks.val[object.val]!).val =
          a.used.val + max (a.marks.val[object.val]!).val e.val ∧
        (a'.marks.val[object.val]!).val = max (a.marks.val[object.val]!).val e.val ∧
        ∀ j, j ≠ object.val → a'.marks.val[j]! = a.marks.val[j]!) ∧
      (b = false → a' = a) ∧ a'.places = a.places ⦄ := by
  unfold account.Account.reach
  have hi := cast_usize object (by omega)
  have hlen : a.marks.val.length = 256 := by scalar_tac
  step
  have hio : i.val = object.val := by rw [i_post]; exact hi
  step
  have hm : (a.marks.val[object.val]!).val = mark.val := by
    rw [getElem!_pos a.marks.val object.val (by omega), mark_post]
    simp only [hio]
  split
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    have : e.val ≤ mark.val := by scalar_tac
    refine ⟨trivial, trivial, ⟨fun _ => Or.inl (by omega), fun _ => trivial⟩,
      fun _ => ⟨by omega, by omega, fun _ _ => trivial⟩, by simp⟩
  · have hlt : mark.val < e.val := by scalar_tac
    step
    step
    split
    · rename_i hb
      have hlen1 : self1.marks.val.length = 256 := by scalar_tac
      step
      have hu := b_post4 hb
      have hc := b_post3.mp hb
      subst hb
      refine ⟨b_post, b_post1, ⟨fun _ => Or.inr (by omega), fun _ => trivial⟩,
        fun _ => ⟨by omega, ?_, ?_⟩, fun h => by simp at h, b_post6⟩
      · rw [a_post, Array.set_val_eq, hio, get_set_eq64 _ _ _ (by omega)]
        omega
      · intro j hj
        rw [a_post, Array.set_val_eq, hio, get_set_ne64 _ _ _ _ (fun h => hj h.symm), b_post2]
    · rename_i hb
      have hf : b = false := by simpa using hb
      have hn : ¬ (a.used.val + a.rest.val + i1.val ≤ a.limit.val) := fun h =>
        hb (b_post3.mpr h)
      have hsame := b_post5 hf
      subst hf
      simp only [WP.spec_ok, WP.uncurry'_pair]
      refine ⟨b_post, b_post1, ⟨fun h => by simp at h, fun q => absurd q (by omega)⟩,
        fun h => by simp at h, fun _ => hsame, by rw [hsame]⟩

/-- info: 'CheckerProof.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms new_spec

/-- info: 'CheckerProof.set_rest_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms set_rest_spec

/-- info: 'CheckerProof.take_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms take_spec

/-- info: 'CheckerProof.give_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms give_spec

/-- info: 'CheckerProof.reach_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_spec

/-- info: 'CheckerProof.held_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms held_spec

/-- info: 'CheckerProof.note_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms note_spec

end CheckerProof
