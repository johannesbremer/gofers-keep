/-
  What a tenant may name, and where it may connect
  (`checker/src/policy.rs`).

  Two questions are asked before the host layer acts for a tenant: whether
  some bytes are one name of a file, and whether an address is one a
  tenant may connect to. The theorems here say what the answers are, in
  both directions: `one_name` says yes exactly for the names `IsName`
  describes, and `may_connect` exactly for the addresses `MayConnect`
  describes. Neither panics.

  The gate asks them, before it hands the host layer a name or an address:
  `named_asks` and `connect_asks` in `Gate.lean`.

  Not said here: that the host layer uses as names of files only what the
  gate handed it as names, that it connects only where the gate told it
  to, and that the host's system calls do with a name what one expects of
  one name. That is the host layer's (`keep/src/files.rs`,
  `keep/src/net.rs`).
-/
import Aeneas
import Checker

open Aeneas Aeneas.Std Result

namespace CheckerProof

open checker

/-! ## Names -/

/-- The byte `b` as a small letter, if it is a capital letter. -/
def smallOf (b : Nat) : Nat := if 65 ≤ b ∧ b ≤ 90 then b + 32 else b

/-- `..namedfork`. -/
def fork : List Nat := [46, 46, 110, 97, 109, 101, 100, 102, 111, 114, 107]

/-- One name of a file or directory: not empty, at most 255 bytes, no `/`
(47) and no zero byte in it, and none of `.` (46), `..` and
`..namedfork`, the last in small or capital letters. -/
def IsName (b : List U8) : Prop :=
  0 < b.length ∧ b.length ≤ 255 ∧
  (∀ j, j < b.length → b[j]!.val ≠ 47 ∧ b[j]!.val ≠ 0) ∧
  ¬ (b.length = 1 ∧ b[0]!.val = 46) ∧
  ¬ (b.length = 2 ∧ b[0]!.val = 46 ∧ b[1]!.val = 46) ∧
  ¬ (b.length = 11 ∧ ∀ j, j < 11 → smallOf b[j]!.val = fork[j]!)

/-- The constant of the Rust code is `..namedfork`. -/
theorem fork_at (j : Nat) (hj : j < 11) : (policy.FORK.val[j]!).val = fork[j]! := by
  unfold policy.FORK fork
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
      j = 10 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl

theorem small_spec (b : U8) :
    policy.small b ⦃ r => r.val = smallOf b.val ⦄ := by
  unfold policy.small smallOf
  split
  · split
    · step*
    · simp only [WP.spec_ok]
      split <;> first | rfl | scalar_tac
  · simp only [WP.spec_ok]
    split <;> first | rfl | scalar_tac

/-- From byte `i` on there is neither a `/` nor a zero byte, exactly if
`plain` says so. -/
@[step]
theorem plain_spec (nm : Slice U8) (i : Usize) (hi : i.val ≤ nm.length) :
    policy.plain nm i ⦃ r => (r = true ↔
      ∀ j, i.val ≤ j → j < nm.length → nm.val[j]!.val ≠ 47 ∧ nm.val[j]!.val ≠ 0) ⦄ := by
  unfold policy.plain policy.plain_loop
  apply loop.spec_decr_nat (fun (k : Usize) => nm.length - k.val)
    (fun (k : Usize) => i.val ≤ k.val ∧ k.val ≤ nm.length ∧
      ∀ j, i.val ≤ j → j < k.val → nm.val[j]!.val ≠ 47 ∧ nm.val[j]!.val ≠ 0)
  · intro k ⟨hik, hkn, hbefore⟩
    unfold policy.plain_loop.body
    simp only [Slice.len]
    split
    · step*
      · simp only [Bool.false_eq_true, false_iff]
        intro h
        have hk := (h k.val hik (by scalar_tac)).1
        rw [getElem!_pos nm.val k.val (by scalar_tac)] at hk
        simp_all
      · simp only [Bool.false_eq_true, false_iff]
        intro h
        have hk := (h k.val hik (by scalar_tac)).2
        rw [getElem!_pos nm.val k.val (by scalar_tac)] at hk
        simp_all
      · refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
        intro j hj1 hj2
        by_cases hjk : j = k.val
        · subst hjk
          rw [getElem!_pos nm.val k.val (by scalar_tac), ← i2_post]
          constructor <;> scalar_tac
        · exact hbefore j hj1 (by scalar_tac)
    · simp only [WP.spec_ok]
      constructor
      · intro _ j h1 h2
        exact hbefore j h1 (by scalar_tac)
      · intro _
        trivial
  · exact ⟨Nat.le_refl _, hi, fun j h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩

/-- An 11-byte name is `..namedfork` from byte `i` on, in small or capital
letters, exactly if `fork_from` says so. -/
theorem fork_from_spec (nm : Slice U8) (hn : nm.length = 11) (i : Usize)
    (hi : i.val ≤ 11) :
    policy.fork_from nm i ⦃ r => (r = true ↔
      ∀ j, i.val ≤ j → j < 11 → smallOf nm.val[j]!.val = fork[j]!) ⦄ := by
  unfold policy.fork_from policy.fork_from_loop
  apply loop.spec_decr_nat (fun (k : Usize) => 11 - k.val)
    (fun (k : Usize) => i.val ≤ k.val ∧ k.val ≤ 11 ∧
      ∀ j, i.val ≤ j → j < k.val → smallOf nm.val[j]!.val = fork[j]!)
  · intro k ⟨hik, hk11, hbefore⟩
    unfold policy.fork_from_loop.body
    split
    · have hf := fork_at k.val (by scalar_tac)
      step
      step with small_spec
      step*
      · have hne : (i2 != i3) = true := by assumption
        simp only [Bool.false_eq_true, false_iff]
        intro h
        have hk := h k.val hik (by scalar_tac)
        rw [getElem!_pos nm.val k.val (by scalar_tac), ← i1_post, ← i2_post] at hk
        rw [getElem!_pos policy.FORK.val k.val (by scalar_tac), ← i3_post] at hf
        have e : i2.val = i3.val := hk.trans hf.symm
        have : i2 = i3 := by scalar_tac
        simp [this] at hne
      · have hne : ¬(i2 != i3) = true := by assumption
        refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
        intro j hj1 hj2
        by_cases hjk : j = k.val
        · subst hjk
          have e : i2.val = i3.val := by simpa using hne
          rw [getElem!_pos policy.FORK.val k.val (by scalar_tac)] at hf
          rw [getElem!_pos nm.val k.val (by scalar_tac), ← i1_post, ← i2_post, e, i3_post]
          exact hf
        · exact hbefore j hj1 (by scalar_tac)
    · simp only [WP.spec_ok]
      constructor
      · intro _ j h1 h2
        exact hbefore j h1 (by scalar_tac)
      · intro _
        trivial
  · exact ⟨Nat.le_refl _, hi, fun j h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩

@[step]
theorem is_dot_spec (nm : Slice U8) :
    policy.is_dot nm ⦃ r => (r = true ↔ nm.length = 1 ∧ nm.val[0]!.val = 46) ⦄ := by
  unfold policy.is_dot
  simp only [Slice.len]
  split
  · step*
    have hlen : nm.length = 1 := by scalar_tac
    rw [getElem!_pos nm.val 0 (by scalar_tac), ← i1_post]
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨hlen, by scalar_tac⟩
    · intro h
      scalar_tac
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    intro h
    scalar_tac

@[step]
theorem is_dots_spec (nm : Slice U8) :
    policy.is_dots nm ⦃ r => (r = true ↔
      nm.length = 2 ∧ nm.val[0]!.val = 46 ∧ nm.val[1]!.val = 46) ⦄ := by
  unfold policy.is_dots
  simp only [Slice.len]
  split
  · step*
    · have hlen : nm.length = 2 := by scalar_tac
      rw [getElem!_pos nm.val 0 (by scalar_tac), getElem!_pos nm.val 1 (by scalar_tac),
        ← i1_post, ← i2_post]
      simp only [decide_eq_true_eq]
      constructor
      · intro h
        exact ⟨hlen, by scalar_tac, by scalar_tac⟩
      · intro h
        scalar_tac
    · simp only [Bool.false_eq_true, false_iff]
      intro h
      have h0 := h.2.1
      rw [getElem!_pos nm.val 0 (by scalar_tac), ← i1_post] at h0
      scalar_tac
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    intro h
    scalar_tac

@[step]
theorem is_fork_spec (nm : Slice U8) :
    policy.is_fork nm ⦃ r => (r = true ↔
      nm.length = 11 ∧ ∀ j, j < 11 → smallOf nm.val[j]!.val = fork[j]!) ⦄ := by
  unfold policy.is_fork
  simp only [Slice.len]
  split
  · step with fork_from_spec
    have hlen : nm.length = 11 := by scalar_tac
    rw [r_post]
    constructor
    · intro h
      exact ⟨hlen, fun j hj => h j (Nat.zero_le _) hj⟩
    · intro h j _ hj
      exact h.2 j hj
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    intro h
    scalar_tac

/-- `one_name` does not panic, and says yes exactly for a name. -/
theorem one_name_spec (nm : Slice U8) :
    policy.one_name nm ⦃ r => (r = true ↔ IsName nm.val) ⦄ := by
  unfold policy.one_name IsName
  simp only [Slice.len]
  step*
  have hb : b = true := by assumption
  have hb1 : ¬b1 = true := by assumption
  have hb2 : ¬b2 = true := by assumption
  have h0 : 0 < nm.val.length := by scalar_tac
  have h255 : nm.val.length ≤ 255 := by scalar_tac
  have hplain := b_post.mp hb
  simp only [decide_eq_true_eq]
  constructor
  · intro hb3
    exact ⟨h0, h255, fun j hj => hplain j (Nat.zero_le _) hj, fun h => hb1 (b1_post.mpr h),
      fun h => hb2 (b2_post.mpr h), fun h => hb3 (b3_post.mpr h)⟩
  · intro h hb3
    exact h.2.2.2.2.2 (b3_post.mp hb3)

/-! ## Addresses -/

/-- An address a tenant may connect to: there is a network, the address
does not begin with 0 and not with 224 or more, and if it begins with 127,
the loopback is allowed. -/
def MayConnect (first : Nat) (network loopback : Bool) : Prop :=
  network = true ∧ first ≠ 0 ∧ first < 224 ∧ (first = 127 → loopback = true)

/-- `may_connect` does not panic, and says yes exactly for an address a
tenant may connect to. -/
theorem may_connect_spec (address : Array U8 4#usize) (network loopback : Bool) :
    policy.may_connect address network loopback ⦃ r =>
      (r = true ↔ MayConnect address.val[0]!.val network loopback) ⦄ := by
  unfold policy.may_connect MayConnect
  step*
  all_goals
    rw [getElem!_pos address.val 0 (by scalar_tac), ← first_post]
    simp_all

/-- info: 'CheckerProof.one_name_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_name_spec

/-- info: 'CheckerProof.may_connect_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms may_connect_spec

end CheckerProof
