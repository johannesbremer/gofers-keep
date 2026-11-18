/-
  Facts about instruction words that are given by a mask and a value:
  `w &&& M = V`. They decide which branch of the engine's decoder a word
  takes, without bit-blasting.
-/
import Arm64.Trusted.ISA.Decode
import Sfi.Word

namespace SfiArm64

/-- A word that matches `M`/`V` does not match `M'`/`V'` if the two patterns
disagree on a bit they both fix. -/
theorem mask_ne {w M V : BitVec 32} (h : w &&& M = V) (M' V' : BitVec 32)
    (hne : (V &&& M' != V' &&& M) = true) : (w &&& M' == V') = false := by
  apply Bool.eq_false_iff.mpr
  intro h'
  have h' : w &&& M' = V' := by simpa using h'
  have : V &&& M' = V' &&& M := by
    rw [← h, ← h', BitVec.and_assoc, BitVec.and_assoc, BitVec.and_comm M M']
  simp [this] at hne

/-- A word that matches `M`/`V` matches every pattern that `M`/`V` implies. -/
theorem mask_eq {w M V : BitVec 32} (h : w &&& M = V) (M' V' : BitVec 32)
    (hsub : (M &&& M' == M' && V &&& M' == V') = true) : (w &&& M' == V') = true := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hsub
  obtain ⟨h1, h2⟩ := hsub
  rw [beq_iff_eq, ← h2, ← h, BitVec.and_assoc, h1]

/-- A word that matches `M`/`V` is not the word `c` if `c` does not match. -/
theorem mask_ne_const {w M V : BitVec 32} (h : w &&& M = V) (c : BitVec 32)
    (hne : (c &&& M != V) = true) : (w == c) = false := by
  apply Bool.eq_false_iff.mpr
  intro h'
  have h' : w = c := by simpa using h'
  subst h'
  simp [h] at hne

/-- A bit that the mask fixes. -/
theorem mask_bit {w M V : BitVec 32} (h : w &&& M = V) (i : Nat)
    (hi : M.getLsbD i = true) : w.getLsbD i = V.getLsbD i := by
  rw [← h, BitVec.getLsbD_and, hi, Bool.and_true]

/-- A field that the mask fixes. -/
theorem mask_fld {w M V : BitVec 32} (h : w &&& M = V) (lo len : Nat)
    (hm : (M.extractLsb' lo len == BitVec.allOnes len) = true) :
    w.extractLsb' lo len = V.extractLsb' lo len := by
  rw [← h, BitVec.extractLsb'_and, beq_iff_eq.mp hm, BitVec.and_allOnes]

/-- A word with a known field does not match a pattern that fixes the field
to something else. -/
theorem fld_ne {w : BitVec 32} {lo len : Nat} {v : BitVec len}
    (h : w.extractLsb' lo len = v) (M' V' : BitVec 32)
    (hne : (M'.extractLsb' lo len == BitVec.allOnes len && V'.extractLsb' lo len != v) = true) :
    (w &&& M' == V') = false := by
  apply Bool.eq_false_iff.mpr
  intro h'
  have h' : w &&& M' = V' := by simpa using h'
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hne
  apply hne.2
  rw [← h', BitVec.extractLsb'_and, hne.1, BitVec.and_allOnes, h]

/-- A field given as a number, as a bit-vector. -/
theorem fld_eq {w : BitVec 32} {lo len k : Nat} (h : Sfi.fld w lo len = k) :
    w.extractLsb' lo len = BitVec.ofNat len k := by
  apply BitVec.eq_of_toNat_eq
  have hlt : (w.extractLsb' lo len).toNat < 2 ^ len := BitVec.isLt _
  unfold Sfi.fld at h
  rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt hlt]

/-- A one-bit field. -/
theorem fld_bit (w : BitVec 32) (i : Nat) : w.getLsbD i = decide (Sfi.fld w i 1 = 1) := by
  unfold Sfi.fld
  have h1 : (w.extractLsb' i 1).getLsbD 0 = w.getLsbD i := by simp
  have h2 : (w.extractLsb' i 1).toNat < 2 := BitVec.isLt _
  rw [← h1, BitVec.getLsbD, Nat.testBit_zero]
  generalize (w.extractLsb' i 1).toNat = n at h2 ⊢
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl <;> decide

end SfiArm64
