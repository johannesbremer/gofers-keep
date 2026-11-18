/-
  The toy machine's `install` on the engine's machine: the nucleus writes
  one instruction word into the code cache if the checker accepts it there.
  This is one way to make a `Move.install`, so `run_safe` covers it.
-/
import SfiArm64.Run

open Sfi

namespace SfiArm64

open Arm64 (State Memory Perm Program Step)

theorem read8_write8 (m : Memory) (a b : BitVec 64) (v : BitVec 8) :
    (m.write8 b v).read8 a = if a = b then v else m.read8 a := by
  unfold Memory.read8 Memory.write8
  by_cases h : a = b <;> simp only [h, ↓reduceIte]

theorem add_ofNat_ne (a : BitVec 64) {i k : Nat} (hi : i < 4) (hk : k < 4) (h : i ≠ k) :
    a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 k := by
  intro hc
  have h1 : (a.toNat + i % 2 ^ 64) % 2 ^ 64 = (a.toNat + k % 2 ^ 64) % 2 ^ 64 := by
    simpa only [BitVec.toNat_add, BitVec.toNat_ofNat] using congrArg BitVec.toNat hc
  have := a.isLt
  omega

/-- The four bytes of a word, put together again. -/
theorem bytes_eq (w : BitVec 32) :
    w.extractLsb' 24 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 0 8 = w := by
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by rfl),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by rfl),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by rfl)]
  exact BitVec.extractLsb'_eq_self

/-- Reading back the word that was written. -/
theorem read32_write32 (m : Memory) (a : BitVec 64) (w : BitVec 32) :
    (m.write32 a w).read32 a = w := by
  have n01 := add_ofNat_ne a (i := 0) (k := 1) (by decide) (by decide) (by decide)
  have n02 := add_ofNat_ne a (i := 0) (k := 2) (by decide) (by decide) (by decide)
  have n03 := add_ofNat_ne a (i := 0) (k := 3) (by decide) (by decide) (by decide)
  have n12 := add_ofNat_ne a (i := 1) (k := 2) (by decide) (by decide) (by decide)
  have n13 := add_ofNat_ne a (i := 1) (k := 3) (by decide) (by decide) (by decide)
  have n23 := add_ofNat_ne a (i := 2) (k := 3) (by decide) (by decide) (by decide)
  simp only [Memory.read32, Memory.write32, read8_write8, n01, n02, n03, n12, n13, n23,
    ↓reduceIte]
  exact bytes_eq w

/-- Writing a word changes only its four bytes. -/
theorem cells_write32 (m : Memory) (a b : BitVec 64) (w : BitVec 32)
    (h : ∀ i, i < 4 → b ≠ a + BitVec.ofNat 64 i) : (m.write32 a w).cells b = m.cells b := by
  simp only [Memory.write32]
  rw [cells_write8_ne _ _ (h 3 (by decide)), cells_write8_ne _ _ (h 2 (by decide)),
    cells_write8_ne _ _ (h 1 (by decide)), cells_write8_ne _ _ (h 0 (by decide))]

theorem perm_write32 (m : Memory) (a b : BitVec 64) (w : BitVec 32) :
    (m.write32 a w).perm b = m.perm b := by
  simp only [Memory.write32, perm_write8]

/-- The nucleus puts the word `w` at address `a` of the code cache, if the
checker accepts it there. Otherwise nothing changes. -/
def installWord (L : Layout) (s : State) (a : BitVec 64) (w : Word) : State :=
  if validPc L a.toNat ∧ acceptsWord L a.toNat w = true then
    { s with mem := s.mem.write32 a w }
  else s

/-- Writing an accepted word at an address of the code cache: afterwards
the code cache still holds only what may be there, no permission has
changed, and no byte outside the code cache has changed. -/
theorem write32_code {L : Layout} (hL : Fits L) {prog : Program} {m : Memory}
    (hc : CodeOk prog L m) {a : BitVec 64} {w : Word} (ha : validPc L a.toNat)
    (hw : acceptsWord L a.toNat w = true) :
    CodeOk prog L (m.write32 a w) ∧ (∀ b, (m.write32 a w).perm b = m.perm b) ∧
      (∀ b : BitVec 64, ¬ inCode L b.toNat → (m.write32 a w).cells b = m.cells b) := by
  have hcode := hL.code
  simp only [codeSize] at hcode
  have hat : ∀ (b : BitVec 64), validPc L b.toNat → ∀ i, i < 4 →
      (b + BitVec.ofNat 64 i).toNat = b.toNat + i := by
    intro b hb i hi
    obtain ⟨-, h1, h4⟩ := hb
    have hal := L.codeAligned
    simp only [codeSize] at h1
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, fun b => perm_write32 _ _ b _, ?_⟩
  · intro b hb hx
    by_cases hba : b = a
    · subst hba
      rw [read32_write32]; exact Or.inl hw
    · have : (m.write32 a w).read32 b = m.read32 b := by
        apply read32_congr
        intro j hj
        apply cells_write32
        intro i hi heq
        have e1 := hat b hb j hj
        have e2 := hat a ha i hi
        rw [heq] at e1
        have hne : b.toNat ≠ a.toNat := fun hc => hba (BitVec.eq_of_toNat_eq hc)
        have ha4 := ha.2.2
        have hb4 := hb.2.2
        omega
      rw [this]; exact hc b hb hx
  · intro b hb
    apply cells_write32
    intro i hi heq
    exact hb (heq ▸ inCode_add hL ha hi)

/-- Installing a word is a run of the system, whatever the word and the
address. -/
theorem installWord_run {L : Layout} (hL : Fits L) (prog : Program) {s : State} (h : Inv prog L s)
    (a : BitVec 64) (w : Word) : Run prog L s (installWord L s a w) := by
  unfold installWord
  split
  · next hc =>
    obtain ⟨hcode, hperm, hcells⟩ := write32_code hL h.code hc.1 hc.2
    exact Run.move (Move.install (s.mem.write32 a w) hcells hperm hcode) (Run.refl _)
  · exact Run.refl s

end SfiArm64
