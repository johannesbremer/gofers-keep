/-
  The sandbox on the engine's machine: the layout as permissions of the
  engine's `Memory`, the invariant on the engine's `State`, and what it
  means for a step to be confined.
-/
import Arm64.Trusted.ISA.Semantics
import SfiArm64.Decode

open Sfi

namespace SfiArm64

open Arm64 (State Memory Perm Program)

/-! ## The layout -/

/-- What the rules leave open because they count in natural numbers and the
machine counts modulo `2 ^ 64`. The tenant's region with its guard zone, and
the code cache, must not run past the end of the address space. The code
cache must not start at address 0: `Sfi.target` gives 0 for a branch to
before address 0, where the machine wraps around. And the code cache must
not overlap the region or its guard zone (`apart`): the rules name the two
by different registers and never ask where they lie. -/
structure Fits (L : Layout) : Prop where
  data : L.base + dataSize + L.guard ≤ 2 ^ 64
  code : L.codeBase + codeSize ≤ 2 ^ 64
  codePos : 0 < L.codeBase
  apart : L.base + dataSize + L.guard ≤ L.codeBase ∨ L.codeBase + codeSize ≤ L.base

/-- `a` is the address of a byte in the code cache. -/
def inCode (L : Layout) (a : Nat) : Prop :=
  L.codeBase ≤ a ∧ a < L.codeBase + codeSize

/-- `a` is the address of a byte in the guard zone. -/
def inGuardZone (L : Layout) (a : Nat) : Prop :=
  L.base + dataSize ≤ a ∧ a < L.base + dataSize + L.guard

/-- The permissions of the layout. The guard zone has no permissions, the
code cache is readable and executable and not writable. Nothing is asked of
the tenant's region: its memory may be mapped or not, and an access to
memory that is not mapped faults. Nothing is said about any other address
either: that is the nucleus's own memory, and it may well be writable. -/
structure MemOk (L : Layout) (m : Memory) : Prop where
  guard : ∀ a : BitVec 64, inGuardZone L a.toNat →
    (m.perm a).r = false ∧ (m.perm a).w = false ∧ (m.perm a).x = false
  code : ∀ a : BitVec 64, inCode L a.toNat → m.perm a = some Perm.rx

/-- The layout depends on the permissions only. -/
theorem MemOk.of_perm {L : Layout} {m m' : Memory} (h : MemOk L m)
    (hp : ∀ a, m'.perm a = m.perm a) : MemOk L m' :=
  ⟨fun a ha => by rw [hp a]; exact h.guard a ha, fun a ha => (hp a).trans (h.code a ha)⟩

/-- A byte's permission is part of its cell. -/
theorem perm_of_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.perm a = m.perm a := by
  simp only [Memory.perm, h]

/-- The code cache does not overlap the tenant's region. -/
theorem code_not_region {L : Layout} (hL : Fits L) {a : Nat} (ha : inCode L a) :
    ¬ validAddr L a := by
  have h := hL.apart
  simp only [inCode, validAddr, dataSize, codeSize] at *
  omega

/-- The layout asks nothing of the tenant's region: whatever happens to the
permissions there, the layout's permissions stay. -/
theorem MemOk.of_outside {L : Layout} (hL : Fits L) {m m' : Memory} (h : MemOk L m)
    (hp : ∀ a : BitVec 64, ¬ validAddr L a.toNat → m'.perm a = m.perm a) : MemOk L m' := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [hp a (by simp only [inGuardZone, validAddr] at *; omega)]
    exact h.guard a ha
  · rw [hp a (code_not_region hL ha)]
    exact h.code a ha

/-! ## The invariant -/

/-- General-purpose register `r` (`x0` to `x30`). -/
def greg (s : State) (r : Sfi.Reg) : BitVec 64 := s.regs.read (BitVec.ofNat 5 r)

/-- What a word of the code cache may be: one the checker accepts at its
address, or zero. Zero is what memory holds that was never written. It is
not an instruction, and the engine halts when it fetches it. -/
def WordOk (L : Layout) (a : Nat) (w : Word) : Prop :=
  acceptsWord L a w = true ∨ w = 0#32

/-- Every aligned word of the code cache is one that may be there, apart
from the entry points of the nucleus (the hooked addresses of `prog`). At
an entry point the nucleus runs, whatever the word there is. -/
def CodeOk (prog : Program) (L : Layout) (m : Memory) : Prop :=
  ∀ a : BitVec 64, validPc L a.toNat → prog.externAt? a = none → WordOk L a.toNat (m.read32 a)

/-- `Sfi.Inv` on the engine's state: the reserved registers hold what the
rules rely on, the pc is in the code cache, memory is laid out as `MemOk`
says, and the code cache holds only what `CodeOk` allows. -/
structure Inv (prog : Program) (L : Layout) (s : State) : Prop where
  rb : (greg s RB).toNat = L.base
  rc : (greg s RC).toNat = L.codeBase
  ra : validAddr L (greg s RA).toNat
  rs : validAddr L (greg s RS).toNat
  rt : validPc L (greg s RT).toNat
  lr : validPc L (greg s LR).toNat
  pc : validPc L s.pc.toNat
  mem : MemOk L s.mem
  code : CodeOk prog L s.mem

/-- What a step of the tenant may change. Outside the tenant's region every
byte keeps its contents and its permission bits (`cells` holds both). No
permission changes anywhere. `x18` and `sp` keep their values. -/
structure Confined (L : Layout) (s s' : State) : Prop where
  cells : ∀ a : BitVec 64, ¬ validAddr L a.toNat → s'.mem.cells a = s.mem.cells a
  perm : ∀ a : BitVec 64, s'.mem.perm a = s.mem.perm a
  x18 : greg s' X18 = greg s X18
  sp : s'.sp = s.sp

theorem Confined.refl (L : Layout) (s : State) : Confined L s s :=
  ⟨fun _ _ => rfl, fun _ => rfl, rfl, rfl⟩

theorem Confined.trans {L : Layout} {s1 s2 s3 : State} (h12 : Confined L s1 s2)
    (h23 : Confined L s2 s3) : Confined L s1 s3 :=
  ⟨fun a ha => (h23.cells a ha).trans (h12.cells a ha),
   fun a => (h23.perm a).trans (h12.perm a),
   h23.x18.trans h12.x18, h23.sp.trans h12.sp⟩

/-! ## Memory -/

theorem cells_write8_ne (m : Memory) {a b : BitVec 64} (v : BitVec 8) (h : a ≠ b) :
    (m.write8 b v).cells a = m.cells a := by
  simp [Memory.write8, h]

theorem perm_write8 (m : Memory) (a b : BitVec 64) (v : BitVec 8) :
    (m.write8 b v).perm a = m.perm a := by
  unfold Memory.perm Memory.write8 Memory.rawPerm
  by_cases h : a = b
  · subst h
    simp only [↓reduceIte]
    cases hc : m.cells a with
    | none => rfl
    | some pb =>
      obtain ⟨p, x⟩ := pb
      cases p <;> rfl
  · simp only [h, ↓reduceIte]

/-- A store changes only the bytes it writes. -/
theorem cells_writeSized (m : Memory) (sz : Arm64.MemWidth) (ea v a : BitVec 64)
    (h : ∀ i, i < sz.bytes → a ≠ ea + BitVec.ofNat 64 i) :
    (m.writeSized sz ea v).cells a = m.cells a := by
  have h0 : a ≠ ea := by simpa using h 0 (by cases sz <;> decide)
  cases sz
  · simp only [Memory.writeSized]
    exact cells_write8_ne _ _ h0
  · simp only [Memory.writeSized, Memory.write16]
    rw [cells_write8_ne _ _ (h 1 (by decide)), cells_write8_ne _ _ (h 0 (by decide))]
  · simp only [Memory.writeSized, Memory.write32]
    rw [cells_write8_ne _ _ (h 3 (by decide)), cells_write8_ne _ _ (h 2 (by decide)),
      cells_write8_ne _ _ (h 1 (by decide)), cells_write8_ne _ _ (h 0 (by decide))]
  · simp only [Memory.writeSized, Memory.write64]
    rw [cells_write8_ne _ _ (h 7 (by decide)), cells_write8_ne _ _ (h 6 (by decide)),
      cells_write8_ne _ _ (h 5 (by decide)), cells_write8_ne _ _ (h 4 (by decide)),
      cells_write8_ne _ _ (h 3 (by decide)), cells_write8_ne _ _ (h 2 (by decide)),
      cells_write8_ne _ _ (h 1 (by decide)), cells_write8_ne _ _ (h 0 (by decide))]

/-- A store changes no permission. -/
theorem perm_writeSized (m : Memory) (sz : Arm64.MemWidth) (ea v a : BitVec 64) :
    (m.writeSized sz ea v).perm a = m.perm a := by
  cases sz <;>
    simp only [Memory.writeSized, Memory.write16, Memory.write32, Memory.write64, perm_write8]

/-- `allPerm` is a statement about each byte of the range. -/
theorem allPerm_iff (m : Memory) (p : Option Perm → Bool) (ea : BitVec 64) (n : Nat) :
    m.allPerm p ea n = true ↔ ∀ i, i < n → p (m.perm (ea + BitVec.ofNat 64 i)) = true := by
  induction n generalizing ea with
  | zero => simp [Memory.allPerm]
  | succ n ih =>
    simp only [Memory.allPerm, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hr⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ i =>
        have := hr i (by omega)
        rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 i] at this
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
      have := h (i + 1) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 i]

/-- A store that the machine lets through leaves every byte that is not
writable, or is executable, as it was. -/
theorem store_cells {m : Memory} {sz : Arm64.MemWidth} {ea : BitVec 64} (v : BitVec 64)
    {a : BitVec 64} (hw : m.canWrite ea sz.bytes = true)
    (ha : (m.perm a).w = false ∨ (m.perm a).x = true) :
    (m.writeSized sz ea v).cells a = m.cells a := by
  apply cells_writeSized
  intro i hi heq
  have := (allPerm_iff m _ ea sz.bytes).mp hw i hi
  rw [← heq] at this
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  rcases ha with ha | ha
  · rw [ha] at this; exact absurd this.1 (by decide)
  · rw [ha] at this; exact absurd this.2 (by decide)

/-- A word is read from four cells. -/
theorem read32_congr {m m' : Memory} {a : BitVec 64}
    (h : ∀ i, i < 4 → m'.cells (a + BitVec.ofNat 64 i) = m.cells (a + BitVec.ofNat 64 i)) :
    m'.read32 a = m.read32 a := by
  simp only [Memory.read32, Memory.read8]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

/-- The four bytes of an instruction in the code cache are in the code
cache. -/
theorem inCode_add {L : Layout} (hL : Fits L) {a : BitVec 64} (ha : validPc L a.toNat) {i : Nat}
    (hi : i < 4) : inCode L (a + BitVec.ofNat 64 i).toNat := by
  have hc := L.codeAligned
  have h2 := hL.code
  obtain ⟨h0, h1, h4⟩ := ha
  have : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [codeSize] at h1 h2
    omega
  simp only [inCode, codeSize] at *
  omega

/-- A change of memory that leaves everything outside the tenant's region
alone leaves the code cache as it was. -/
theorem CodeOk.of_outside {L : Layout} (hL : Fits L) {prog : Program} {m m' : Memory}
    (hc : CodeOk prog L m)
    (hcells : ∀ a : BitVec 64, ¬ validAddr L a.toNat → m'.cells a = m.cells a) :
    CodeOk prog L m' := by
  intro a ha hx
  have : m'.read32 a = m.read32 a :=
    read32_congr fun i hi => hcells _ (code_not_region hL (inCode_add hL ha hi))
  rw [this]
  exact hc a ha hx

end SfiArm64
