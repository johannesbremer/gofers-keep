/-
  The assumptions can be met. A layout that satisfies `Fits`, and a state of
  the engine's machine that satisfies `Inv` for it: the code cache is filled
  with `ret`. From it the engine takes a step.

  Without this, `steps_safe` could be true for want of any state to start
  from.
-/
import SfiArm64.Run

open Sfi

namespace SfiArm64

open Arm64 (State Memory Perm Program Step)

/-- The tenant's region at 64 GiB, a guard zone of 64 KiB, the code cache at
1 TiB. -/
def exL : Layout :=
  { base := 68719476736, guard := 65536, guardMin := by decide,
    codeBase := 1099511627776, codeAligned := by decide }

theorem exL_fits : Fits exL := ⟨by decide, by decide, by decide, by decide⟩

/-- Memory in which every word is `ret` (`0xD65F03C0`, little-endian), the
region is readable and writable, the code cache readable and executable,
and nothing else is mapped. -/
def exMem : Memory :=
  Memory.ofFn
    (fun a =>
      if a.toNat % 4 = 0 then 0xC0#8 else if a.toNat % 4 = 1 then 0x03#8
      else if a.toNat % 4 = 2 then 0x5F#8 else 0xD6#8)
    (fun a =>
      if 68719476736 ≤ a.toNat ∧ a.toNat < 68719476736 + 4294967296 then some Perm.rw
      else if 1099511627776 ≤ a.toNat ∧ a.toNat < 1099511627776 + 17179869184 then some Perm.rx
      else none)

/-- A state at the start of the code cache, with the reserved registers set
up. -/
def exState : State :=
  { regs := ⟨fun i =>
      if i = 28#5 ∨ i = 26#5 ∨ i = 25#5 then 68719476736#64 else 1099511627776#64⟩
    pc := 1099511627776#64
    mem := exMem }

theorem exMem_read32 {a : BitVec 64} (ha : validPc exL a.toNat) :
    exMem.read32 a = 0xD65F03C0#32 := by
  obtain ⟨h0, h1, h4⟩ := ha
  simp only [exL, codeSize] at h0 h1
  have hk : ∀ k, k < 4 → (a + BitVec.ofNat 64 k).toNat % 4 = k := by
    intro k hk
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have e0 := hk 0 (by decide)
  have e1 := hk 1 (by decide)
  have e2 := hk 2 (by decide)
  have e3 := hk 3 (by decide)
  simp only [Memory.read32, Memory.read8, exMem, Memory.ofFn, e0, e1, e2, e3]
  decide

theorem exState_inv (prog : Program) : Inv prog exL exState := by
  refine ⟨by decide, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide,
    by decide, by decide,
    ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    simp only [inGuardZone, exL, dataSize] at ha
    have h1 : ¬ (68719476736 ≤ a.toNat ∧ a.toNat < 68719476736 + 4294967296) := by omega
    have h2 : ¬ (1099511627776 ≤ a.toNat ∧ a.toNat < 1099511627776 + 17179869184) := by omega
    simp only [exState, exMem, Memory.perm, Memory.ofFn, h1, h2, ↓reduceIte, and_self]
  · intro a ha
    simp only [inCode, exL, codeSize] at ha
    have h1 : ¬ (68719476736 ≤ a.toNat ∧ a.toNat < 68719476736 + 4294967296) := by omega
    simp only [exState, exMem, Memory.perm, Memory.ofFn, h1, ha, and_self, ↓reduceIte]
    rfl
  · intro a ha _
    show acceptsWord exL a.toNat (exMem.read32 a) = true ∨ _
    left
    rw [exMem_read32 ha]
    have : Sfi.decode 0xD65F03C0#32 = some .ret := by decide
    simp only [acceptsWord, this, accepts]

/-- A program with no hooks: nothing but the code in memory. -/
theorem noHooks_default (L : Layout) : NoHooks L ({} : Program) := fun _ _ => rfl

/-- The engine takes a step from the example state. -/
theorem exState_steps : ∃ s', Step ({} : Program) exState s' := by
  have hw : acceptsWord exL exState.pc.toNat (exState.mem.read32 exState.pc) = true := by
    show acceptsWord exL _ (exMem.read32 _) = true
    rw [exMem_read32 (exState_inv ({} : Program)).pc]
    have : Sfi.decode 0xD65F03C0#32 = some .ret := by decide
    simp only [acceptsWord, this, accepts]
  have hdec : Arm64.decode (exState.mem.read32 exState.pc) ≠ none := by
    show Arm64.decode (exMem.read32 _) ≠ none
    rw [exMem_read32 (exState_inv ({} : Program)).pc]
    decide
  obtain ⟨j, -, hs⟩ := step_exists exL_fits (noHooks_default exL) (exState_inv _) rfl hw hdec
  exact ⟨_, hs⟩

end SfiArm64
