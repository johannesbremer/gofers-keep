/-
  The Rust checker against the Lean rules: the layout constructor and the
  question the nucleus asks before it writes to the code cache.
-/
import CheckerProof.Accepts
import SfiArm64.Layout

open Aeneas Aeneas.Std Result

set_option maxRecDepth 2048

namespace CheckerProof

/-- What the nucleus needs to know about where a layout lies. The proofs
on arm64 need `fits`, which also says that the code cache does not overlap
the region or its guard zone. The two limits keep every address below
`2 ^ 47`, where no host ignores the top byte of an address. -/
structure Placed (L : Sfi.Layout) : Prop where
  fits : SfiArm64.Fits L
  dataLimit : L.base + Sfi.dataSize + L.guard ≤ 2 ^ 47
  codeLimit : L.codeBase + Sfi.codeSize ≤ 2 ^ 47

/-- `layout` does not panic, and what it gives has the three numbers it was
asked for and passed every check. -/
theorem layout_checks (base guard code_base : U64) :
    checker.layout base guard code_base ⦃ o => ∀ l, o = some l →
      l.base = base ∧ l.guard = guard ∧ l.code_base = code_base ∧
      8 ≤ guard.val ∧
      base.val + 4294967296 + guard.val ≤ 140737488355328 ∧
      0 < code_base.val ∧ code_base.val % 4 = 0 ∧
      code_base.val + 17179869184 ≤ 140737488355328 ∧
      (base.val + 4294967296 + guard.val ≤ code_base.val ∨
        code_base.val + 17179869184 ≤ base.val) ⦄ := by
  unfold checker.layout
  have hal : checker.ADDR_LIMIT.val = 140737488355328 := by simp [checker.ADDR_LIMIT]
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hcs : checker.CODE_SIZE.val = 17179869184 := by simp [checker.CODE_SIZE]
  step*
  all_goals
    intro l hl
    simp at hl
    subst hl
    simp_all
    scalar_tac

/-- A layout from `layout` is a layout of the rules, placed as the proofs
assume. -/
theorem layout_spec (base guard code_base : U64) :
    checker.layout base guard code_base ⦃ o => ∀ l, o = some l →
      l.base = base ∧ l.guard = guard ∧ l.code_base = code_base ∧
      ∃ L : Sfi.Layout, LayoutRel l L ∧ Placed L ⦄ := by
  apply WP.spec_mono (layout_checks base guard code_base)
  intro o h l hl
  obtain ⟨hb, hg, hc, h8, hd, h0, h4, hcl, hap⟩ := h l hl
  refine ⟨hb, hg, hc, ?_⟩
  refine ⟨{ base := base.val, guard := guard.val, guardMin := h8, codeBase := code_base.val,
            codeAligned := h4 }, ?_, ?_⟩
  · exact ⟨by rw [hb], by rw [hg], by rw [hc], by rw [hc]; simp only [Sfi.codeSize]; omega⟩
  · exact ⟨⟨by simp only [Sfi.dataSize]; omega, by simp only [Sfi.codeSize]; omega, h0,
        by simp only [Sfi.dataSize, Sfi.codeSize]; omega⟩,
      by simp only [Sfi.dataSize]; omega, by simp only [Sfi.codeSize]; omega⟩

/-- `in_code` does not panic and says yes exactly for the addresses of the
bytes of the code cache. -/
theorem in_code_spec {l : checker.Layout} {L : Sfi.Layout} (hl : LayoutRel l L) (a : U64) :
    checker.in_code l a ⦃ b => (b = true ↔ SfiArm64.inCode L a.val) ⦄ := by
  unfold checker.in_code
  have hcs : checker.CODE_SIZE.val = 17179869184 := by simp [checker.CODE_SIZE]
  step*
  all_goals simp only [SfiArm64.inCode, hl.codeBase, Sfi.codeSize]
  · constructor
    · intro h
      have h2 : i.val < 17179869184 := by scalar_tac
      exact ⟨by scalar_tac, by scalar_tac⟩
    · intro h
      have h2 : i.val < 17179869184 := by scalar_tac
      scalar_tac
  · constructor
    · intro h; cases h
    · intro h; scalar_tac

/-- `may_install` does not panic and says yes exactly for the addresses of
the code cache at which the rules accept the word. -/
theorem may_install_spec {l : checker.Layout} {L : Sfi.Layout} (hl : LayoutRel l L)
    (a : U64) (w : U32) :
    checker.may_install l a w ⦃ b =>
      b = (decide (Sfi.validPc L a.val) && Sfi.acceptsWord L a.val w.bv) ⦄ := by
  unfold checker.may_install
  step with valid_pc_spec hl a as ⟨b, hb⟩
  split
  · step with accepts_word_spec hl a w as ⟨c, hc⟩
    simp_all
  · simp_all [WP.spec_ok]

end CheckerProof
