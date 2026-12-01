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

/-! ## Sandboxes that lie apart -/

/-- The bytes a sandbox takes: its region with the guard zone behind it,
and the nucleus's page with the code cache behind it. -/
def Foot (L : Sfi.Layout) (a : Nat) : Prop :=
  (L.base ≤ a ∧ a < L.base + Sfi.dataSize + L.guard) ∨
    (L.codeBase - 16384 ≤ a ∧ a < L.codeBase + Sfi.codeSize)

/-- Two sandboxes lie apart: no byte of the one is a byte of the other. -/
def Apart (A B : Sfi.Layout) : Prop := ∀ a, Foot A a → ¬ Foot B a

theorem Apart.symm {A B : Sfi.Layout} (h : Apart A B) : Apart B A :=
  fun a hb ha => h a ha hb

theorem foot_of_region {L : Sfi.Layout} {a : Nat} (h : Sfi.validAddr L a) : Foot L a :=
  Or.inl ⟨h.1, by have := h.2; omega⟩

theorem foot_of_code {L : Sfi.Layout} {a : Nat} (h : SfiArm64.inCode L a) : Foot L a :=
  Or.inr ⟨by have := h.1; omega, h.2⟩

/-- `bounded` does not panic. It says yes only of a layout whose region,
guard zone, nucleus's page and code cache lie below the limit. -/
theorem bounded_spec (l : checker.Layout) :
    checker.gate.bounded l ⦃ r => r = true →
      l.base.val + 4294967296 + l.guard.val ≤ 140737488355328 ∧ 16384 ≤ l.code_base.val ∧
      l.code_base.val + 17179869184 ≤ 140737488355328 ⦄ := by
  unfold checker.gate.bounded
  have hal : checker.ADDR_LIMIT.val = 140737488355328 := by simp [checker.ADDR_LIMIT]
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hcs : checker.CODE_SIZE.val = 17179869184 := by simp [checker.CODE_SIZE]
  have hps : checker.gate.PAGE_SIZE.val = 16384 := by simp [checker.gate.PAGE_SIZE]
  step*
  all_goals simp_all
  all_goals scalar_tac

/-- `disjoint` does not panic for two stretches that end within the address
space, and says yes only if they share no byte. -/
theorem disjoint_spec (x n y m : U64) (hx : x.val + n.val ≤ 140737488355328)
    (hy : y.val + m.val ≤ 140737488355328) :
    checker.gate.disjoint x n y m ⦃ r => r = true →
      x.val + n.val ≤ y.val ∨ y.val + m.val ≤ x.val ⦄ := by
  unfold checker.gate.disjoint
  step*

/-- Two sandboxes with the Rust layouts `a` and `b` lie apart. -/
def ApartR (a b : checker.Layout) : Prop :=
  ∀ A B : Sfi.Layout, LayoutRel a A → LayoutRel b B → Apart A B

theorem ApartR.symm {a b : checker.Layout} (h : ApartR a b) : ApartR b a :=
  fun B A hb ha => (h A B ha hb).symm

/-- `apart` does not panic, whatever the two layouts are. If it says yes,
the two sandboxes lie apart: no byte of the region, guard zone, nucleus's
page or code cache of the one is such a byte of the other. -/
theorem apart_total (a b : checker.Layout) :
    checker.gate.apart a b ⦃ r => r = true → ApartR a b ⦄ := by
  unfold checker.gate.apart
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hcs : checker.CODE_SIZE.val = 17179869184 := by simp [checker.CODE_SIZE]
  have hps : checker.gate.PAGE_SIZE.val = 16384 := by simp [checker.gate.PAGE_SIZE]
  step with bounded_spec a as ⟨b1, h1⟩
  split
  · rename_i hb1
    obtain ⟨a1, a2, a3⟩ := h1 hb1
    step with bounded_spec b as ⟨b2, h2⟩
    split
    · rename_i hb2
      obtain ⟨c1, c2, c3⟩ := h2 hb2
      step as ⟨an, han⟩
      step as ⟨bn, hbn⟩
      step as ⟨ac, hac⟩
      step as ⟨bc, hbc⟩
      step as ⟨cn, hcn⟩
      step with disjoint_spec a.base an b.base bn (by scalar_tac) (by scalar_tac) as ⟨d1, hd1⟩
      split
      · rename_i e1
        step with disjoint_spec a.base an bc cn (by scalar_tac) (by scalar_tac) as ⟨d2, hd2⟩
        split
        · rename_i e2
          step with disjoint_spec ac cn b.base bn (by scalar_tac) (by scalar_tac) as ⟨d3, hd3⟩
          split
          · rename_i e3
            apply WP.spec_mono (disjoint_spec ac cn bc cn (by scalar_tac) (by scalar_tac))
            intro d4 hd4 e4
            have q1 := hd1 e1
            have q2 := hd2 e2
            have q3 := hd3 e3
            have q4 := hd4 e4
            intro A B ha hb x hx hy
            simp only [Foot, Sfi.dataSize, Sfi.codeSize, ha.base, ha.guard, ha.codeBase,
              hb.base, hb.guard, hb.codeBase] at hx hy
            scalar_tac
          · simp
        · simp
      · simp
    · simp
  · simp

/-- `apart` does not panic. If it says yes, the two sandboxes lie apart. -/
theorem apart_spec {a b : checker.Layout} {A B : Sfi.Layout} (ha : LayoutRel a A)
    (hb : LayoutRel b B) : checker.gate.apart a b ⦃ r => r = true → Apart A B ⦄ :=
  WP.spec_mono (apart_total a b) fun _ h e => h e A B ha hb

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
