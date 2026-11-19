/-
  The nucleus's page in memory: what writing its words leaves there.

  The memory setup (`Gate::setup` in `checker/src/gate.rs`) writes the
  words of the page one after the other, then the handler's address over
  the two words kept free for it. `pageMem_of_write` says what memory holds
  after that, and `PageMem.page` that this is the page the proofs about the
  entry code, the way out, the prologue and the start code assume
  (`PageAt`).
-/
import SfiArm64.Exit

open Sfi

namespace SfiArm64

open Arm64 (State Memory Perm Program)

/-! ## Writing a list of words -/

/-- Write the words one after the other, from `a` on. -/
def writeWords (m : Memory) (a : BitVec 64) : List (BitVec 32) → Memory
  | [] => m
  | w :: ws => writeWords (m.write32 a w) (a + 4#64) ws

theorem perm_writeWords (m : Memory) (a : BitVec 64) (ws : List (BitVec 32)) (b : BitVec 64) :
    (writeWords m a ws).perm b = m.perm b := by
  induction ws generalizing m a with
  | nil => rfl
  | cons w ws ih => rw [writeWords, ih, perm_write32]

theorem isLazyFree_write32 (m : Memory) (a b : BitVec 64) (w : BitVec 32)
    (h : m.isLazyFree a = false) : (m.write32 b w).isLazyFree a = false := by
  simp only [Memory.write32]
  exact isLazyFree_write8 _ _ _ _ (isLazyFree_write8 _ _ _ _ (isLazyFree_write8 _ _ _ _
    (isLazyFree_write8 _ _ _ _ h)))

theorem isLazyFree_writeWords (m : Memory) (a : BitVec 64) (ws : List (BitVec 32)) (b : BitVec 64)
    (h : m.isLazyFree b = false) : (writeWords m a ws).isLazyFree b = false := by
  induction ws generalizing m a with
  | nil => exact h
  | cons w ws ih => rw [writeWords]; exact ih _ _ (isLazyFree_write32 _ _ _ _ h)

/-- Writing words changes only their bytes. -/
theorem cells_writeWords (m : Memory) (a : BitVec 64) (ws : List (BitVec 32)) (b : BitVec 64)
    (h : ∀ i, i < 4 * ws.length → b ≠ a + BitVec.ofNat 64 i) :
    (writeWords m a ws).cells b = m.cells b := by
  induction ws generalizing m a with
  | nil => rfl
  | cons w ws ih =>
    rw [writeWords, ih, cells_write32]
    · intro i hi
      exact h i (by simp only [List.length_cons]; omega)
    · intro i hi
      rw [add_ofNat_add a 4 i]
      exact h (4 + i) (by simp only [List.length_cons]; omega)

/-- Reading back word `k` of the words that were written. -/
theorem read32_writeWords (m : Memory) (a : BitVec 64) (ws : List (BitVec 32))
    (hfit : a.toNat + 4 * ws.length ≤ 2 ^ 64) (k : Nat) (hk : k < ws.length) :
    (writeWords m a ws).read32 (a + BitVec.ofNat 64 (4 * k)) = ws[k] := by
  induction ws generalizing m a k with
  | nil => cases hk
  | cons w ws ih =>
    simp only [List.length_cons] at hfit hk
    rw [writeWords]
    cases k with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
      refine Eq.trans ?_ (read32_write32 m a w)
      refine read32_congr fun i hi => cells_writeWords _ _ _ _ fun j hj => ?_
      rw [add_ofNat_add a 4 j]
      exact block_ne (n := 4 * (ws.length + 1)) hfit (by omega) (by omega) (by omega)
    | succ k =>
      have e : a + BitVec.ofNat 64 (4 * (k + 1)) = a + 4#64 + BitVec.ofNat 64 (4 * k) := by
        rw [add_ofNat_add a 4 (4 * k)]; congr 2; omega
      rw [e, List.getElem_cons_succ]
      apply ih
      · have : (a + 4#64).toNat = a.toNat + 4 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        omega

/-! ## The page -/

/-- The nucleus's page in memory at `E`, as words: the entry code, the way
out, the handler's address `Hd`, the prologue and the start code, on memory
that can be executed and not written. -/
structure PageMem (E Hd : BitVec 64) (m : Memory) : Prop where
  aligned : E.toNat % 4 = 0
  fits : E.toNat + 180 ≤ 2 ^ 64
  entry : ∀ k (hk : k < entryCode.length), m.read32 (E + BitVec.ofNat 64 (4 * k)) = entryCode[k]
  exit : ∀ k (hk : k < exitCode.length),
    m.read32 (E + BitVec.ofNat 64 (40 + 4 * k)) = exitCode[k]
  handler : m.read64 (E + 96#64) = Hd
  prologue : ∀ k (hk : k < prologueCode.length),
    m.read32 (E + BitVec.ofNat 64 (104 + 4 * k)) = prologueCode[k]
  start : ∀ k (hk : k < startCode.length),
    m.read32 (E + BitVec.ofNat 64 (148 + 4 * k)) = startCode[k]
  perm : ∀ i, i < 180 → m.perm (E + BitVec.ofNat 64 i) = some Perm.rx
  noLazy : ∀ i, i < 180 → m.isLazyFree (E + BitVec.ofNat 64 i) = false

/-- A piece of the page is code as the proofs about it assume. -/
theorem PageMem.code {E Hd : BitVec 64} {m : Memory} (h : PageMem E Hd m) {prog : Program}
    (hn : ∀ a, prog.externAt? a = none) (ws : List (BitVec 32)) (x : Nat) (hx4 : x % 4 = 0)
    (hx0 : x < 180) (hx : x + 4 * ws.length ≤ 180)
    (hw : ∀ k (hk : k < ws.length), m.read32 (E + BitVec.ofNat 64 (x + 4 * k)) = ws[k]) :
    Code prog ws (E + BitVec.ofNat 64 x) m := by
  have hal := h.aligned
  have hfit := h.fits
  have hE : (E + BitVec.ofNat 64 x).toNat = E.toNat + x := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨by omega, by omega, fun k hk => ?_, fun i hi => ?_, fun _ _ => hn _⟩
  · rw [add_ofNat_add]; exact hw k hk
  · rw [add_ofNat_add, h.perm _ (by omega)]; rfl

/-- The page in memory is the page of the proofs. -/
theorem PageMem.page {E Hd : BitVec 64} {m : Memory} (h : PageMem E Hd m) {prog : Program}
    (hn : ∀ a, prog.externAt? a = none) : PageAt prog E Hd m := by
  have c0 := h.code hn entryCode 0 (by decide) (by decide) (by decide) (fun k hk => by
    rw [Nat.zero_add]; exact h.entry k hk)
  rw [show E + BitVec.ofNat 64 0 = E by simp] at c0
  refine ⟨⟨c0, by have := h.fits; omega, fun i hi => h.perm _ (by omega),
    fun i hi => h.noLazy _ (by omega), h.handler⟩,
    h.code hn exitCode 40 (by decide) (by decide) (by decide) h.exit,
    h.code hn prologueCode 104 (by decide) (by decide) (by decide) h.prologue,
    h.code hn startCode 148 (by decide) (by decide) (by decide) h.start⟩

/-- The same bytes and permissions at its 180 bytes: the same page. -/
theorem PageMem.congr {E Hd : BitVec 64} {m m' : Memory} (h : PageMem E Hd m)
    (hcells : ∀ i, i < 180 →
      m'.cells (E + BitVec.ofNat 64 i) = m.cells (E + BitVec.ofNat 64 i)) :
    PageMem E Hd m' := by
  have r32 : ∀ x, x + 4 ≤ 180 →
      m'.read32 (E + BitVec.ofNat 64 x) = m.read32 (E + BitVec.ofNat 64 x) := fun x hx =>
    read32_congr fun i hi => by rw [add_ofNat_add]; exact hcells _ (by omega)
  refine ⟨h.aligned, h.fits, fun k hk => ?_, fun k hk => ?_, ?_, fun k hk => ?_, fun k hk => ?_,
    fun i hi => by rw [perm_of_cells (hcells i hi)]; exact h.perm i hi, fun i hi => ?_⟩
  · rw [r32 _ (by simp [entryCode] at hk; omega)]; exact h.entry k hk
  · rw [r32 _ (by simp [exitCode] at hk; omega)]; exact h.exit k hk
  · rw [← h.handler]
    refine read64_congr fun i hi => ?_
    rw [add_ofNat_add E 96 i]; exact hcells _ (by omega)
  · rw [r32 _ (by simp [prologueCode] at hk; omega)]; exact h.prologue k hk
  · rw [r32 _ (by simp [startCode] at hk; omega)]; exact h.start k hk
  · have := h.noLazy i hi
    unfold Memory.isLazyFree at *
    rwa [hcells i hi]

/-- The pieces of the page's words. -/
theorem pageWords_entry : ∀ k (hk : k < 10), pageWords[k]'(Nat.lt_trans hk (by decide)) =
    entryCode[k] := by decide

theorem pageWords_exit : ∀ k (hk : k < 13),
    pageWords[10 + k]'(by have : pageWords.length = 45 := rfl; omega) = exitCode[k] := by decide

theorem pageWords_prologue : ∀ k (hk : k < 11),
    pageWords[26 + k]'(by have : pageWords.length = 45 := rfl; omega) = prologueCode[k] := by
  decide

theorem pageWords_start : ∀ k (hk : k < 8),
    pageWords[37 + k]'(by have : pageWords.length = 45 := rfl; omega) = startCode[k] := by decide

/-- What the memory setup leaves on the page: the words of the page
written from `E` on, then the handler's address `Hd` written at byte 96. The
memory was executable and not writable before, and writing does not change
that. -/
theorem pageMem_of_write {m0 : Memory} {E : BitVec 64} (Hd : BitVec 64) (hal : E.toNat % 4 = 0)
    (hfit : E.toNat + 180 ≤ 2 ^ 64)
    (hperm : ∀ i, i < 180 → m0.perm (E + BitVec.ofNat 64 i) = some Perm.rx)
    (hnl : ∀ i, i < 180 → m0.isLazyFree (E + BitVec.ofNat 64 i) = false) :
    PageMem E Hd ((writeWords m0 E pageWords).write64 (E + 96#64) Hd) := by
  have hlen : pageWords.length = 45 := rfl
  -- a word that the handler's address does not cover is the word written
  have rd : ∀ j (hj : j < 45), 4 * j + 4 ≤ 96 ∨ 104 ≤ 4 * j →
      ((writeWords m0 E pageWords).write64 (E + 96#64) Hd).read32 (E + BitVec.ofNat 64 (4 * j)) =
        pageWords[j] := by
    intro j hj hd
    refine Eq.trans ?_
      (read32_writeWords m0 E pageWords (by rw [hlen]; omega) j (by rw [hlen]; exact hj))
    refine read32_congr fun i hi => cells_write64 _ _ _ _ fun k hk => ?_
    rw [add_ofNat_add, add_ofNat_add E 96 k]
    exact block_ne hfit (by omega) (by omega) (by omega)
  refine ⟨hal, hfit, fun k hk => ?_, fun k hk => ?_, read64_write64 _ _ _, fun k hk => ?_,
    fun k hk => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have hk' : k < 10 := hk
    exact (rd k (by omega) (by omega)).trans (pageWords_entry k hk')
  · have hk' : k < 13 := hk
    rw [show 40 + 4 * k = 4 * (10 + k) by omega]
    exact (rd (10 + k) (by omega) (by omega)).trans (pageWords_exit k hk')
  · have hk' : k < 11 := hk
    rw [show 104 + 4 * k = 4 * (26 + k) by omega]
    exact (rd (26 + k) (by omega) (by omega)).trans (pageWords_prologue k hk')
  · have hk' : k < 8 := hk
    rw [show 148 + 4 * k = 4 * (37 + k) by omega]
    exact (rd (37 + k) (by omega) (by omega)).trans (pageWords_start k hk')
  · rw [perm_write64, perm_writeWords]; exact hperm i hi
  · exact isLazyFree_write64 _ _ _ _ (isLazyFree_writeWords _ _ _ _ (hnl i hi))

/-! ## The memory of a sandbox after its setup -/

/-- What the memory setup leaves, for a layout `L`, with the nucleus's page
16384 bytes before the code cache.

* The page and the code cache lie apart from the tenant's region and its
  guard zone.
* Memory has the layout's permissions.
* The code cache is empty apart from the entry slot.
* The page holds the nucleus's code, with the handler's address `Hd`. -/
structure Ready (L : Layout) (Hd : BitVec 64) (m : Memory) : Prop where
  fits : Fits L
  below : 16384 ≤ L.codeBase
  pageOut : L.base + dataSize + L.guard ≤ L.codeBase - 16384 ∨ L.codeBase + codeSize ≤ L.base
  mem : MemOk L m
  zero : ∀ a : BitVec 64, validPc L a.toNat → a.toNat ≠ L.codeBase → m.read32 a = 0#32
  slot : m.read32 (BitVec.ofNat 64 L.codeBase) = slotWord
  page : PageMem (BitVec.ofNat 64 (L.codeBase - 16384)) Hd m

theorem toNat_add_ofNat (B : BitVec 64) (i : Nat) (h : B.toNat + i < 2 ^ 64) :
    (B + BitVec.ofNat 64 i).toNat = B.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem read32_zero {m : Memory} {a : BitVec 64}
    (h : ∀ i, i < 4 → m.read8 (a + BitVec.ofNat 64 i) = 0#8) : m.read32 a = 0#32 := by
  simp only [Memory.read32]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  rfl

/-- The memory setup, on the machine's memory. `m1` is memory after the
region with its guard zone was reserved: nothing there can be accessed.
`m2` is memory after the code memory was reserved at `page`: it is zero,
executable and not writable, and nothing else has changed. The words of the
nucleus's page are written at `page`, the handler's address `Hd` over bytes
96 to 103 of it, and the entry slot at the start of the code cache. If the
code cache starts 16384 bytes behind `page`, and the page lies apart from
the region and its guard zone, the result is `Ready`. -/
theorem ready_of_setup {L : Layout} (hL : Fits L) {page : Nat} (hcode : page + 16384 = L.codeBase)
    (hapart : L.base + dataSize + L.guard ≤ page ∨ L.codeBase + codeSize ≤ L.base)
    {m1 m2 : Memory} (Hd : BitVec 64)
    (hregion : ∀ x : BitVec 64, L.base ≤ x.toNat → x.toNat < L.base + (dataSize + L.guard) →
      (m1.perm x).r = false ∧ (m1.perm x).w = false ∧ (m1.perm x).x = false)
    (hcodeM : ∀ x : BitVec 64, page ≤ x.toNat → x.toNat < page + (16384 + codeSize) →
      m2.perm x = some Perm.rx ∧ m2.isLazyFree x = false ∧ m2.read8 x = 0#8)
    (hrest : ∀ x : BitVec 64, ¬ (page ≤ x.toNat ∧ x.toNat < page + (16384 + codeSize)) →
      m2.cells x = m1.cells x) :
    Ready L Hd (((writeWords m2 (BitVec.ofNat 64 page) pageWords).write64
      (BitVec.ofNat 64 page + 96#64) Hd).write32 (BitVec.ofNat 64 L.codeBase) slotWord) := by
  have hc := hL.code
  have hal := L.codeAligned
  simp only [codeSize, dataSize] at *
  have hE : (BitVec.ofNat 64 page).toNat = page := by rw [BitVec.toNat_ofNat]; omega
  have hS : (BitVec.ofNat 64 L.codeBase).toNat = L.codeBase := by rw [BitVec.toNat_ofNat]; omega
  have hEi : ∀ i, i < 16384 → (BitVec.ofNat 64 page + BitVec.ofNat 64 i).toNat = page + i :=
    fun i hi => by rw [toNat_add_ofNat _ _ (by omega), hE]
  have hSi : ∀ i, i < 4 →
      (BitVec.ofNat 64 L.codeBase + BitVec.ofNat 64 i).toNat = L.codeBase + i :=
    fun i hi => by rw [toNat_add_ofNat _ _ (by omega), hS]
  -- the three writes keep permissions
  have hperm : ∀ a, (((writeWords m2 (BitVec.ofNat 64 page) pageWords).write64
      (BitVec.ofNat 64 page + 96#64) Hd).write32 (BitVec.ofNat 64 L.codeBase) slotWord).perm a =
      m2.perm a := fun a => by rw [perm_write32, perm_write64, perm_writeWords]
  -- a byte that is not on the page is not changed by writing the page
  have off : ∀ b : BitVec 64, ¬ (page ≤ b.toNat ∧ b.toNat < page + 180) →
      ((writeWords m2 (BitVec.ofNat 64 page) pageWords).write64
        (BitVec.ofNat 64 page + 96#64) Hd).cells b = m2.cells b := by
    intro b hb
    rw [cells_write64, cells_writeWords]
    · intro i hi heq
      have := congrArg BitVec.toNat heq
      rw [hEi i (by simp [pageWords, entryCode, exitCode, prologueCode, startCode] at hi; omega)]
        at this
      simp [pageWords, entryCode, exitCode, prologueCode, startCode] at hi
      omega
    · intro i hi heq
      have := congrArg BitVec.toNat heq
      rw [add_ofNat_add _ 96 i, hEi (96 + i) (by omega)] at this
      omega
  have hpage : PageMem (BitVec.ofNat 64 page) Hd ((writeWords m2 (BitVec.ofNat 64 page)
      pageWords).write64 (BitVec.ofNat 64 page + 96#64) Hd) :=
    pageMem_of_write Hd (by rw [hE]; omega) (by rw [hE]; omega)
      (fun i hi => (hcodeM _ (by rw [hEi i (by omega)]; omega)
        (by rw [hEi i (by omega)]; omega)).1)
      (fun i hi => (hcodeM _ (by rw [hEi i (by omega)]; omega)
        (by rw [hEi i (by omega)]; omega)).2.1)
  have hds : dataSize = 4294967296 := rfl
  have hcs : codeSize = 17179869184 := rfl
  refine ⟨hL, by omega, by omega, ⟨fun a ha => ?_, fun a ha => ?_⟩, fun a ha hne => ?_, ?_, ?_⟩
  · -- the guard zone
    simp only [inGuardZone, dataSize] at ha
    rw [hperm, perm_of_cells (hrest a (by omega))]
    exact hregion a (by omega) (by omega)
  · -- the code cache
    simp only [inCode, codeSize] at ha
    rw [hperm]
    exact (hcodeM a (by omega) (by omega)).1
  · -- the code cache is empty
    obtain ⟨v1, v2, v3⟩ := ha
    simp only [codeSize] at v2
    have hai : ∀ i, i < 4 → (a + BitVec.ofNat 64 i).toNat = a.toNat + i :=
      fun i hi => toNat_add_ofNat _ _ (by omega)
    have e1 : ((((writeWords m2 (BitVec.ofNat 64 page) pageWords).write64
        (BitVec.ofNat 64 page + 96#64) Hd).write32 (BitVec.ofNat 64 L.codeBase) slotWord)).read32 a
        = m2.read32 a := by
      refine read32_congr fun i hi => ?_
      rw [cells_write32, off]
      · rw [hai i hi]; omega
      · intro k hk heq
        have := congrArg BitVec.toNat heq
        rw [hai i hi, hSi k hk] at this
        omega
    rw [e1]
    exact read32_zero fun i hi => (hcodeM _ (by rw [hai i hi]; omega)
      (by rw [hai i hi]; omega)).2.2
  · exact read32_write32 _ _ _
  · rw [show L.codeBase - 16384 = page by omega]
    refine hpage.congr fun i hi => cells_write32 _ _ _ _ fun k hk heq => ?_
    have := congrArg BitVec.toNat heq
    rw [hEi i (by omega), hSi k hk] at this
    omega

/-- The nucleus's page lies outside the code cache and the tenant's
region. -/
theorem Ready.outside {L : Layout} {Hd : BitVec 64} {m : Memory} (h : Ready L Hd m) :
    ∀ i, i < 180 →
      ¬ inCode L (BitVec.ofNat 64 (L.codeBase - 16384) + BitVec.ofNat 64 i).toNat ∧
      ¬ validAddr L (BitVec.ofNat 64 (L.codeBase - 16384) + BitVec.ofNat 64 i).toNat := by
  intro i hi
  have hc := h.fits.code
  have hb := h.below
  have ho := h.pageOut
  have hds : dataSize = 4294967296 := rfl
  have hcs : codeSize = 17179869184 := rfl
  have : (BitVec.ofNat 64 (L.codeBase - 16384) + BitVec.ofNat 64 i).toNat =
      L.codeBase - 16384 + i := by
    rw [toNat_add_ofNat _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
  rw [this]
  simp only [inCode, validAddr]
  omega

/-- After the setup the code cache holds only what may be there, for a
program in which the entry slot is an entry point of the nucleus. -/
theorem Ready.codeOk {L : Layout} {Hd : BitVec 64} {m : Memory} (h : Ready L Hd m)
    {progS : Program}
    (hS : ∀ a : BitVec 64, progS.externAt? a = none → a.toNat ≠ L.codeBase) :
    CodeOk progS L m :=
  fun a ha hx => Or.inr (h.zero a ha (hS a hx))

/-- After the setup the entry slot is in place. -/
theorem Ready.slotAt {L : Layout} {Hd : BitVec 64} {m : Memory} (h : Ready L Hd m)
    {prog : Program} (hn : ∀ a, prog.externAt? a = none) :
    SlotAt prog (BitVec.ofNat 64 L.codeBase) m := by
  have hc := h.fits.code
  simp only [codeSize] at hc
  have hS : (BitVec.ofNat 64 L.codeBase).toNat = L.codeBase := by rw [BitVec.toNat_ofNat]; omega
  refine ⟨by rw [hS]; exact L.codeAligned, h.slot, ?_, hn _⟩
  refine (allPerm_iff m _ _ 4).mpr fun k hk => ?_
  rw [h.mem.code _ (by
    rw [toNat_add_ofNat _ _ (by omega), hS]; simp only [inCode, codeSize]; omega)]
  rfl

end SfiArm64
