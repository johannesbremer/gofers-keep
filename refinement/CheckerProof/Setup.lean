/-
  The memory setup (`Gate::setup` in `checker/src/gate.rs`), proven against
  the machine's memory.

  `setup` reserves the tenant's region and the code cache through the host
  layer, checks where the host put them, writes the nucleus's page of
  machine code from the constant `PAGE`, the handler's address, and the
  entry slot. `setup_spec` says that the gate it returns has a layout of the
  rules, and that memory is then as `SfiArm64.Ready` says: the layout's
  permissions, an empty code cache with the entry slot at its start, and
  the nucleus's page with the code the machine-code proofs are about.

  `page_words` is the link between the Rust constant and those proofs: the
  45 words of `PAGE` are the words of `SfiArm64.pageWords`.

  Assumed: what the host layer's calls do (`SetupOk`).
-/
import CheckerProof.Gate
import SfiArm64.Setup

open Aeneas Aeneas.Std Result

set_option maxRecDepth 4096

namespace CheckerProof

open Arm64 (State Memory Program Perm)
open SfiArm64 (Fits MemOk CodeOk Ready writeWords pageWords slotWord)
open checker.gate (Gate Host)

/-- The words of the Rust constant `PAGE` are the words the machine-code
proofs are about. -/
theorem page_words : checker.gate.PAGE.val.map (·.bv) = pageWords := by
  simp [checker.gate.PAGE]
  rfl

/-- The Rust constant `SLOT` is the entry slot of the machine-code proofs. -/
theorem slot_word : checker.gate.SLOT.bv = slotWord := by
  simp [checker.gate.SLOT]
  rfl

/-! ## The host layer during setup -/

/-- What the proofs assume of the host layer's calls during setup. `mem`
says which memory a state of the host layer stands for.

* `reserve_region` gives address space that cannot be read, written or
  executed, and changes no other memory.
* `reserve_code` gives memory that is zero, can be executed and cannot be
  written, and changes no other memory.
* `write_page`, `write_addr` and `write_code` write what they are given
  into memory that can be executed, and nothing else.
* `account` hands out the tenant's account of memory and changes no
  memory, whatever account it gets back; `over` does not fail. -/
structure SetupOk {H : Type} (inst : Host H) (mem : H → Memory) : Prop where
  reserve_region : ∀ h (n : U64), ∃ o h', inst.reserve_region h n = ok (o, h') ∧
    ∀ a : U64, o = some a →
      (∀ x : BitVec 64, a.val ≤ x.toNat → x.toNat < a.val + n.val →
        ((mem h').perm x).r = false ∧ ((mem h').perm x).w = false ∧
          ((mem h').perm x).x = false) ∧
      (∀ x : BitVec 64, ¬ (a.val ≤ x.toNat ∧ x.toNat < a.val + n.val) →
        (mem h').cells x = (mem h).cells x)
  reserve_code : ∀ h (n : U64), ∃ o h', inst.reserve_code h n = ok (o, h') ∧
    ∀ a : U64, o = some a →
      (∀ x : BitVec 64, a.val ≤ x.toNat → x.toNat < a.val + n.val →
        (mem h').perm x = some Perm.rx ∧ (mem h').isLazyFree x = false ∧
          (mem h').read8 x = 0#8) ∧
      (∀ x : BitVec 64, ¬ (a.val ≤ x.toNat ∧ x.toNat < a.val + n.val) →
        (mem h').cells x = (mem h).cells x)
  write_page : ∀ h (a : U64) (ws : Array U32 45#usize),
    (∀ i, i < 180 → (mem h).perm (a.bv + BitVec.ofNat 64 i) = some Perm.rx) →
    ∃ h', inst.write_page h a ws = ok h' ∧ mem h' = writeWords (mem h) a.bv (ws.val.map (·.bv))
  write_addr : ∀ h (a v : U64),
    (∀ i, i < 8 → (mem h).perm (a.bv + BitVec.ofNat 64 i) = some Perm.rx) →
    ∃ h', inst.write_addr h a v = ok h' ∧ mem h' = (mem h).write64 a.bv v.bv
  write_code : ∀ h (a : U64) (w : U32),
    (∀ i, i < 4 → (mem h).perm (a.bv + BitVec.ofNat 64 i) = some Perm.rx) →
    ∃ h', inst.write_code h a w = ok h' ∧ mem h' = (mem h).write32 a.bv w.bv
  account : ∀ h, ∃ a back, inst.account h = ok (a, back) ∧ ∀ a', mem (back a') = mem h
  over : ∀ h, ∃ h', inst.over h = ok h'

/-! ## Where the host put the memory -/

/-- `placed` does not panic. A layout it gives has the region at `base` and
the code cache 16384 bytes behind `page`, is a layout of the rules placed as
the proofs assume, and has the nucleus's page apart from the region and its
guard zone. -/
theorem placed_spec (base page : U64) :
    checker.gate.placed base page ⦃ o => ∀ l, o = some l →
      ∃ L : Sfi.Layout, LayoutRel l L ∧ Placed L ∧ L.base = base.val ∧ L.guard = 65536 ∧
        page.val + 16384 = L.codeBase ∧
        (L.base + Sfi.dataSize + L.guard ≤ page.val ∨ L.codeBase + Sfi.codeSize ≤ L.base) ⦄ := by
  unfold checker.gate.placed
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hcs : checker.CODE_SIZE.val = 17179869184 := by simp [checker.CODE_SIZE]
  have hps : checker.gate.PAGE_SIZE.val = 16384 := by simp [checker.gate.PAGE_SIZE]
  have hgd : checker.gate.GUARD.val = 65536 := by simp [checker.gate.GUARD]
  have hrmax : U64.rMax = 18446744073709551615 := rfl
  have hmax : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  step*
  step with layout_spec base checker.gate.GUARD code_base as ⟨o, ho⟩
  cases o with
  | none => simp
  | some l =>
    obtain ⟨hb, hg, hc, L, hl, hp⟩ := ho l rfl
    have hlim := hp.dataLimit
    have hclim := hp.codeLimit
    simp only [Sfi.dataSize, Sfi.codeSize, hl.base, hl.guard, hl.codeBase, hb, hg, hc] at hlim hclim
    have fin : ∀ (hap : ↑base + 4294967296 + 65536 ≤ page.val ∨
        code_base.val + 17179869184 ≤ base.val) (l' : checker.Layout), some l = some l' →
        ∃ L : Sfi.Layout, LayoutRel l' L ∧ Placed L ∧ L.base = base.val ∧ L.guard = 65536 ∧
          page.val + 16384 = L.codeBase ∧
          (L.base + Sfi.dataSize + L.guard ≤ page.val ∨ L.codeBase + Sfi.codeSize ≤ L.base) := by
      intro hap l' hl'
      cases hl'
      refine ⟨L, hl, hp, by rw [hl.base, hb], by rw [hl.guard, hg, hgd], ?_, ?_⟩
      · rw [hl.codeBase, hc]; scalar_tac
      · simp only [Sfi.dataSize, Sfi.codeSize, hl.base, hl.guard, hl.codeBase, hb, hg, hc, hgd]
        exact hap
    simp only []
    step*

/-! ## The setup -/

theorem SetupOk.region_spec {H : Type} {inst : Host H} {mem : H → Memory}
    (hs : SetupOk inst mem) (h : H) (n : U64) :
    inst.reserve_region h n ⦃ o h' => inst.reserve_region h n = ok (o, h') ∧ ∀ a : U64, o = some a →
      (∀ x : BitVec 64, a.val ≤ x.toNat → x.toNat < a.val + n.val →
        ((mem h').perm x).r = false ∧ ((mem h').perm x).w = false ∧
          ((mem h').perm x).x = false) ∧
      (∀ x : BitVec 64, ¬ (a.val ≤ x.toNat ∧ x.toNat < a.val + n.val) →
        (mem h').cells x = (mem h).cells x) ⦄ := by
  obtain ⟨o, h', e, p⟩ := hs.reserve_region h n
  rw [e]
  simp only [WP.spec_ok, WP.uncurry'_pair]
  exact ⟨trivial, p⟩

theorem SetupOk.code_spec {H : Type} {inst : Host H} {mem : H → Memory}
    (hs : SetupOk inst mem) (h : H) (n : U64) :
    inst.reserve_code h n ⦃ o h' => inst.reserve_code h n = ok (o, h') ∧ ∀ a : U64, o = some a →
      (∀ x : BitVec 64, a.val ≤ x.toNat → x.toNat < a.val + n.val →
        (mem h').perm x = some Perm.rx ∧ (mem h').isLazyFree x = false ∧
          (mem h').read8 x = 0#8) ∧
      (∀ x : BitVec 64, ¬ (a.val ≤ x.toNat ∧ x.toNat < a.val + n.val) →
        (mem h').cells x = (mem h).cells x) ⦄ := by
  obtain ⟨o, h', e, p⟩ := hs.reserve_code h n
  rw [e]
  simp only [WP.spec_ok, WP.uncurry'_pair]
  exact ⟨trivial, p⟩

theorem SetupOk.page_spec {H : Type} {inst : Host H} {mem : H → Memory}
    (hs : SetupOk inst mem) (h : H) (a : U64) (ws : Array U32 45#usize)
    (hx : ∀ i, i < 180 → (mem h).perm (a.bv + BitVec.ofNat 64 i) = some Perm.rx) :
    inst.write_page h a ws ⦃ h' => inst.write_page h a ws = ok h' ∧
      mem h' = writeWords (mem h) a.bv (ws.val.map (·.bv)) ⦄ := by
  obtain ⟨h', e, p⟩ := hs.write_page h a ws hx
  rw [e]
  simp only [WP.spec_ok]
  exact ⟨trivial, p⟩

theorem SetupOk.addr_spec {H : Type} {inst : Host H} {mem : H → Memory}
    (hs : SetupOk inst mem) (h : H) (a v : U64)
    (hx : ∀ i, i < 8 → (mem h).perm (a.bv + BitVec.ofNat 64 i) = some Perm.rx) :
    inst.write_addr h a v ⦃ h' => inst.write_addr h a v = ok h' ∧
      mem h' = (mem h).write64 a.bv v.bv ⦄ := by
  obtain ⟨h', e, p⟩ := hs.write_addr h a v hx
  rw [e]
  simp only [WP.spec_ok]
  exact ⟨trivial, p⟩

theorem SetupOk.word_spec {H : Type} {inst : Host H} {mem : H → Memory}
    (hs : SetupOk inst mem) (h : H) (a : U64) (w : U32)
    (hx : ∀ i, i < 4 → (mem h).perm (a.bv + BitVec.ofNat 64 i) = some Perm.rx) :
    inst.write_code h a w ⦃ h' => inst.write_code h a w = ok h' ∧
      mem h' = (mem h).write32 a.bv w.bv ⦄ := by
  obtain ⟨h', e, p⟩ := hs.write_code h a w hx
  rw [e]
  simp only [WP.spec_ok]
  exact ⟨trivial, p⟩

theorem SetupOk.account_spec {H : Type} {inst : Host H} {mem : H → Memory}
    (hs : SetupOk inst mem) (h : H) :
    inst.account h ⦃ a back => inst.account h = ok (a, back) ∧ ∀ a', mem (back a') = mem h ⦄ := by
  obtain ⟨a, back, e, p⟩ := hs.account h
  rw [e]
  simp only [WP.spec_ok, WP.uncurry'_pair]
  exact ⟨trivial, p⟩

theorem SetupOk.over_spec {H : Type} {inst : Host H} {mem : H → Memory}
    (hs : SetupOk inst mem) (h : H) :
    inst.over h ⦃ _ => True ⦄ := by
  obtain ⟨h', e⟩ := hs.over h
  rw [e]
  simp only [WP.spec_ok]

theorem u64_bv (x : U64) : x.bv = BitVec.ofNat 64 x.val := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- `setup` does not panic. A gate it gives has a layout of the rules,
placed as the proofs assume, and memory is as `Ready` says: the layout's
permissions, an empty code cache with the entry slot at its start, and the
nucleus's page of machine code with the handler's address. And no byte
has changed that is not one of the new sandbox (`Foot`): setting up a
sandbox leaves the memory of every other sandbox as it was.

Of the count of memory: the gate has counted two pages of code memory, the
nucleus's page and the first page of the code cache, and none of the
region's pages is the tenant's own. On the account the limit and the
marks are as they were, the limit is not passed, and exactly those two
pages were taken.

Of the other sandboxes of the tenant: the new sandbox lies apart from
every sandbox that the account had noted, and the account has noted the
new one behind them. `setup` has asked the Rust `apart` for each
(`place_spec`); nobody else has to. -/
theorem setup_spec {H : Type} {inst : Host H} {mem : H → Memory} (hs : SetupOk inst mem)
    (h0 : H) (handler : U64) :
    Gate.setup inst h0 handler ⦃ o => ∀ g, o = some g →
      (∃ L, LayoutRel g.layout L ∧ Placed L ∧ Ready L handler.bv (mem g.host) ∧
        ∀ x : BitVec 64, ¬ Foot L x.toNat → (mem g.host).cells x = (mem h0).cells x) ∧
      g.code.val = 2 ∧ g.own.val = List.replicate checker.gate.PAGES.val 0#u8 ∧
      ∀ acct, AccountKept inst acct →
        (acct g.host).limit = (acct h0).limit ∧ (acct g.host).marks = (acct h0).marks ∧
        InLimit (acct g.host) ∧ (acct g.host).used.val = (acct h0).used.val + 2 ∧
        (acct g.host).places.val = (acct h0).places.val ++ [g.layout] ∧
        ∀ l0 ∈ (acct h0).places.val, ApartR l0 g.layout ⦄ := by
  unfold Gate.setup
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hcs : checker.CODE_SIZE.val = 17179869184 := by simp [checker.CODE_SIZE]
  have hps : checker.gate.PAGE_SIZE.val = 16384 := by simp [checker.gate.PAGE_SIZE]
  have hgd : checker.gate.GUARD.val = 65536 := by simp [checker.gate.GUARD]
  have hho : checker.gate.HANDLER_OFFSET.val = 96 := by simp [checker.gate.HANDLER_OFFSET]
  step as ⟨i, hi⟩
  step with hs.region_spec h0 i as ⟨o, h1, q1, p1⟩
  cases o with
  | none => (simp only [WP.spec_ok]; intro g hg; cases hg)
  | some base =>
    simp only []
    step as ⟨i1, hi1⟩
    step with hs.code_spec h1 i1 as ⟨o1, h2, q2, p2⟩
    cases o1 with
    | none => (simp only [WP.spec_ok]; intro g hg; cases hg)
    | some page =>
      simp only []
      step with placed_spec base page as ⟨o2, ho2⟩
      cases o2 with
      | none => (simp only [WP.spec_ok]; intro g hg; cases hg)
      | some l =>
        simp only []
        obtain ⟨L, hl, hp, hLb, hLg, hLc, hap⟩ := ho2 l rfl
        obtain ⟨pc, pr⟩ := p2 page rfl
        have hfc := hp.fits.code
        have hds' : Sfi.dataSize = 4294967296 := rfl
        have hcs' : Sfi.codeSize = 17179869184 := rfl
        have hlc := hl.codeBase
        have hpg : ∀ k, k < 16384 → (page.bv + BitVec.ofNat 64 k).toNat = page.val + k := by
          intro k hk
          rw [SfiArm64.toNat_add_ofNat _ _ (by simp; omega)]
          simp
        step with hs.account_spec h2 as ⟨ac, back, eacc, hmb⟩
        step as ⟨tk, a1, t1, t2, t3, t4, t5, t6, t7⟩
        split
        swap
        · step with hs.over_spec (back a1) as ⟨h3⟩
          intro g hg
          cases hg
        rename_i htk
        step with hs.account_spec (back a1) as ⟨ac2, back2, eacc2, hmb2⟩
        step with place_spec ac2 l as ⟨pl, a3, n1, n2, n3, n4, n5, n6⟩
        split
        swap
        · step with hs.account_spec (back2 a3) as ⟨ac3, back3, eacc3, hmb3⟩
          step as ⟨a4, hgive⟩
          intro g hg
          cases hg
        rename_i hpl
        have hmB : mem (back2 a3) = mem h2 := by rw [hmb2 a3, hmb a1]
        have hx3 : ∀ k, k < 180 →
            (mem (back2 a3)).perm (page.bv + BitVec.ofNat 64 k) = some Perm.rx := fun k hk => by
          rw [hmB]
          exact (pc _ (by rw [hpg k (by omega)]; omega) (by rw [hpg k (by omega)]; omega)).1
        step with hs.page_spec (back2 a3) page checker.gate.PAGE hx3 as ⟨h3, q3, m3⟩
        step as ⟨i2, hi2⟩
        have hx4 : ∀ k, k < 8 →
            (mem h3).perm (i2.bv + BitVec.ofNat 64 k) = some Perm.rx := by
          intro k hk
          have e : (i2.bv + BitVec.ofNat 64 k).toNat = page.val + 96 + k := by
            rw [SfiArm64.toNat_add_ofNat _ _ (by simp; omega)]
            simp; omega
          rw [m3, SfiArm64.perm_writeWords, hmB]
          exact (pc _ (by rw [e]; omega) (by rw [e]; omega)).1
        step with hs.addr_spec h3 i2 handler hx4 as ⟨h4, q4, m4⟩
        have hx5 : ∀ k, k < 4 →
            (mem h4).perm (l.code_base.bv + BitVec.ofNat 64 k) = some Perm.rx := by
          intro k hk
          have e : (l.code_base.bv + BitVec.ofNat 64 k).toNat = page.val + 16384 + k := by
            rw [SfiArm64.toNat_add_ofNat _ _ (by simp; omega)]
            simp; omega
          rw [m4, SfiArm64.perm_write64, m3, SfiArm64.perm_writeWords, hmB]
          exact (pc _ (by rw [e]; omega) (by rw [e]; omega)).1
        step with hs.word_spec h4 l.code_base checker.gate.SLOT hx5 as ⟨h5, q5, m5⟩
        step as ⟨v, hv, hvl⟩
        intro g hg
        cases hg
        obtain ⟨p1a, p1r⟩ := p1 base rfl
        refine ⟨⟨L, hl, hp, ?_, ?_⟩, rfl, hv, fun acct hk => ?_⟩
        rotate_left 2
        · obtain ⟨s1, s2⟩ := hk.account h2 ac back eacc
          have s0 := s1.trans ((hk.reserve_code h1 i1 _ h2 q2).trans
            (hk.reserve_region h0 i _ h1 q1))
          obtain ⟨s4, s5⟩ := hk.account (back a1) ac2 back2 eacc2
          have s3 := (hk.write_code h4 l.code_base checker.gate.SLOT h5 q5).trans
            ((hk.write_addr h3 i2 handler h4 q4).trans
              ((hk.write_page (back2 a3) page checker.gate.PAGE h3 q3).trans (s5 a3)))
          have s6 := s4.trans (s2 a1)
          have hu := t5 htk
          have hc := t4.mp htk
          obtain ⟨hnoted, hapart⟩ := n5 hpl
          refine ⟨by rw [s3.1, n1, s6.1, t1, s0.1], by rw [s3.2.2.1, n4, s6.2.2.1, t3, s0.2.2.1],
            ?_, ?_, ?_, ?_⟩
          · unfold InLimit
            rw [s3.used_val, s3.limit_val, n3, n1, s6.used_val, s6.limit_val, hu, t1]
            scalar_tac
          · rw [s3.used_val, n3, s6.used_val, hu, s0.used_val]
          · rw [s3.2.2.2, hnoted, s6.2.2.2, t7, s0.2.2.2]
          · intro l0 hl0
            apply hapart
            rw [s6.2.2.2, t7, s0.2.2.2]
            exact hl0
        · show Ready L handler.bv (mem h5)
          have e2 : i2.bv = BitVec.ofNat 64 page.val + 96#64 := by
            rw [u64_bv, hi2, hho, BitVec.ofNat_add]
          have e3 : l.code_base.bv = BitVec.ofNat 64 L.codeBase := by rw [u64_bv, hlc]
          rw [m5, m4, m3, hmB, page_words, slot_word, e2, e3, u64_bv page]
          exact SfiArm64.ready_of_setup hp.fits hLc hap handler.bv
            (fun x a b => p1a x (by omega) (by omega))
            (fun x a b => pc x a (by omega))
            (fun x hx => pr x fun hc => hx ⟨hc.1, by omega⟩)
        · -- the three writes and the two reservations are bytes of the sandbox
          intro x hx
          show (mem h5).cells x = (mem h0).cells x
          simp only [Foot, hds', hcs', hLb, hLg, ← hLc] at hx
          have hcb : l.code_base.val = page.val + 16384 := by omega
          rw [m5, SfiArm64.cells_write32, m4, SfiArm64.cells_write64, m3,
            SfiArm64.cells_writeWords, hmB, pr x (by omega), p1r x (by omega)]
          · intro k hk heq
            have hk' : k < 180 := by simpa using hk
            have e := congrArg BitVec.toNat heq
            rw [hpg k (by omega)] at e
            omega
          · intro k hk heq
            have e := congrArg BitVec.toNat heq
            rw [SfiArm64.toNat_add_ofNat _ _ (by simp; omega)] at e
            simp at e
            omega
          · intro k hk heq
            have e := congrArg BitVec.toNat heq
            rw [SfiArm64.toNat_add_ofNat _ _ (by simp; omega)] at e
            simp at e
            omega

/-- info: 'CheckerProof.setup_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setup_spec

/-- info: 'CheckerProof.page_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms page_words

end CheckerProof
