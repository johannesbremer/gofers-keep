import Refinement.Unmap

open Aeneas Aeneas.Std Result

set_option maxRecDepth 2048

namespace Refinement
open nucleus

/-- The result of `unmap_if_frame` when the page does not map the frame. -/
theorem unmap_if_frame_keep (n : Nucleus) (l : Loc) (f : Usize)
    (hk : ∀ e, ptAt n.pt (absLoc l) = some e → e.frame ≠ f.val) :
    ∃ pt', n = { n with pt := pt' } ∧
      (∀ l', ptAt pt' l' =
        if l' = absLoc l then HostAbi.dropFrame f.val (ptAt n.pt l') else ptAt n.pt l') ∧
      (false = true ↔ ∃ e, ptAt n.pt (absLoc l) = some e ∧ e.frame = f.val) := by
  refine ⟨n.pt, rfl, ?_, ?_⟩
  · intro l'
    by_cases hl : l' = absLoc l
    · subst hl; simp [HostAbi.dropFrame_keep hk]
    · simp [hl]
  · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    exact hk

/-- `unmap_if_frame` does not panic. It removes the mapping at `l` if it
points at frame `f`, and says whether it did. -/
theorem unmap_if_frame_spec (n : Nucleus) (l : Loc) (f : Usize)
    (ht : l.t.val < 3) (ha : l.a.val < 2) (hv : l.v.val < 3) :
    Nucleus.unmap_if_frame n l f ⦃ b n' => ∃ pt', n' = { n with pt := pt' } ∧
      (∀ l', ptAt pt' l' =
        if l' = absLoc l then HostAbi.dropFrame f.val (ptAt n.pt l') else ptAt n.pt l') ∧
      (b = true ↔ ∃ e, ptAt n.pt (absLoc l) = some e ∧ e.frame = f.val) ⦄ := by
  have ht3 : l.t.val < (3#usize).val := by scalar_tac
  have ha2 : l.a.val < (2#usize).val := by scalar_tac
  have hv3 : l.v.val < (3#usize).val := by scalar_tac
  unfold Nucleus.unmap_if_frame
  step as ⟨a, a_post⟩
  step as ⟨a1, a1_post⟩
  step as ⟨e, e_post⟩
  have hvo : ptAt n.pt (absLoc l) = e.map absPte := ptAt_eq a_post a1_post e_post
  rcases e with _ | e1
  · step*
    apply unmap_if_frame_keep
    intro e he; rw [hvo] at he; cases he
  · step*
    · -- removed
      have hfr : e1.frame = f := by assumption
      subst index_mut_back_post index_mut_back1_post a4_post
      refine ⟨_, rfl, ?_, ?_⟩
      · intro l'
        rw [ptAt_set _ l' a2_post a3_post ht3 ha2 hv3]
        by_cases hl : l' = absLoc l
        · subst hl
          simp [absLoc, HostAbi.dropFrame, absPte, hfr] at *
          simp [hvo]
        · have hl2 : l' ≠ ⟨l.t.val, l.a.val, l.v.val⟩ := hl
          simp [hl, hl2]
      · simp only [true_iff]
        exact ⟨absPte e1, by rw [hvo]; rfl, by simp [absPte, hfr]⟩
    · -- kept
      have hfr : ¬ e1.frame = f := by assumption
      apply unmap_if_frame_keep
      intro e he
      rw [hvo] at he
      cases he
      simp only [absPte]
      scalar_tac

/-! ## The search for mappings of a frame

`reap` goes through the stopped tenant's pages in two loops. In between, the
core's state matches no state of the model, so the loops get their own
invariant. -/

/-- Pages of tenant `t` already searched: all of the address spaces below `a`
and the pages below `v` of address space `a`. -/
def Searched (t a v : Nat) (l : HostAbi.Loc) : Prop :=
  l.t = t ∧ (l.a < a ∨ (l.a = a ∧ l.v < v))

/-- The state during the search, starting from `n` and `m`: only the page
table and the TLBs have changed, and in both exactly the searched pages `D`
no longer map frame `f`. -/
def Mid (n : Nucleus) (m : Machine) (f : Nat) (D : HostAbi.Loc → Prop) (n' : Nucleus)
    (m' : Machine) : Prop :=
  ∃ pt' tlb', n' = { n with pt := pt' } ∧ m' = { m with tlb := tlb' } ∧
    (∀ l, (D l → ptAt pt' l = HostAbi.dropFrame f (ptAt n.pt l)) ∧
          (¬ D l → ptAt pt' l = ptAt n.pt l)) ∧
    (∀ c l, (D l → tlb' c l = HostAbi.dropFrame f (m.tlb c l)) ∧
            (¬ D l → tlb' c l = m.tlb c l))

theorem Mid.init (n : Nucleus) (m : Machine) (f : Nat) (D : HostAbi.Loc → Prop)
    (hD : ∀ l, ¬ D l) : Mid n m f D n m :=
  ⟨n.pt, m.tlb, rfl, rfl, fun l => ⟨fun h => absurd h (hD l), fun _ => rfl⟩,
    fun _ l => ⟨fun h => absurd h (hD l), fun _ => rfl⟩⟩

/-- Unmapped pages do not matter for which pages count as searched. -/
theorem Mid.congr {n : Nucleus} {m : Machine} {f : Nat} {D D' : HostAbi.Loc → Prop}
    {n' : Nucleus} {m' : Machine}
    (hcoh : ∀ c l e, m.tlb c l = some e → ptAt n.pt l = some e)
    (hD : ∀ l, (D l ↔ D' l) ∨ ptAt n.pt l = none) (h : Mid n m f D n' m') :
    Mid n m f D' n' m' := by
  obtain ⟨pt', tlb', hn, hm, hp, ht⟩ := h
  refine ⟨pt', tlb', hn, hm, ?_, ?_⟩
  · intro l
    rcases hD l with hiff | hnone
    · exact ⟨fun h => (hp l).1 (hiff.mpr h), fun h => (hp l).2 (fun h' => h (hiff.mp h'))⟩
    · by_cases hd : D l
      · have := (hp l).1 hd
        rw [hnone] at this ⊢
        exact ⟨fun _ => this, fun _ => by rw [this]; rfl⟩
      · have := (hp l).2 hd
        rw [hnone] at this ⊢
        exact ⟨fun _ => by rw [this]; rfl, fun _ => this⟩
  · intro c l
    rcases hD l with hiff | hnone
    · exact ⟨fun h => (ht c l).1 (hiff.mpr h), fun h => (ht c l).2 (fun h' => h (hiff.mp h'))⟩
    · have htn : m.tlb c l = none := by
        cases hq : m.tlb c l with
        | none => rfl
        | some e => rw [hcoh c l e hq] at hnone; cases hnone
      by_cases hd : D l
      · have := (ht c l).1 hd
        rw [htn] at this ⊢
        exact ⟨fun _ => this, fun _ => by rw [this]; rfl⟩
      · have := (ht c l).2 hd
        rw [htn] at this ⊢
        exact ⟨fun _ => by rw [this]; rfl, fun _ => this⟩

/-- One step of the search: page `l` was looked at, and its TLB entries
invalidated if it mapped the frame. -/
theorem Mid.step {n : Nucleus} {m : Machine} {f : Nat} {D D' : HostAbi.Loc → Prop}
    {n1 : Nucleus} {m1 : Machine}
    (hcoh : ∀ c l e, m.tlb c l = some e → ptAt n.pt l = some e)
    (h : Mid n m f D n1 m1) (l : HostAbi.Loc) (hl : ¬ D l) (hD' : ∀ x, D' x ↔ D x ∨ x = l)
    {pt2 : PtArray}
    (hpt2 : ∀ l', ptAt pt2 l' =
      if l' = l then HostAbi.dropFrame f (ptAt n1.pt l') else ptAt n1.pt l')
    {b : Bool} (hb : b = true ↔ ∃ e, ptAt n1.pt l = some e ∧ e.frame = f) :
    Mid n m f D' { n1 with pt := pt2 }
      (if b = true then { m1 with tlb := fun c l' => if l' = l then none else m1.tlb c l' }
       else m1) := by
  obtain ⟨pt1, tlb1, rfl, rfl, hp, ht⟩ := h
  have hpl : ptAt pt1 l = ptAt n.pt l := (hp l).2 hl
  have hpt : ∀ x, (D' x → ptAt pt2 x = HostAbi.dropFrame f (ptAt n.pt x)) ∧
      (¬ D' x → ptAt pt2 x = ptAt n.pt x) := by
    intro x
    by_cases hx : x = l
    · subst hx
      refine ⟨fun _ => ?_, fun hn => absurd ((hD' x).mpr (Or.inr rfl)) hn⟩
      rw [hpt2 x, ite_eq_left_of_eq_true _ _ (eq_true rfl), hpl]
    · have hxe : ptAt pt2 x = ptAt pt1 x := by rw [hpt2 x, ite_eq_right_of_eq_false _ _ (eq_false hx)]
      refine ⟨fun hd => ?_, fun hn => ?_⟩
      · rcases (hD' x).mp hd with hd | hd
        · rw [hxe]; exact (hp x).1 hd
        · exact absurd hd hx
      · rw [hxe]; exact (hp x).2 (fun hd => hn ((hD' x).mpr (Or.inl hd)))
  cases b with
  | true =>
    obtain ⟨e, he, hef⟩ := hb.mp rfl
    refine ⟨pt2, _, rfl, rfl, hpt, ?_⟩
    intro c x
    by_cases hx : x = l
    · subst hx
      refine ⟨fun _ => ?_, fun hn => absurd ((hD' x).mpr (Or.inr rfl)) hn⟩
      simp only [ite_true]
      cases hq : m.tlb c x with
      | none => rfl
      | some e' =>
        have := hcoh c x e' hq
        rw [← hpl] at this
        have he' : e' = e := by
          have h2 : some e' = some e := by rw [← this]; exact he
          cases h2; rfl
        simp [HostAbi.dropFrame, he', hef]
    · refine ⟨fun hd => ?_, fun hn => ?_⟩
      · rcases (hD' x).mp hd with hd | hd
        · simp only [hx, ite_false]; exact (ht c x).1 hd
        · exact absurd hd hx
      · simp only [hx, ite_false]; exact (ht c x).2 (fun hd => hn ((hD' x).mpr (Or.inl hd)))
  | false =>
    have hno : ∀ e, ptAt n.pt l = some e → e.frame ≠ f := by
      intro e he hef
      have : (false = true) := hb.mpr ⟨e, by rw [hpl]; exact he, hef⟩
      cases this
    refine ⟨pt2, tlb1, rfl, rfl, hpt, ?_⟩
    intro c x
    by_cases hx : x = l
    · subst hx
      refine ⟨fun _ => ?_, fun hn => absurd ((hD' x).mpr (Or.inr rfl)) hn⟩
      rw [(ht c x).2 hl]
      exact (HostAbi.dropFrame_keep (fun e he => hno e (hcoh c x e he))).symm
    · refine ⟨fun hd => ?_, fun hn => ?_⟩
      · rcases (hD' x).mp hd with hd | hd
        · exact (ht c x).1 hd
        · exact absurd hd hx
      · exact (ht c x).2 (fun hd => hn ((hD' x).mpr (Or.inl hd)))

theorem searched_succ (t a v xt xa xv : Nat) :
    (xt = t ∧ (xa < a ∨ (xa = a ∧ xv < v + 1))) ↔
      ((xt = t ∧ (xa < a ∨ (xa = a ∧ xv < v))) ∨ (xt = t ∧ xa = a ∧ xv = v)) := by
  omega

theorem Searched.succ (t a v : Usize) (x : HostAbi.Loc) :
    Searched t.val a.val (v.val + 1) x ↔
      Searched t.val a.val v.val x ∨ x = absLoc ⟨t, a, v⟩ := by
  obtain ⟨xt, xa, xv⟩ := x
  simp only [Searched, absLoc, HostAbi.Loc.mk.injEq]
  exact searched_succ t.val a.val v.val xt xa xv

theorem Searched.not_self (t a v : Usize) : ¬ Searched t.val a.val v.val (absLoc ⟨t, a, v⟩) := by
  simp [Searched, absLoc]

/-- The inner loop searches the rest of one address space. -/
theorem reap_inner_spec (n : Nucleus) (m : Machine) (t f a : Usize)
    (ht : t.val < 3) (ha : a.val < 2)
    (hcoh : ∀ c l e, m.tlb c l = some e → ptAt n.pt l = some e)
    (iter : core.ops.range.Range Usize) (n' : Nucleus) (m' : Machine)
    (hend : iter.end.val = 3) (hstart : iter.start.val ≤ 3)
    (hmid : Mid n m f.val (Searched t.val a.val iter.start.val) n' m') :
    Nucleus.reap_loop0_loop0 hwModel iter n' t f m' a ⦃ r =>
      Mid n m f.val (Searched t.val a.val 3) r.1 r.2 ⦄ := by
  unfold Nucleus.reap_loop0_loop0
  apply loop.spec_decr_nat (fun p => 3 - p.1.start.val)
    (fun p => p.1.end.val = 3 ∧ p.1.start.val ≤ 3 ∧
      Mid n m f.val (Searched t.val a.val p.1.start.val) p.2.1 p.2.2)
  · rintro ⟨it, n1, m1⟩ ⟨hend1, hst1, hmid1⟩
    simp only [Nucleus.reap_loop0_loop0.body, hwModel]
    step as ⟨o, it1, hnext, hend2⟩
    simp only at hend1 hst1 hmid1
    by_cases hlt : it.start.val < 3
    · have hc : it.start.val < it.end.val := by omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hnext
      obtain ⟨rfl, hs1⟩ := hnext
      simp only
      step with unmap_if_frame_spec n1 ⟨t, a, it.start⟩ f ht ha hlt as ⟨b, n2, pt2, hn2, hpt2, hb⟩
      have hmid2 := Mid.step hcoh hmid1 (absLoc ⟨t, a, it.start⟩)
        (Searched.not_self t a it.start) (Searched.succ t a it.start) hpt2 hb
      subst hn2
      rw [← hs1] at hmid2
      have hend3 : it1.end.val = 3 := by rw [hend2]; exact hend1
      cases b with
      | true =>
        simp only [ite_true] at hmid2 ⊢
        simp only [WP.spec_ok]
        exact ⟨hend3, by omega, hmid2, by omega⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hmid2 ⊢
        simp only [WP.spec_ok]
        exact ⟨hend3, by omega, hmid2, by omega⟩
    · have hc : ¬ it.start.val < it.end.val := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hnext
      obtain ⟨rfl, hs1⟩ := hnext
      have h3 : it.start.val = 3 := by omega
      rw [h3] at hmid1
      simp only [WP.spec_ok]
      exact hmid1
  · exact ⟨hend, hstart, hmid⟩

theorem searched_next (t a xt xa xv : Nat) (hv : xv < 3) :
    (xt = t ∧ (xa < a ∨ (xa = a ∧ xv < 3))) ↔ (xt = t ∧ (xa < a + 1 ∨ (xa = a + 1 ∧ xv < 0))) := by
  omega

/-- A finished address space, up to pages the core does not have. -/
theorem Searched.next (n : Nucleus) (t a : Nat) (l : HostAbi.Loc) :
    (Searched t a 3 l ↔ Searched t (a + 1) 0 l) ∨ ptAt n.pt l = none := by
  by_cases hv : (l.v : Nat) < 3
  · left
    obtain ⟨xt, xa, xv⟩ := l
    exact searched_next t a xt xa xv hv
  · right
    cases hq : ptAt n.pt l with
    | none => rfl
    | some e => exact absurd (ptAt_inrange hq).2.2 hv

/-- The outer loop searches the rest of the tenant's address spaces. -/
theorem reap_outer_spec (n : Nucleus) (m : Machine) (t f : Usize) (ht : t.val < 3)
    (hcoh : ∀ c l e, m.tlb c l = some e → ptAt n.pt l = some e)
    (iter : core.ops.range.Range Usize) (n' : Nucleus) (m' : Machine)
    (hend : iter.end.val = 2) (hstart : iter.start.val ≤ 2)
    (hmid : Mid n m f.val (Searched t.val iter.start.val 0) n' m') :
    Nucleus.reap_loop0 hwModel iter n' t f m' ⦃ r =>
      Mid n m f.val (Searched t.val 2 0) r.1 r.2 ⦄ := by
  unfold Nucleus.reap_loop0
  apply loop.spec_decr_nat (fun p => 2 - p.1.start.val)
    (fun p => p.1.end.val = 2 ∧ p.1.start.val ≤ 2 ∧
      Mid n m f.val (Searched t.val p.1.start.val 0) p.2.1 p.2.2)
  · rintro ⟨it, n1, m1⟩ ⟨hend1, hst1, hmid1⟩
    simp only [Nucleus.reap_loop0.body]
    step as ⟨o, it1, hnext, hend2⟩
    simp only at hend1 hst1 hmid1
    by_cases hlt : it.start.val < 2
    · have hc : it.start.val < it.end.val := by omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hnext
      obtain ⟨rfl, hs1⟩ := hnext
      simp only
      have hend3 : it1.end.val = 2 := by rw [hend2]; exact hend1
      step with reap_inner_spec n m t f it.start ht hlt hcoh ⟨0#usize, NPAGES⟩ n1 m1
        (by simp [NPAGES]) (by simp) (by simpa using hmid1) as ⟨n2, m2, hmid2⟩
      have hmid3 : Mid n m f.val (Searched t.val it1.start.val 0) n2 m2 := by
        rw [hs1]
        exact Mid.congr hcoh (fun l => Searched.next n t.val it.start.val l) hmid2
      exact ⟨hend3, by omega, hmid3, by omega⟩
    · have hc : ¬ it.start.val < it.end.val := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hnext
      obtain ⟨rfl, hs1⟩ := hnext
      have h2 : it.start.val = 2 := by omega
      rw [h2] at hmid1
      simp only [WP.spec_ok]
      exact hmid1
  · exact ⟨hend, hstart, hmid⟩

/-- `reap` does not panic and does what the model's `reap` does. -/
theorem reap_spec {n : Nucleus} {m : Machine} {s : HostAbi.State} (hinv : HostAbi.Inv s)
    (h : Sim n m s) (t f : Usize) (ht : t.val < 3) (hf : f.val < 8) :
    Nucleus.reap hwModel n t f m ⦃ _ n' m' => Sim n' m' (HostAbi.reap s t.val f.val) ⦄ := by
  have hst := h.stopped t.val ht
  have ho := h.owner f.val
  have hu := h.used t.val ht
  have hd := h.debt t.val ht
  have hf8 : f.val < (8#usize).val := by scalar_tac
  have ht3 : t.val < (3#usize).val := by scalar_tac
  have hcoh : ∀ c l e, m.tlb c l = some e → ptAt n.pt l = some e := by
    intro c l e he
    rw [← h.pt l]
    exact hinv.coh c l e (by rw [h.tlb]; exact he)
  unfold Nucleus.reap HostAbi.reap
  step as ⟨b, hb⟩
  have hvs : boolAt n.stopped t.val = b := readD_eq hb
  split
  · rename_i hbt
    step as ⟨b1, hb1⟩
    split
    · rename_i hb1t
      have hown : s.owner f.val = HostAbi.Owner.tenant t.val := by
        rw [ho]; simpa [hb1t] using hb1
      have hc : s.stopped t.val = true ∧ s.owner f.val = HostAbi.Owner.tenant t.val :=
        ⟨by rw [hst, hvs]; exact hbt, hown⟩
      -- pages the loops did not search do not map the frame
      have hrest : ∀ l, ¬ Searched t.val 2 0 l → ∀ e, s.pt l = some e → e.frame ≠ f.val := by
        intro l hl e he hef
        have hmm := hinv.own l e he
        unfold HostAbi.mayMap at hmm
        rw [hef, hown] at hmm
        have hlt : t.val = l.t := by simpa using hmm
        have hr := ptAt_inrange (by rw [← h.pt l]; exact he)
        exact hl ⟨hlt.symm, Or.inl hr.2.1⟩
      step with reap_outer_spec n m t f ht hcoh ⟨0#usize, NAS⟩ n m (by simp [NAS]) (by simp)
        (Mid.init n m f.val _ (by intro l; simp [Searched])) as ⟨n1, m1, hmid⟩
      obtain ⟨pt1, tlb1, rfl, rfl, hp, htl⟩ := hmid
      have hpt1 : ∀ l, ptAt pt1 l = HostAbi.dropFrame f.val (s.pt l) := by
        intro l
        by_cases hD : Searched t.val 2 0 l
        · rw [(hp l).1 hD, h.pt l]
        · rw [(hp l).2 hD, ← h.pt l]
          exact (HostAbi.dropFrame_keep (hrest l hD)).symm
      have htlb1 : ∀ c l, tlb1 c l = HostAbi.dropFrame f.val (s.tlb c l) := by
        intro c l
        by_cases hD : Searched t.val 2 0 l
        · rw [(htl c l).1 hD, h.tlb]
        · rw [(htl c l).2 hD, ← h.tlb]
          exact (HostAbi.dropFrame_keep
            (fun e he => hrest l hD e (hinv.coh c l e he))).symm
      step*
      subst self2_post2 a_post
      simp only [hc, and_self, ite_true]
      exact { h with
        owner := by
          intro g
          by_cases hg : g = f.val <;>
            simp [HostAbi.update, readD_set _ _ _ _ _ _ hf8, hg, h.owner g, absOwner]
        image := by
          intro g j hgj
          rw [Array.set_val_eq, List.getElem?_set] at hgj
          by_cases hg : f.val = g
          · simp [hg] at hgj
          · simp [hg] at hgj; exact h.image g j hgj
        used := by
          intro t' ht'
          by_cases hg : t' = t.val <;>
            simp [HostAbi.update, readD_set _ _ _ _ _ _ ht3, hg, h.used t' ht']
          rw [hu, self2_post]
        debt := by
          intro t' ht'
          by_cases hg : t' = t.val <;>
            simp [HostAbi.update, readD_set _ _ _ _ _ _ ht3, hg, h.debt t' ht']
          rw [hd, self2_post1]
        pt := fun l => (hpt1 l).symm
        nmap := by
          intro g hg8
          by_cases hg : g = f.val <;>
            simp [HostAbi.update, readD_set _ _ _ _ _ _ hf8, hg, h.nmap g hg8]
        rnodup := by
          intro g
          by_cases hg : g = f.val <;> simp [HostAbi.update, hg, h.rnodup g]
        rexact := by
          intro g l hl
          by_cases hg : g = f.val
          · simp [HostAbi.update, hg] at hl
          · simp [HostAbi.update, hg] at hl
            obtain ⟨e, he, hef⟩ := h.rexact g l hl
            have hne : e.frame ≠ f.val := by rw [hef]; exact hg
            exact ⟨e, by simp [HostAbi.dropFrame, he, hne], hef⟩
        tlb := by
          funext c l
          exact (htlb1 c l).symm }
    · -- the tenant does not own the frame
      rename_i hb1f
      have : ¬ (s.owner f.val = HostAbi.Owner.tenant t.val) := by
        rw [ho]; simpa [hb1f] using hb1
      step*
  · -- the tenant is not stopped
    rename_i hbf
    have : ¬ (s.stopped t.val = true) := by rw [hst, hvs]; exact hbf
    step*

end Refinement
