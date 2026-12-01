/-
  The gate (`checker/src/gate.rs`): what the nucleus does for sandboxed
  code, proven against the invariant of the sandbox proof on arm64.

  Untrusted code (the translator, the emulation of system calls) holds a
  gate and can only call its methods. The theorems here say that whatever
  it calls, with whatever arguments:
  * the code cache still holds only what may be there (`calls_keep`), since
    `install` is the only method that writes to it and asks the checker;
  * no permission outside the tenant's region changes, and no byte outside
    the code cache and the tenant's region changes (`calls_keep`). Inside
    the region `map`, `unmap` and `map_object` change what memory the
    tenant has;
  * the registers `start` gives are those the sandbox relies on, and the
    address `resume` gives is an address of the code cache (`start_spec`,
    `resume_spec`).
  `start_inv` and `resume_inv` put this together: a machine state with the
  gate's memory, and with registers from the gate where the sandbox relies
  on them, satisfies the invariant.

  Assumed: the host layer (`HostOk`), and that the entry code puts the
  gate's values into the machine and keeps the other registers the sandbox
  relies on (`Started`, `Resumed`).
-/
import CheckerProof.Places
import CheckerProof.Policy
import SfiArm64.Install

open Aeneas Aeneas.Std Result

set_option maxRecDepth 2048

namespace CheckerProof

open Arm64 (State Memory Program)
open SfiArm64 (Fits Inv MemOk CodeOk greg inCode)
open checker.gate (Gate Host Start)
open checker.account (Account)

/-! ## The host layer -/

/-- What the proofs assume of the host layer. `mem` says which memory a
state of the host layer stands for. Writing code writes that word and
nothing else; writing data changes bytes of the region only; reading and
output change no memory; mapping and unmapping change bytes and permissions
of the region only (`cells` holds both), also when it is a memory object
that is mapped; making a memory object changes no memory that has an
address; reading the container's image and standard input changes bytes
of the region only, and so do filling memory with random bytes and a call
on the files of the tenant's directory or on one of its sockets, whatever
the call is; asking for
the time and waiting change no memory, and neither do asking for the
terminal's size and for the signals from outside; none of them fails.

That memory of an object is the same bytes at every place it is mapped is
not said here: the engine's memory has no such thing. It is the move
`share` of the run theorem (`WholeRun.lean`).

Each is assumed only for the arguments the gate is meant to pass: an
address of the code cache, eight bytes of the region, a range of the region
and one of the two output streams. If the gate passed anything else, the
proofs below would fail. So it is with names and addresses: `named` is
assumed only for a name that is one name (`IsName`) with a second one that
is one name or empty, and `connect` only for an address that a tenant may
connect to (`MayConnect`), with what the host layer itself says of the
network and the loopback. A gate that handed the host layer any other name
or address would not pass `named_spec` and `connect_spec`. -/
structure HostOk {H : Type} (inst : Host H) (mem : H → Memory) (L : Sfi.Layout) : Prop where
  write_code : ∀ h (a : U64) (w : U32), Sfi.validPc L a.val →
    ∃ h', inst.write_code h a w = ok h' ∧ mem h' = (mem h).write32 a.bv w.bv
  read : ∀ h (a : U64), L.base ≤ a.val → a.val + 8 ≤ L.base + Sfi.dataSize →
    ∃ r, inst.read h a = ok r
  write : ∀ h (a v : U64), L.base ≤ a.val → a.val + 8 ≤ L.base + Sfi.dataSize →
    ∃ b h', inst.write h a v = ok (b, h') ∧ (∀ x, (mem h').perm x = (mem h).perm x) ∧
      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)
  output : ∀ h (fd : U32) (a len : U64), fd.val = 1 ∨ fd.val = 2 → L.base ≤ a.val →
    a.val + len.val ≤ L.base + Sfi.dataSize →
    ∃ r h', inst.output h fd a len = ok (r, h') ∧ mem h' = mem h
  map : ∀ h (a len : U64), L.base ≤ a.val → a.val + len.val ≤ L.base + Sfi.dataSize →
    ∃ b h', inst.map h a len = ok (b, h') ∧
      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)
  unmap : ∀ h (a len : U64), L.base ≤ a.val → a.val + len.val ≤ L.base + Sfi.dataSize →
    ∃ b h', inst.unmap h a len = ok (b, h') ∧
      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)
  new_object : ∀ h, ∃ r h', inst.new_object h = ok (r, h') ∧ mem h' = mem h
  map_object : ∀ h (a len obj off : U64) (w : Bool), L.base ≤ a.val →
    a.val + len.val ≤ L.base + Sfi.dataSize →
    ∃ b h', inst.map_object h a len obj off w = ok (b, h') ∧
      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)
  image_size : ∀ h, ∃ r, inst.image_size h = ok r
  read_image : ∀ h (a len off : U64), L.base ≤ a.val →
    a.val + len.val ≤ L.base + Sfi.dataSize →
    ∃ r h', inst.read_image h a len off = ok (r, h') ∧
      (∀ x, (mem h').perm x = (mem h).perm x) ∧
      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)
  clock : ∀ h (which : U32), ∃ r, inst.clock h which = ok r
  input : ∀ h (a len : U64), L.base ≤ a.val → a.val + len.val ≤ L.base + Sfi.dataSize →
    ∃ r h', inst.input h a len = ok (r, h') ∧
      (∀ x, (mem h').perm x = (mem h).perm x) ∧
      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)
  wait : ∀ h (ns : U64) (w : U32), ∃ h', inst.wait h ns w = ok h' ∧ mem h' = mem h
  terminal : ∀ h, ∃ r, inst.terminal h = ok r
  signals : ∀ h, ∃ r h', inst.signals h = ok (r, h') ∧ mem h' = mem h
  random : ∀ h (a len : U64), L.base ≤ a.val → a.val + len.val ≤ L.base + Sfi.dataSize →
    ∃ b h', inst.random h a len = ok (b, h') ∧
      (∀ x, (mem h').perm x = (mem h).perm x) ∧
      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)
  file : ∀ h (op : U32) (hd a len arg : U64), L.base ≤ a.val →
    a.val + len.val ≤ L.base + Sfi.dataSize →
    ∃ r h', inst.file h op hd a len arg = ok (r, h') ∧
      (∀ x, (mem h').perm x = (mem h).perm x) ∧
      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)
  net : ∀ h (op : U32) (hd a len arg : U64), L.base ≤ a.val →
    a.val + len.val ≤ L.base + Sfi.dataSize →
    ∃ r h', inst.net h op hd a len arg = ok (r, h') ∧
      (∀ x, (mem h').perm x = (mem h).perm x) ∧
      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)
  named : ∀ h (op : U32) (hd : U64) (nm other : Slice U8) (a len arg : U64),
    IsName nm.val → (other.val = [] ∨ IsName other.val) → L.base ≤ a.val →
    a.val + len.val ≤ L.base + Sfi.dataSize →
    ∃ r h', inst.named h op hd nm other a len arg = ok (r, h') ∧
      (∀ x, (mem h').perm x = (mem h).perm x) ∧
      (∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x)
  network : ∀ h, ∃ r, inst.network h = ok r
  loopback : ∀ h, ∃ r, inst.loopback h = ok r
  connect : ∀ h (address : Array U8 4#usize) (port : U16) (kind : U64) (n l : Bool),
    inst.network h = ok n → inst.loopback h = ok l →
    MayConnect address.val[0]!.val n l →
    ∃ r h', inst.connect h address port kind = ok (r, h') ∧ mem h' = mem h
  account : ∀ h, ∃ a back, inst.account h = ok (a, back) ∧ ∀ a', mem (back a') = mem h
  over : ∀ h, ∃ h', inst.over h = ok h' ∧ mem h' = mem h

/-- Two accounts with the same limit, the same count, the same marks and
the same sandboxes noted. What the host layer holds for the tenant itself
may differ. -/
def Same (a b : Account) : Prop :=
  a.limit = b.limit ∧ a.used = b.used ∧ a.marks = b.marks ∧ a.places = b.places

theorem Same.trans {a b c : Account} (h1 : Same a b) (h2 : Same b c) : Same a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

theorem Same.places_eq {a b : Account} (h : Same a b) : a.places = b.places := h.2.2.2

theorem Same.used_val {a b : Account} (h : Same a b) : a.used.val = b.used.val := by
  rw [h.2.1]

theorem Same.limit_val {a b : Account} (h : Same a b) : a.limit.val = b.limit.val := by
  rw [h.1]

/-- What the proofs of the count of memory assume of the host layer.
`acct` says which account a state of the host layer keeps. The host layer
hands out that account, and keeps what the gate gives back; and none of
its calls changes the account's limit, its count, its marks or the
sandboxes it has noted. What the host layer holds for the tenant
itself, it may change at any time.

The proofs that a tenant stays in its sandbox do not need this. -/
structure AccountKept {H : Type} (inst : Host H) (acct : H → Account) : Prop where
  account : ∀ h a back, inst.account h = ok (a, back) →
    Same a (acct h) ∧ ∀ a', Same (acct (back a')) a'
  over : ∀ h h', inst.over h = ok h' → Same (acct h') (acct h)
  map : ∀ h a len b h', inst.map h a len = ok (b, h') → Same (acct h') (acct h)
  unmap : ∀ h a len b h', inst.unmap h a len = ok (b, h') → Same (acct h') (acct h)
  map_object : ∀ h a len obj off w b h', inst.map_object h a len obj off w = ok (b, h') →
    Same (acct h') (acct h)
  write_code : ∀ h a w h', inst.write_code h a w = ok h' → Same (acct h') (acct h)
  reserve_region : ∀ h n o h', inst.reserve_region h n = ok (o, h') → Same (acct h') (acct h)
  reserve_code : ∀ h n o h', inst.reserve_code h n = ok (o, h') → Same (acct h') (acct h)
  write_page : ∀ h a ws h', inst.write_page h a ws = ok h' → Same (acct h') (acct h)
  write_addr : ∀ h a v h', inst.write_addr h a v = ok h' → Same (acct h') (acct h)
  write : ∀ h a v b h', inst.write h a v = ok (b, h') → Same (acct h') (acct h)
  output : ∀ h fd a len r h', inst.output h fd a len = ok (r, h') → Same (acct h') (acct h)
  new_object : ∀ h r h', inst.new_object h = ok (r, h') → Same (acct h') (acct h)
  read_image : ∀ h a len off r h', inst.read_image h a len off = ok (r, h') →
    Same (acct h') (acct h)
  input : ∀ h a len r h', inst.input h a len = ok (r, h') → Same (acct h') (acct h)
  wait : ∀ h ns w h', inst.wait h ns w = ok h' → Same (acct h') (acct h)
  signals : ∀ h r h', inst.signals h = ok (r, h') → Same (acct h') (acct h)
  random : ∀ h a len b h', inst.random h a len = ok (b, h') → Same (acct h') (acct h)
  file : ∀ h op hd a len arg r h', inst.file h op hd a len arg = ok (r, h') →
    Same (acct h') (acct h)
  net : ∀ h op hd a len arg r h', inst.net h op hd a len arg = ok (r, h') →
    Same (acct h') (acct h)
  named : ∀ h op hd nm other a len arg r h',
    inst.named h op hd nm other a len arg = ok (r, h') → Same (acct h') (acct h)
  connect : ∀ h address port kind r h', inst.connect h address port kind = ok (r, h') →
    Same (acct h') (acct h)

/-- A call of the gate that leaves the count of memory alone: the gate's
table of the tenant's own pages and its count of code pages are as they
were, and so is the account, but for what the host layer holds for the
tenant itself. -/
def Uncounted {H : Type} (inst : Host H) (g g' : Gate H) : Prop :=
  g'.own = g.own ∧ g'.code = g.code ∧
    ∀ acct, AccountKept inst acct → Same (acct g'.host) (acct g.host)

@[simp]
theorem Same.refl (a : Account) : Same a a := ⟨rfl, rfl, rfl, rfl⟩

@[simp]
theorem Uncounted.refl {H : Type} (inst : Host H) (g : Gate H) : Uncounted inst g g :=
  ⟨rfl, rfl, fun _ _ => Same.refl _⟩

theorem uncounted_host {H : Type} {inst : Host H} {g : Gate H} {h' : H}
    (h : ∀ acct, AccountKept inst acct → Same (acct h') (acct g.host)) :
    Uncounted inst g { g with host := h' } := ⟨rfl, rfl, h⟩

/-! ## Calls of the host layer, with what they returned -/

theorem HostOk.account_eq {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) (h : H) :
    inst.account h ⦃ a back => inst.account h = ok (a, back) ∧ ∀ a', mem (back a') = mem h ⦄ := by
  obtain ⟨a, back, e, p⟩ := hok.account h
  rw [e]
  simp only [WP.spec_ok, WP.uncurry'_pair]
  exact ⟨trivial, p⟩

theorem HostOk.over_eq {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) (h : H) :
    inst.over h ⦃ h' => inst.over h = ok h' ∧ mem h' = mem h ⦄ := by
  obtain ⟨h', e, p⟩ := hok.over h
  rw [e]
  simp only [WP.spec_ok]
  exact ⟨trivial, p⟩

theorem HostOk.map_eq {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) (h : H) (a len : U64) (h1 : L.base ≤ a.val)
    (h2 : a.val + len.val ≤ L.base + Sfi.dataSize) :
    inst.map h a len ⦃ b h' => inst.map h a len = ok (b, h') ∧
      ∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x ⦄ := by
  obtain ⟨b, h', e, p⟩ := hok.map h a len h1 h2
  rw [e]
  simp only [WP.spec_ok, WP.uncurry'_pair]
  exact ⟨trivial, p⟩

theorem HostOk.unmap_eq {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) (h : H) (a len : U64) (h1 : L.base ≤ a.val)
    (h2 : a.val + len.val ≤ L.base + Sfi.dataSize) :
    inst.unmap h a len ⦃ b h' => inst.unmap h a len = ok (b, h') ∧
      ∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x ⦄ := by
  obtain ⟨b, h', e, p⟩ := hok.unmap h a len h1 h2
  rw [e]
  simp only [WP.spec_ok, WP.uncurry'_pair]
  exact ⟨trivial, p⟩

theorem HostOk.map_object_eq {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) (h : H) (a len obj off : U64) (w : Bool) (h1 : L.base ≤ a.val)
    (h2 : a.val + len.val ≤ L.base + Sfi.dataSize) :
    inst.map_object h a len obj off w ⦃ b h' => inst.map_object h a len obj off w = ok (b, h') ∧
      ∀ x : BitVec 64, ¬ Sfi.validAddr L x.toNat → (mem h').cells x = (mem h).cells x ⦄ := by
  obtain ⟨b, h', e, p⟩ := hok.map_object h a len obj off w h1 h2
  rw [e]
  simp only [WP.spec_ok, WP.uncurry'_pair]
  exact ⟨trivial, p⟩

theorem HostOk.write_code_eq {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) (h : H) (a : U64) (w : U32) (hv : Sfi.validPc L a.val) :
    inst.write_code h a w ⦃ h' => inst.write_code h a w = ok h' ∧
      mem h' = (mem h).write32 a.bv w.bv ⦄ := by
  obtain ⟨h', e, p⟩ := hok.write_code h a w hv
  rw [e]
  simp only [WP.spec_ok]
  exact ⟨trivial, p⟩

/-! ## Registers -/

/-- The registers for the first entry hold what the invariant asks. -/
structure StartOk (L : Sfi.Layout) (r : Start) : Prop where
  rt : Sfi.validPc L r.rt.val
  rs : Sfi.validAddr L r.rs.val
  ra : Sfi.validAddr L r.ra.val
  rc : r.rc.val = L.codeBase
  rb : r.rb.val = L.base

/-- `start` does not panic, and the registers it gives are right. -/
theorem start_spec {H : Type} (inst : Host H) {g : Gate H} {L : Sfi.Layout}
    (hl : LayoutRel g.layout L) (hp : Placed L) (sp target : U64) :
    Gate.start inst g sp target ⦃ o => ∀ r, o = some r → StartOk L r ⦄ := by
  unfold Gate.start
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hlim := hp.dataLimit
  simp only [Sfi.dataSize, hl.base, hl.guard] at hlim
  step*
  all_goals intro r hr
  all_goals simp at hr
  subst hr
  have hv : Sfi.validPc L target.val := by simp_all
  refine ⟨hv, ?_, ?_, hl.codeBase.symm, hl.base.symm⟩
  · simp only [Sfi.validAddr, hl.base, Sfi.dataSize]; scalar_tac
  · simp only [Sfi.validAddr, hl.base, Sfi.dataSize]; omega

/-- `resume` does not panic. What it gives is the address it was asked for,
and an address of the code cache. -/
theorem resume_spec {H : Type} (inst : Host H) {g : Gate H} {L : Sfi.Layout}
    (hl : LayoutRel g.layout L) (target : U64) :
    Gate.resume inst g target ⦃ o => ∀ a, o = some a → a = target ∧ Sfi.validPc L a.val ⦄ := by
  unfold Gate.resume
  step*

/-! ## Memory -/

/-- `install` does not panic. Either the checker accepted the word at an
address of the code cache that is not the entry slot, exactly that word
was written, and the page it lies on is counted; or no memory changed. The
table of the tenant's own pages stays. On the account the limit and the
marks stay, the limit is not passed, and what is taken is the pages of
code memory that are counted now and were not before. -/
theorem install_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g : Gate H} (hl : LayoutRel g.layout L) (a : U64) (w : U32) :
    Gate.install inst g a w ⦃ b g' => g'.layout = g.layout ∧ g'.own = g.own ∧
      ((b = true ∧ a.val ≠ L.codeBase ∧ Sfi.validPc L a.val ∧
          Sfi.acceptsWord L a.val w.bv = true ∧
          mem g'.host = (mem g.host).write32 a.bv w.bv ∧
          (a.val - L.codeBase) / 16384 + 2 ≤ g'.code.val) ∨
        (b = false ∧ mem g'.host = mem g.host ∧ g'.code = g.code)) ∧
      g.code.val ≤ g'.code.val ∧
      ∀ acct, AccountKept inst acct →
        (acct g'.host).limit = (acct g.host).limit ∧
        (acct g'.host).places = (acct g.host).places ∧
        (acct g'.host).marks = (acct g.host).marks ∧
        (InLimit (acct g.host) → InLimit (acct g'.host)) ∧
        (acct g'.host).used.val + g.code.val = (acct g.host).used.val + g'.code.val ⦄ := by
  unfold Gate.install
  have hps : checker.gate.PAGE_SIZE.val = 16384 := by simp [checker.gate.PAGE_SIZE]
  split
  · rename_i hne
    have hne' : a.val ≠ L.codeBase := by
      rw [hl.codeBase]
      intro hc
      have : a = g.layout.code_base := by scalar_tac
      simp [this] at hne
    step with may_install_spec hl a w as ⟨b, hb⟩
    split
    · have hv : Sfi.validPc L a.val := by simp_all
      have hw : Sfi.acceptsWord L a.val w.bv = true := by simp_all
      have hge : g.layout.code_base.val ≤ a.val := by rw [← hl.codeBase]; exact hv.1
      have hcb := hl.codeBase
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      rw [hps] at hi1
      step as ⟨pages, hpages⟩
      split
      · step with hok.account_eq g.host as ⟨ac, back, eacc, hmemb⟩
        step as ⟨i2, hi2⟩
        step as ⟨b1, a1, t1, t2, t3, t4, t5, t6, t7⟩
        split
        · rename_i hb1
          have hu := t5 hb1
          have hc := t4.mp hb1
          step with hok.write_code_eq (back a1) a w hv as ⟨h1, ew, hm⟩
          refine ⟨Or.inl ⟨hne', hv, hw, by rw [hm, hmemb], by omega⟩, by scalar_tac,
            fun acct hk => ?_⟩
          obtain ⟨s1, s2⟩ := hk.account g.host ac back eacc
          have s3 := (hk.write_code (back a1) a w h1 ew).trans (s2 a1)
          refine ⟨by rw [s3.1, t1, s1.1], by rw [s3.2.2.2, t7, s1.2.2.2],
            by rw [s3.2.2.1, t3, s1.2.2.1], fun _ => ?_, ?_⟩
          · unfold InLimit
            rw [s3.used_val, s3.limit_val, hu, t1]
            omega
          · rw [s3.used_val, hu, ← s1.used_val]
            scalar_tac
        · rename_i hb1
          have hf : b1 = false := by simpa using hb1
          have ha := t6 hf
          step with hok.over_eq (back a1) as ⟨h1, eo, hmo⟩
          refine ⟨Or.inr (by rw [hmo, hmemb]), Nat.le_refl _, fun acct hk => ?_⟩
          obtain ⟨s1, s2⟩ := hk.account g.host ac back eacc
          have s3 := ((hk.over (back a1) h1 eo).trans (s2 a1)).trans (ha ▸ s1)
          exact ⟨s3.1, s3.2.2.2, s3.2.2.1,
            fun hw => by unfold InLimit at *; rw [s3.used_val, s3.limit_val]; exact hw,
            by rw [s3.used_val]⟩
      · step with hok.write_code_eq g.host a w hv as ⟨h1, ew, hm⟩
        refine ⟨Or.inl ⟨hne', hv, hw, hm, by scalar_tac⟩, Nat.le_refl _, fun acct hk => ?_⟩
        have s3 := hk.write_code g.host a w h1 ew
        exact ⟨s3.1, s3.2.2.2, s3.2.2.1,
          fun hw => by unfold InLimit at *; rw [s3.used_val, s3.limit_val]; exact hw,
          by rw [s3.used_val]⟩
    · simp
  · simp

/-- `read` does not panic. It has no effect. -/
theorem read_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L) (x : U64) :
    Gate.read inst g x ⦃ _ => True ⦄ := by
  unfold Gate.read
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hlim := hp.dataLimit
  simp only [Sfi.dataSize, hl.base, hl.guard] at hlim
  step*
  obtain ⟨r, hr⟩ := hok.read g.host i1 (by rw [hl.base]; scalar_tac)
    (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac)
  rw [hr]
  simp

/-- `write` does not panic. It changes no permission and no byte outside
the tenant's region. -/
theorem write_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L)
    (x v : U64) :
    Gate.write inst g x v ⦃ _ g' => g'.layout = g.layout ∧
      (∀ a, (mem g'.host).perm a = (mem g.host).perm a) ∧
      (∀ a : BitVec 64, ¬ Sfi.validAddr L a.toNat →
        (mem g'.host).cells a = (mem g.host).cells a) ∧
      Uncounted inst g g' ⦄ := by
  unfold Gate.write
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hlim := hp.dataLimit
  simp only [Sfi.dataSize, hl.base, hl.guard] at hlim
  step*
  obtain ⟨b, h', he, hperm, hcells⟩ := hok.write g.host i1 v (by rw [hl.base]; scalar_tac)
    (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac)
  simp only [he]
  simp
  exact ⟨hperm, hcells, uncounted_host fun acct hk => hk.write _ _ _ _ _ he⟩
  all_goals simp

/-- `output` does not panic and changes no memory. -/
theorem output_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L)
    (fd : U32) (x len : U64) :
    Gate.output inst g fd x len ⦃ _ g' => g'.layout = g.layout ∧ mem g'.host = mem g.host ∧
      Uncounted inst g g' ⦄ := by
  unfold Gate.output
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hlim := hp.dataLimit
  simp only [Sfi.dataSize, hl.base, hl.guard] at hlim
  split
  · step*
    obtain ⟨r, h', he, hm⟩ := hok.output g.host fd i1 len (by simp_all)
      (by rw [hl.base]; scalar_tac) (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac)
    simp only [he]
    simp [hm]
    exact uncounted_host fun acct hk => hk.output _ _ _ _ _ _ he
    all_goals simp
  · split
    · step*
      obtain ⟨r, h', he, hm⟩ := hok.output g.host fd i1 len (by simp_all)
        (by rw [hl.base]; scalar_tac) (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac)
      simp only [he]
      simp [hm]
      exact uncounted_host fun acct hk => hk.output _ _ _ _ _ _ he
      all_goals simp
    · simp

/-- `map` does not panic. Outside the tenant's region it changes no byte and
no permission. Of its table it writes the pages of the range only, and if
it mapped, they are the tenant's own now. On the account it changes
neither the limit nor the marks, it does not pass the limit, and what it
takes or gives back is the change in the pages that are the tenant's
own. -/
theorem map_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L)
    (x len : U64) :
    Gate.map inst g x len ⦃ b g' => g'.layout = g.layout ∧
      (∀ a : BitVec 64, ¬ Sfi.validAddr L a.toNat →
        (mem g'.host).cells a = (mem g.host).cells a) ∧
      g'.code = g.code ∧
      Elsewhere g.own.val g'.own.val (x.val / 16384) ((x.val + len.val) / 16384) ∧
      (b = true → ∀ j, x.val / 16384 ≤ j → j < (x.val + len.val) / 16384 →
        (g'.own.val[j]!).val = 1) ∧
      ∀ acct, AccountKept inst acct →
        (acct g'.host).limit = (acct g.host).limit ∧
        (acct g'.host).places = (acct g.host).places ∧
        (acct g'.host).marks = (acct g.host).marks ∧
        (InLimit (acct g.host) → InLimit (acct g'.host)) ∧
        (owned g.own.val ≤ (acct g.host).used.val →
          (acct g'.host).used.val + owned g.own.val =
            (acct g.host).used.val + owned g'.own.val) ⦄ := by
  unfold Gate.map
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hps : checker.gate.PAGE_SIZE.val = 16384 := by simp [checker.gate.PAGE_SIZE]
  have hlim := hp.dataLimit
  simp only [Sfi.dataSize, hl.base, hl.guard] at hlim
  step*
  all_goals try (simp [Elsewhere]; done)
  have hlo : lo.val = x.val / 16384 := by
    rw [lo_post, cast_usize i1 (by scalar_tac), i1_post, hps]
  have hhi : hi.val = (x.val + len.val) / 16384 := by
    rw [hi_post, cast_usize i3 (by scalar_tac), i3_post, i2_post, hps]
  have hxw : x.val % 16384 = 0 := by simp_all
  have hlw : len.val % 16384 = 0 := by simp_all
  have hle : lo.val ≤ hi.val := by omega
  have hlen : hi.val ≤ g.own.length := by scalar_tac
  have hpg : hi.val - lo.val = len.val / 16384 := by omega
  step with held_spec g.own lo hi hle hlen as ⟨had, hhad⟩
  have hhp := cnt_le g.own.val lo.val hi.val
  step with hok.account_eq g.host as ⟨a, back, eacc, hmemb⟩
  step as ⟨i5, hi5⟩
  step as ⟨b2, a1, t1, t2, t3, t4, t5, t6, t7⟩
  rw [hps] at pages_post
  split
  · rename_i hb2
    have hu := t5 hb2
    have hc := t4.mp hb2
    step as ⟨i6, hi6⟩
    step with hok.map_eq (back a1) i6 len (by rw [hl.base]; scalar_tac)
      (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac) as ⟨b3, h1, emap, hcells⟩
    split
    · step with note_spec g.own lo hi 1#u8 hle hlen as ⟨v, hv1, hv2, hv3⟩
      have hout : Elsewhere g.own.val v.val (x.val / 16384) ((x.val + len.val) / 16384) := by
        rw [← hlo, ← hhi]; exact ⟨hv1, hv3⟩
      refine ⟨fun a hr => by rw [hcells a hr, hmemb], hout, fun _ j j1 j2 => ?_,
        fun acct hk => ?_⟩
      · rw [hv2 j (by omega) (by omega)]; rfl
      · obtain ⟨s1, s2⟩ := hk.account g.host a back eacc
        have s3 := (hk.map (back a1) i6 len _ h1 emap).trans (s2 a1)
        have hown := owned_outside g.own.val v.val lo.val hi.val hle hlen ⟨hv1, hv3⟩
        have hall := cnt_all v.val lo.val hi.val (fun j j1 j2 => by
          rw [hv2 j j1 j2]; decide)
        refine ⟨by rw [s3.1, t1, s1.1], by rw [s3.2.2.2, t7, s1.2.2.2],
          by rw [s3.2.2.1, t3, s1.2.2.1], fun _ => ?_, fun _ => ?_⟩
        · unfold InLimit
          rw [s3.used_val, s3.limit_val, hu, t1]
          omega
        · rw [s3.used_val, hu, ← s1.used_val]
          omega
    · step with hok.account_eq h1 as ⟨a2, back1, eacc2, hmemb2⟩
      step as ⟨a3, u1, u2, u3, u4, u5⟩
      step with note_spec g.own lo hi 0#u8 hle hlen as ⟨v, hv1, hv2, hv3⟩
      have hout : Elsewhere g.own.val v.val (x.val / 16384) ((x.val + len.val) / 16384) := by
        rw [← hlo, ← hhi]; exact ⟨hv1, hv3⟩
      refine ⟨fun a hr => by rw [hmemb2, hcells a hr, hmemb], hout, fun h => by simp at h,
        fun acct hk => ?_⟩
      obtain ⟨s1, s2⟩ := hk.account g.host a back eacc
      obtain ⟨s4, s5⟩ := hk.account h1 a2 back1 eacc2
      have s3 := s4.trans ((hk.map (back a1) i6 len _ h1 emap).trans (s2 a1))
      have s6 := s5 a3
      have hown := owned_outside g.own.val v.val lo.val hi.val hle hlen ⟨hv1, hv3⟩
      have hnone := cnt_none v.val lo.val hi.val (fun j j1 j2 => by
        rw [hv2 j j1 j2]; rfl)
      refine ⟨by rw [s6.1, u1, s3.1, t1, s1.1], by rw [s6.2.2.2, u5, s3.2.2.2, t7, s1.2.2.2],
        by rw [s6.2.2.1, u3, s3.2.2.1, t3, s1.2.2.1],
        fun _ => ?_, fun _ => ?_⟩
      · unfold InLimit
        rw [s6.used_val, s6.limit_val, u4, u1, s3.used_val, s3.limit_val, hu, t1]
        omega
      · rw [s6.used_val, u4, s3.used_val, hu, ← s1.used_val]
        have := s1.used_val
        omega
  · rename_i hb2
    have hf : b2 = false := by simpa using hb2
    have ha := t6 hf
    step with hok.over_eq (back a1) as ⟨h1, eover, hmo⟩
    refine ⟨fun a hr => by rw [hmo, hmemb], ⟨rfl, fun _ _ => rfl⟩, fun h => by simp at h,
      fun acct hk => ?_⟩
    obtain ⟨s1, s2⟩ := hk.account g.host a back eacc
    have s3 := ((hk.over (back a1) h1 eover).trans (s2 a1)).trans (ha ▸ s1)
    exact ⟨s3.1, s3.2.2.2, s3.2.2.1, fun hw => by unfold InLimit at *; rw [s3.used_val, s3.limit_val]; exact hw,
      fun _ => by rw [s3.used_val]⟩

/-- `unmap` does not panic. Outside the tenant's region it changes no byte
and no permission. Of its table it writes the pages of the range only. On
the account it changes neither the limit nor the marks, it does not pass
the limit, and what it gives back is the pages that were the tenant's own
and are no longer. -/
theorem unmap_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L)
    (x len : U64) :
    Gate.unmap inst g x len ⦃ _ g' => g'.layout = g.layout ∧
      (∀ a : BitVec 64, ¬ Sfi.validAddr L a.toNat →
        (mem g'.host).cells a = (mem g.host).cells a) ∧
      g'.code = g.code ∧
      Elsewhere g.own.val g'.own.val (x.val / 16384) ((x.val + len.val) / 16384) ∧
      ∀ acct, AccountKept inst acct →
        (acct g'.host).limit = (acct g.host).limit ∧
        (acct g'.host).places = (acct g.host).places ∧
        (acct g'.host).marks = (acct g.host).marks ∧
        (InLimit (acct g.host) → InLimit (acct g'.host)) ∧
        (owned g.own.val ≤ (acct g.host).used.val →
          (acct g'.host).used.val + owned g.own.val =
            (acct g.host).used.val + owned g'.own.val) ⦄ := by
  unfold Gate.unmap
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hps : checker.gate.PAGE_SIZE.val = 16384 := by simp [checker.gate.PAGE_SIZE]
  have hlim := hp.dataLimit
  simp only [Sfi.dataSize, hl.base, hl.guard] at hlim
  step*
  all_goals try (simp [Elsewhere]; done)
  have hlo : lo.val = x.val / 16384 := by
    rw [lo_post, cast_usize i1 (by scalar_tac), i1_post, hps]
  have hhi : hi.val = (x.val + len.val) / 16384 := by
    rw [hi_post, cast_usize i3 (by scalar_tac), i3_post, i2_post, hps]
  have hxw : x.val % 16384 = 0 := by simp_all
  have hlw : len.val % 16384 = 0 := by simp_all
  have hle : lo.val ≤ hi.val := by omega
  have hlen : hi.val ≤ g.own.length := by scalar_tac
  step with held_spec g.own lo hi hle hlen as ⟨had, hhad⟩
  step as ⟨i5, hi5⟩
  step with hok.unmap_eq g.host i5 len (by rw [hl.base]; scalar_tac)
    (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac) as ⟨did, h1, eun, hcells⟩
  step with hok.account_eq h1 as ⟨a, back, eacc, hmemb⟩
  step as ⟨a1, u1, u2, u3, u4, u5⟩
  step with note_spec g.own lo hi 0#u8 hle hlen as ⟨v, hv1, hv2, hv3⟩
  have hout : Elsewhere g.own.val v.val (x.val / 16384) ((x.val + len.val) / 16384) := by
    rw [← hlo, ← hhi]; exact ⟨hv1, hv3⟩
  refine ⟨fun y hr => by rw [hmemb, hcells y hr], hout, fun acct hk => ?_⟩
  obtain ⟨s1, s2⟩ := hk.account h1 a back eacc
  have sa := s1.trans (hk.unmap g.host i5 len _ h1 eun)
  have s6 := s2 a1
  have hown := owned_outside g.own.val v.val lo.val hi.val hle hlen ⟨hv1, hv3⟩
  have hnone := cnt_none v.val lo.val hi.val (fun j j1 j2 => by
    rw [hv2 j j1 j2]; rfl)
  refine ⟨by rw [s6.1, u1, sa.1], by rw [s6.2.2.2, u5, sa.2.2.2], by rw [s6.2.2.1, u3, sa.2.2.1],
    fun hw => ?_, fun _ => ?_⟩
  · unfold InLimit at *
    rw [s6.used_val, s6.limit_val, u4, u1, sa.used_val, sa.limit_val]
    omega
  · rw [s6.used_val, u4, sa.used_val]
    omega

/-- `new_object` does not panic and changes no memory. -/
theorem new_object_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) (g : Gate H) :
    Gate.new_object inst g ⦃ _ g' => g'.layout = g.layout ∧ mem g'.host = mem g.host ∧
      Uncounted inst g g' ⦄ := by
  unfold Gate.new_object
  obtain ⟨r, h', he, hm⟩ := hok.new_object g.host
  simp only [he]
  simp [hm]
  exact uncounted_host fun acct hk => hk.new_object _ _ _ he

/-- `map_object` does not panic. Outside the tenant's region it changes no
byte and no permission, whatever object, offset and access it is asked
for. Of its table it writes the pages of the range only. On the account
it changes neither the limit nor the mark of another object, the mark of
this object does not go down and, if it mapped, every byte of the object
that was asked for lies in a page that is counted; it does not pass the
limit; and what it takes and gives
back is the pages by which the mark went up, and the pages that were the
tenant's own and are no longer. -/
theorem map_object_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L)
    (x len obj off : U64) (w : Bool) :
    Gate.map_object inst g x len obj off w ⦃ b g' => g'.layout = g.layout ∧
      (∀ a : BitVec 64, ¬ Sfi.validAddr L a.toNat →
        (mem g'.host).cells a = (mem g.host).cells a) ∧
      g'.code = g.code ∧
      Elsewhere g.own.val g'.own.val (x.val / 16384) ((x.val + len.val) / 16384) ∧
      ∀ acct, AccountKept inst acct →
        (acct g'.host).limit = (acct g.host).limit ∧
        (acct g'.host).places = (acct g.host).places ∧
        (∀ j, j ≠ obj.val → (acct g'.host).marks.val[j]! = (acct g.host).marks.val[j]!) ∧
        ((acct g.host).marks.val[obj.val]!).val ≤ ((acct g'.host).marks.val[obj.val]!).val ∧
        (b = true →
          off.val + len.val ≤ 16384 * ((acct g'.host).marks.val[obj.val]!).val) ∧
        (InLimit (acct g.host) → InLimit (acct g'.host)) ∧
        (owned g.own.val ≤ (acct g.host).used.val →
          (acct g'.host).used.val + owned g.own.val +
              ((acct g.host).marks.val[obj.val]!).val =
            (acct g.host).used.val + owned g'.own.val +
              ((acct g'.host).marks.val[obj.val]!).val) ⦄ := by
  unfold Gate.map_object
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hps : checker.gate.PAGE_SIZE.val = 16384 := by simp [checker.gate.PAGE_SIZE]
  have hlim := hp.dataLimit
  simp only [Sfi.dataSize, hl.base, hl.guard] at hlim
  have hobj : checker.account.OBJECTS.val = 256 := by simp [checker.account.OBJECTS]
  have hmx : core.num.U64.MAX.val = 18446744073709551615 := rfl
  step*
  all_goals try (simp [Elsewhere]; done)
  have hlo : lo.val = x.val / 16384 := by
    rw [lo_post, cast_usize i2 (by scalar_tac), i2_post, hps]
  have hhi : hi.val = (x.val + len.val) / 16384 := by
    rw [hi_post, cast_usize i4 (by scalar_tac), i4_post, i3_post, hps]
  have hxw : x.val % 16384 = 0 := by simp_all
  have hlw : len.val % 16384 = 0 := by simp_all
  have hle : lo.val ≤ hi.val := by omega
  have hlen : hi.val ≤ g.own.length := by scalar_tac
  have hob : obj.val < 256 := by scalar_tac
  have how : off.val % 16384 = 0 := by simp_all
  step with hok.account_eq g.host as ⟨a, back, eacc, hmemb⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  rw [hps] at hi7
  step with reach_spec a obj i7 hob as ⟨b3, a1, r1, r2, r3, r4, r5, r6⟩
  split
  · rename_i hb3
    obtain ⟨r41, r42, r43⟩ := r4 hb3
    step with held_spec g.own lo hi hle hlen as ⟨had, hhad⟩
    step as ⟨i8, hi8⟩
    step with hok.map_object_eq (back a1) i8 len obj off w (by rw [hl.base]; scalar_tac)
      (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac) as ⟨did, h1, emo, hcells⟩
    step with hok.account_eq h1 as ⟨a2, back1, eacc2, hmemb2⟩
    step as ⟨a3, u1, u2, u3, u4, u5⟩
    step with note_spec g.own lo hi 0#u8 hle hlen as ⟨v, hv1, hv2, hv3⟩
    have hout : Elsewhere g.own.val v.val (x.val / 16384) ((x.val + len.val) / 16384) := by
      rw [← hlo, ← hhi]; exact ⟨hv1, hv3⟩
    refine ⟨fun y hr => by rw [hmemb2, hcells y hr, hmemb], hout, fun acct hk => ?_⟩
    obtain ⟨s1, s2⟩ := hk.account g.host a back eacc
    obtain ⟨s4, s5⟩ := hk.account h1 a2 back1 eacc2
    have s3 := s4.trans ((hk.map_object (back a1) i8 len obj off w _ h1 emo).trans (s2 a1))
    have s6 := s5 a3
    have hm' : (acct (back1 a3)).marks = a1.marks := by rw [s6.2.2.1, u3, s3.2.2.1]
    have hm0 : (acct g.host).marks = a.marks := s1.2.2.1.symm
    have hown := owned_outside g.own.val v.val lo.val hi.val hle hlen ⟨hv1, hv3⟩
    have hnone := cnt_none v.val lo.val hi.val (fun j j1 j2 => by
      rw [hv2 j j1 j2]; rfl)
    have hreach := r3.mp hb3
    refine ⟨by rw [s6.1, u1, s3.1, r1, s1.1], by rw [s6.2.2.2, u5, s3.2.2.2, r6, s1.2.2.2],
      fun j hj => by rw [hm', hm0]; exact r43 j hj,
      by rw [hm', hm0, r42]; omega, fun _ => by rw [hm', r42]; omega, fun hw => ?_,
      fun _ => ?_⟩
    · unfold InLimit at *
      rw [← s1.used_val, ← s1.limit_val] at hw
      rw [s6.used_val, s6.limit_val, u4, u1, s3.used_val, s3.limit_val, r1]
      omega
    · have := s1.used_val
      rw [s6.used_val, u4, s3.used_val, hm', hm0, r42, ← s1.used_val]
      omega
  · rename_i hb3
    have hf : b3 = false := by simpa using hb3
    have ha := r5 hf
    step with hok.over_eq (back a1) as ⟨h1, eover, hmo⟩
    refine ⟨fun y hr => by rw [hmo, hmemb], ⟨rfl, fun _ _ => rfl⟩, fun acct hk => ?_⟩
    obtain ⟨s1, s2⟩ := hk.account g.host a back eacc
    have s3 := ((hk.over (back a1) h1 eover).trans (s2 a1)).trans (ha ▸ s1)
    exact ⟨s3.1, s3.2.2.2, fun j _ => by rw [s3.2.2.1], by rw [s3.2.2.1], fun h => by simp at h,
      fun hw => by unfold InLimit at *; rw [s3.used_val, s3.limit_val]; exact hw,
      fun _ => by rw [s3.used_val, s3.2.2.1]⟩

/-- `image_size` does not panic. It has no effect. -/
theorem image_size_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) (g : Gate H) : Gate.image_size inst g ⦃ _ => True ⦄ := by
  unfold Gate.image_size
  obtain ⟨r, hr⟩ := hok.image_size g.host
  simp [hr]

/-- `read_image` does not panic. It changes no permission and no byte
outside the tenant's region, whatever part of the image it is asked for. -/
theorem read_image_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L)
    (x len off : U64) :
    Gate.read_image inst g x len off ⦃ _ g' => g'.layout = g.layout ∧
      (∀ a, (mem g'.host).perm a = (mem g.host).perm a) ∧
      (∀ a : BitVec 64, ¬ Sfi.validAddr L a.toNat →
        (mem g'.host).cells a = (mem g.host).cells a) ∧
      Uncounted inst g g' ⦄ := by
  unfold Gate.read_image
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hlim := hp.dataLimit
  simp only [Sfi.dataSize, hl.base, hl.guard] at hlim
  step*
  obtain ⟨r, h', he, hperm, hcells⟩ := hok.read_image g.host i1 len off
    (by rw [hl.base]; scalar_tac) (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac)
  simp only [he]
  simp
  exact ⟨hperm, hcells, uncounted_host fun acct hk => hk.read_image _ _ _ _ _ _ he⟩
  all_goals simp

/-- `clock` does not panic. It has no effect. -/
theorem clock_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) (g : Gate H) (which : U32) :
    Gate.clock inst g which ⦃ _ => True ⦄ := by
  unfold Gate.clock
  obtain ⟨r, hr⟩ := hok.clock g.host which
  simp [hr]

/-- `input` does not panic. It changes no permission and no byte outside
the tenant's region. -/
theorem input_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L)
    (x len : U64) :
    Gate.input inst g x len ⦃ _ g' => g'.layout = g.layout ∧
      (∀ a, (mem g'.host).perm a = (mem g.host).perm a) ∧
      (∀ a : BitVec 64, ¬ Sfi.validAddr L a.toNat →
        (mem g'.host).cells a = (mem g.host).cells a) ∧
      Uncounted inst g g' ⦄ := by
  unfold Gate.input
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hlim := hp.dataLimit
  simp only [Sfi.dataSize, hl.base, hl.guard] at hlim
  step*
  obtain ⟨r, h', he, hperm, hcells⟩ := hok.input g.host i1 len
    (by rw [hl.base]; scalar_tac) (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac)
  simp only [he]
  simp
  exact ⟨hperm, hcells, uncounted_host fun acct hk => hk.input _ _ _ _ _ he⟩
  all_goals simp

/-- `random` does not panic. It changes no permission and no byte outside
the tenant's region. -/
theorem random_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L)
    (x len : U64) :
    Gate.random inst g x len ⦃ _ g' => g'.layout = g.layout ∧
      (∀ a, (mem g'.host).perm a = (mem g.host).perm a) ∧
      (∀ a : BitVec 64, ¬ Sfi.validAddr L a.toNat →
        (mem g'.host).cells a = (mem g.host).cells a) ∧
      Uncounted inst g g' ⦄ := by
  unfold Gate.random
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hlim := hp.dataLimit
  simp only [Sfi.dataSize, hl.base, hl.guard] at hlim
  step*
  obtain ⟨b, h', he, hperm, hcells⟩ := hok.random g.host i1 len
    (by rw [hl.base]; scalar_tac) (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac)
  simp only [he]
  simp
  exact ⟨hperm, hcells, uncounted_host fun acct hk => hk.random _ _ _ _ _ he⟩
  all_goals simp

/-- `file` does not panic. Whatever the call on the tenant's files is, it
changes no permission and no byte outside the tenant's region. -/
theorem file_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L)
    (op : U32) (hd x len arg : U64) :
    Gate.file inst g op hd x len arg ⦃ _ g' => g'.layout = g.layout ∧
      (∀ a, (mem g'.host).perm a = (mem g.host).perm a) ∧
      (∀ a : BitVec 64, ¬ Sfi.validAddr L a.toNat →
        (mem g'.host).cells a = (mem g.host).cells a) ∧
      Uncounted inst g g' ⦄ := by
  unfold Gate.file
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hlim := hp.dataLimit
  simp only [Sfi.dataSize, hl.base, hl.guard] at hlim
  step*
  obtain ⟨r, h', he, hperm, hcells⟩ := hok.file g.host op hd i1 len arg
    (by rw [hl.base]; scalar_tac) (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac)
  simp only [he]
  simp
  exact ⟨hperm, hcells, uncounted_host fun acct hk => hk.file _ _ _ _ _ _ _ _ he⟩
  all_goals simp

/-- `net` does not panic. Whatever the call on the tenant's sockets is, it
changes no permission and no byte outside the tenant's region. -/
theorem net_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L)
    (op : U32) (hd x len arg : U64) :
    Gate.net inst g op hd x len arg ⦃ _ g' => g'.layout = g.layout ∧
      (∀ a, (mem g'.host).perm a = (mem g.host).perm a) ∧
      (∀ a : BitVec 64, ¬ Sfi.validAddr L a.toNat →
        (mem g'.host).cells a = (mem g.host).cells a) ∧
      Uncounted inst g g' ⦄ := by
  unfold Gate.net
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hlim := hp.dataLimit
  simp only [Sfi.dataSize, hl.base, hl.guard] at hlim
  step*
  obtain ⟨r, h', he, hperm, hcells⟩ := hok.net g.host op hd i1 len arg
    (by rw [hl.base]; scalar_tac) (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac)
  simp only [he]
  simp
  exact ⟨hperm, hcells, uncounted_host fun acct hk => hk.net _ _ _ _ _ _ _ _ he⟩
  all_goals simp

/-- `named` does not panic. Whatever the call on the tenant's files is, it
changes no permission and no byte outside the tenant's region. The host
layer's `named` is assumed for names only (`HostOk.named`): the proof goes
through because the gate has asked `one_name`. -/
theorem named_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L)
    (op : U32) (hd : U64) (nm other : Slice U8) (x len arg : U64) :
    Gate.named inst g op hd nm other x len arg ⦃ _ g' => g'.layout = g.layout ∧
      (∀ a, (mem g'.host).perm a = (mem g.host).perm a) ∧
      (∀ a : BitVec 64, ¬ Sfi.validAddr L a.toNat →
        (mem g'.host).cells a = (mem g.host).cells a) ∧
      Uncounted inst g g' ⦄ := by
  unfold Gate.named
  have hds : checker.DATA_SIZE.val = 4294967296 := by simp [checker.DATA_SIZE]
  have hlim := hp.dataLimit
  simp only [Sfi.dataSize, hl.base, hl.guard] at hlim
  split
  swap
  · simp
  step as ⟨i, hi⟩
  split
  swap
  · simp
  step with one_name_spec nm as ⟨b, hb⟩
  split
  swap
  · simp
  rename_i hbt
  have hnm : IsName nm.val := hb.mp hbt
  simp only [Slice.len]
  split
  · rename_i h0
    have hoth : other.val = [] := by
      have : other.val.length = 0 := by scalar_tac
      exact List.length_eq_zero_iff.mp this
    step as ⟨i2, hi2⟩
    obtain ⟨r, h', he, hperm, hcells⟩ := hok.named g.host op hd nm other i2 len arg hnm
      (Or.inl hoth) (by rw [hl.base]; scalar_tac)
      (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac)
    simp only [he]
    simp
    exact ⟨hperm, hcells, uncounted_host fun acct hk => hk.named _ _ _ _ _ _ _ _ _ _ he⟩
  · step with one_name_spec other as ⟨b1, hb1⟩
    split
    swap
    · simp
    rename_i hb1t
    step as ⟨i2, hi2⟩
    obtain ⟨r, h', he, hperm, hcells⟩ := hok.named g.host op hd nm other i2 len arg hnm
      (Or.inr (hb1.mp hb1t)) (by rw [hl.base]; scalar_tac)
      (by rw [hl.base]; simp only [Sfi.dataSize]; scalar_tac)
    simp only [he]
    simp
    exact ⟨hperm, hcells, uncounted_host fun acct hk => hk.named _ _ _ _ _ _ _ _ _ _ he⟩

/-- A computation that is followed by another returns a value only if it
returns one itself, with which the other returns that value. -/
theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (do let x ← m; f x) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis e k =>
    have hs : WP.spec (ok y : Result β) (fun _ => True) := by simp
    rw [← h] at hs
    simp at hs
  | div =>
    have hs : WP.spec (ok y : Result β) (fun _ => True) := by simp
    rw [← h] at hs
    simp at hs

theorem ok_pair_eq {α β : Type} {a a' : α} {b b' : β}
    (h : (ok (a, b) : Result (α × β)) = ok (a', b')) : a = a' ∧ b = b' :=
  Prod.mk.inj (Result.ok_injective h)

/-- The gate asks before it hands the host layer a name. Whenever `named`
returns, either the host layer was not called and nothing has changed, or
it was called once, with a name that is one name of a file (`IsName`) and
a second name that is one name or empty.

Nothing is assumed of the host layer here. `Gate::named` is the only
method of the gate that calls the host layer's `named`, and a gate is the
only way to the host layer for code without `unsafe`. So the host layer
gets no name of a file from untrusted code that is not one name: none with
a `/` in it, and none of `.`, `..` and `..namedfork`. -/
theorem named_asks {H : Type} {inst : Host H} {g g' : Gate H} (op : U32) (hd : U64)
    (nm other : Slice U8) (x len arg : U64) (r : Option U64)
    (h : Gate.named inst g op hd nm other x len arg = ok (r, g')) :
    (r = none ∧ g' = g) ∨
      (IsName nm.val ∧ (other.val = [] ∨ IsName other.val) ∧
        ∃ (a v : U64) (h' : H), g.layout.base + x = ok a ∧
          inst.named g.host op hd nm other a len arg = ok (v, h') ∧
          r = some v ∧ g' = { g with host := h' }) := by
  have no : ∀ {q : Result (Option U64 × Gate H)}, q = ok (none, g) → q = ok (r, g') →
      r = none ∧ g' = g := fun e1 e2 => by
    obtain ⟨e3, e4⟩ := ok_pair_eq (e1.symm.trans e2)
    exact ⟨e3.symm, e4.symm⟩
  unfold Gate.named at h
  split at h
  swap
  · exact Or.inl (no rfl h)
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  split at h
  swap
  · exact Or.inl (no rfl h)
  obtain ⟨b, hbe, h⟩ := bind_eq_ok h
  have hb := one_name_spec nm
  rw [hbe] at hb
  simp only [WP.spec_ok] at hb
  split at h
  swap
  · exact Or.inl (no rfl h)
  rename_i hbt
  have hnm : IsName nm.val := hb.mp hbt
  simp only [Slice.len] at h
  split at h
  · rename_i h0
    have hoth : other.val = [] := by
      have : other.val.length = 0 := by scalar_tac
      exact List.length_eq_zero_iff.mp this
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    obtain ⟨⟨v, h'⟩, hcall, h⟩ := bind_eq_ok h
    obtain ⟨e1, e2⟩ := ok_pair_eq h
    exact Or.inr ⟨hnm, Or.inl hoth, a, v, h', ha, hcall, e1.symm, e2.symm⟩
  · obtain ⟨b1, hb1e, h⟩ := bind_eq_ok h
    have hb1 := one_name_spec other
    rw [hb1e] at hb1
    simp only [WP.spec_ok] at hb1
    split at h
    swap
    · exact Or.inl (no rfl h)
    rename_i hb1t
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    obtain ⟨⟨v, h'⟩, hcall, h⟩ := bind_eq_ok h
    obtain ⟨e1, e2⟩ := ok_pair_eq h
    exact Or.inr ⟨hnm, Or.inr (hb1.mp hb1t), a, v, h', ha, hcall, e1.symm, e2.symm⟩

/-- `connect` does not panic and changes no memory. The host layer's
`connect` is assumed only for an address that a tenant may connect to
(`HostOk.connect`): the proof goes through because the gate has asked
`may_connect`. -/
theorem connect_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) (g : Gate H) (address : Array U8 4#usize) (port : U16)
    (kind : U64) :
    Gate.connect inst g address port kind ⦃ _ g' => g'.layout = g.layout ∧
      mem g'.host = mem g.host ∧ Uncounted inst g g' ⦄ := by
  unfold Gate.connect
  obtain ⟨n, hn⟩ := hok.network g.host
  obtain ⟨l, hlo⟩ := hok.loopback g.host
  simp only [hn, hlo, bind_tc_ok]
  step with may_connect_spec address n l as ⟨b, hb⟩
  split
  · rename_i hbt
    obtain ⟨r, h', he, hm⟩ := hok.connect g.host address port kind n l hn hlo (hb.mp hbt)
    simp only [he]
    simp [hm]
    exact uncounted_host fun acct hk => hk.connect _ _ _ _ _ _ he
  · simp

/-- The gate asks before it has the host layer connect. Whenever `connect`
returns, either the host layer was not asked to connect and nothing has
changed, or it was asked once, for an address that a tenant may connect to
(`MayConnect`) by what the host layer itself said of the network and the
loopback: there is a network, the address is neither "this network" (0)
nor one for many machines (224 and above), and it is the machine's own
loopback (127) only if that was allowed.

Nothing is assumed of the host layer here. `Gate::connect` is the only
method of the gate that calls the host layer's `connect`. So untrusted
code has the host layer connect nowhere else. -/
theorem connect_asks {H : Type} {inst : Host H} {g g' : Gate H}
    (address : Array U8 4#usize) (port : U16) (kind : U64) (r : Option U64)
    (h : Gate.connect inst g address port kind = ok (r, g')) :
    (r = none ∧ g' = g) ∨
      ∃ (n l : Bool) (v : U64) (h' : H), inst.network g.host = ok n ∧
        inst.loopback g.host = ok l ∧ MayConnect address.val[0]!.val n l ∧
        inst.connect g.host address port kind = ok (v, h') ∧
        r = some v ∧ g' = { g with host := h' } := by
  unfold Gate.connect at h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  obtain ⟨l, hlo, h⟩ := bind_eq_ok h
  obtain ⟨b, hbe, h⟩ := bind_eq_ok h
  have hb := may_connect_spec address n l
  rw [hbe] at hb
  simp only [WP.spec_ok] at hb
  split at h
  · rename_i hbt
    obtain ⟨⟨v, h'⟩, hcall, h⟩ := bind_eq_ok h
    obtain ⟨e1, e2⟩ := ok_pair_eq h
    exact Or.inr ⟨n, l, v, h', hn, hlo, hb.mp hbt, hcall, e1.symm, e2.symm⟩
  · obtain ⟨e1, e2⟩ := ok_pair_eq h
    exact Or.inl ⟨e1.symm, e2.symm⟩

/-- `wait` does not panic and changes no memory. -/
theorem wait_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) (g : Gate H) (ns : U64) (w : U32) :
    Gate.wait inst g ns w ⦃ g' => g'.layout = g.layout ∧ mem g'.host = mem g.host ∧
      Uncounted inst g g' ⦄ := by
  unfold Gate.wait
  obtain ⟨h', he, hm⟩ := hok.wait g.host ns w
  simp only [he]
  simp [hm]
  exact uncounted_host fun acct hk => hk.wait _ _ _ _ he

/-- `terminal` does not panic. It has no effect. -/
theorem terminal_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) (g : Gate H) :
    Gate.terminal inst g ⦃ _ => True ⦄ := by
  unfold Gate.terminal
  obtain ⟨r, hr⟩ := hok.terminal g.host
  simp [hr]

/-- `signals` does not panic and changes no memory. -/
theorem signals_spec {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) (g : Gate H) :
    Gate.signals inst g ⦃ _ g' => g'.layout = g.layout ∧ mem g'.host = mem g.host ∧
      Uncounted inst g g' ⦄ := by
  unfold Gate.signals
  obtain ⟨r, h', he, hm⟩ := hok.signals g.host
  simp only [he]
  simp [hm]
  exact uncounted_host fun acct hk => hk.signals _ _ _ he

/-! ## Any use of the gate -/

/-- Any number of calls of the gate's methods that can change it, with any
arguments. This is all that code without `unsafe` and outside the gate's
module can do to a gate. -/
inductive Calls {H : Type} (inst : Host H) : Gate H → Gate H → Prop where
  | refl (g : Gate H) : Calls inst g g
  | install {g g' g'' : Gate H} (a : U64) (w : U32) (b : Bool)
      (h : Gate.install inst g a w = ok (b, g')) (hr : Calls inst g' g'') : Calls inst g g''
  | write {g g' g'' : Gate H} (x v : U64) (b : Bool)
      (h : Gate.write inst g x v = ok (b, g')) (hr : Calls inst g' g'') : Calls inst g g''
  | output {g g' g'' : Gate H} (fd : U32) (x len : U64) (r : Option U64)
      (h : Gate.output inst g fd x len = ok (r, g')) (hr : Calls inst g' g'') : Calls inst g g''
  | map {g g' g'' : Gate H} (x len : U64) (b : Bool)
      (h : Gate.map inst g x len = ok (b, g')) (hr : Calls inst g' g'') : Calls inst g g''
  | unmap {g g' g'' : Gate H} (x len : U64) (b : Bool)
      (h : Gate.unmap inst g x len = ok (b, g')) (hr : Calls inst g' g'') : Calls inst g g''
  | new_object {g g' g'' : Gate H} (r : Option U64)
      (h : Gate.new_object inst g = ok (r, g')) (hr : Calls inst g' g'') : Calls inst g g''
  | map_object {g g' g'' : Gate H} (x len obj off : U64) (w b : Bool)
      (h : Gate.map_object inst g x len obj off w = ok (b, g')) (hr : Calls inst g' g'') :
      Calls inst g g''
  | read_image {g g' g'' : Gate H} (x len off : U64) (r : Option U64)
      (h : Gate.read_image inst g x len off = ok (r, g')) (hr : Calls inst g' g'') :
      Calls inst g g''
  | input {g g' g'' : Gate H} (x len : U64) (r : Option U64)
      (h : Gate.input inst g x len = ok (r, g')) (hr : Calls inst g' g'') : Calls inst g g''
  | wait {g g' g'' : Gate H} (ns : U64) (w : U32)
      (h : Gate.wait inst g ns w = ok g') (hr : Calls inst g' g'') : Calls inst g g''
  | signals {g g' g'' : Gate H} (r : U64)
      (h : Gate.signals inst g = ok (r, g')) (hr : Calls inst g' g'') : Calls inst g g''
  | random {g g' g'' : Gate H} (x len : U64) (b : Bool)
      (h : Gate.random inst g x len = ok (b, g')) (hr : Calls inst g' g'') : Calls inst g g''
  | file {g g' g'' : Gate H} (op : U32) (hd x len arg : U64) (r : Option U64)
      (h : Gate.file inst g op hd x len arg = ok (r, g')) (hr : Calls inst g' g'') :
      Calls inst g g''
  | net {g g' g'' : Gate H} (op : U32) (hd x len arg : U64) (r : Option U64)
      (h : Gate.net inst g op hd x len arg = ok (r, g')) (hr : Calls inst g' g'') :
      Calls inst g g''
  | named {g g' g'' : Gate H} (op : U32) (hd : U64) (nm other : Slice U8) (x len arg : U64)
      (r : Option U64)
      (h : Gate.named inst g op hd nm other x len arg = ok (r, g')) (hr : Calls inst g' g'') :
      Calls inst g g''
  | connect {g g' g'' : Gate H} (address : Array U8 4#usize) (port : U16) (kind : U64)
      (r : Option U64)
      (h : Gate.connect inst g address port kind = ok (r, g')) (hr : Calls inst g' g'') :
      Calls inst g g''

/-- Whatever is called on the gate: the layout stays, the code cache still
holds only what may be there, no permission outside the tenant's region has
changed, no byte outside the code cache and the tenant's region has
changed, and the entry slot is as it was. -/
theorem calls_keep {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) (hp : Placed L) {prog : Program} {g g' : Gate H}
    (hl : LayoutRel g.layout L) (hc : CodeOk prog L (mem g.host)) (h : Calls inst g g') :
    g'.layout = g.layout ∧ CodeOk prog L (mem g'.host) ∧
      (∀ b : BitVec 64, ¬ Sfi.validAddr L b.toNat →
        (mem g'.host).perm b = (mem g.host).perm b) ∧
      (∀ b : BitVec 64, ¬ inCode L b.toNat → ¬ Sfi.validAddr L b.toNat →
        (mem g'.host).cells b = (mem g.host).cells b) ∧
      (∀ i, i < 4 → (mem g'.host).cells (BitVec.ofNat 64 L.codeBase + BitVec.ofNat 64 i) =
        (mem g.host).cells (BitVec.ofNat 64 L.codeBase + BitVec.ofNat 64 i)) := by
  -- A byte of the entry slot is not a byte of the tenant's region.
  have hslot : ∀ i, i < 4 →
      ¬ Sfi.validAddr L (BitVec.ofNat 64 L.codeBase + BitVec.ofNat 64 i).toNat := by
    intro i hi
    apply SfiArm64.code_not_region hp.fits
    have h2 := hp.fits.code
    simp only [inCode, Sfi.codeSize, BitVec.toNat_add, BitVec.toNat_ofNat] at *
    omega
  induction h with
  | refl g => exact ⟨rfl, hc, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | install a w b h _ ih =>
    have hs := install_spec hok hl a w
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, -, hcase, -, -⟩ := hs
    rcases hcase with ⟨-, hns, hv, hw, hm, -⟩ | ⟨-, hm, -⟩
    · have hv' : Sfi.validPc L a.bv.toNat := by simpa using hv
      have hw' : Sfi.acceptsWord L a.bv.toNat w.bv = true := by simpa using hw
      obtain ⟨hc1, hp1, hcell1⟩ := SfiArm64.write32_code hp.fits hc hv' hw'
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hm ▸ hc1)
      refine ⟨i1.trans hlay, i2, fun b hr => ?_, fun b hb hr => ?_, fun i hi => ?_⟩
      · rw [i3 b hr, hm, hp1 b]
      · rw [i4 b hb hr, hm, hcell1 b hb]
      · -- the word written is not the entry slot
        rw [i5 i hi, hm]
        apply SfiArm64.cells_write32
        intro k hk heq
        have h2 := hp.fits.code
        have h4 := L.codeAligned
        obtain ⟨v1, v2, v3⟩ := hv
        have e := congrArg BitVec.toNat heq
        simp only [Sfi.codeSize, BitVec.toNat_add, BitVec.toNat_ofNat, UScalar.bv_toNat] at *
        omega
    · obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hm ▸ hc)
      exact ⟨i1.trans hlay, i2, fun b hr => by rw [i3 b hr, hm],
        fun b hb hr => by rw [i4 b hb hr, hm], fun i hi => by rw [i5 i hi, hm]⟩
  | write x v b h _ ih =>
    have hs := write_spec hok hl hp x v
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hperm, hcells, -⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hc.of_outside hp.fits hcells)
    exact ⟨i1.trans hlay, i2, fun b hr => by rw [i3 b hr, hperm b],
      fun b hb hr => by rw [i4 b hb hr, hcells b hr],
      fun i hi => by rw [i5 i hi, hcells _ (hslot i hi)]⟩
  | output fd x len r h _ ih =>
    have hs := output_spec hok hl hp fd x len
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hm, -⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hm ▸ hc)
    exact ⟨i1.trans hlay, i2, fun b hr => by rw [i3 b hr, hm],
      fun b hb hr => by rw [i4 b hb hr, hm], fun i hi => by rw [i5 i hi, hm]⟩
  | map x len b h _ ih =>
    have hs := map_spec hok hl hp x len
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hcells, -⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hc.of_outside hp.fits hcells)
    exact ⟨i1.trans hlay, i2,
      fun b hr => by rw [i3 b hr, SfiArm64.perm_of_cells (hcells b hr)],
      fun b hb hr => by rw [i4 b hb hr, hcells b hr],
      fun i hi => by rw [i5 i hi, hcells _ (hslot i hi)]⟩
  | unmap x len b h _ ih =>
    have hs := unmap_spec hok hl hp x len
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hcells, -⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hc.of_outside hp.fits hcells)
    exact ⟨i1.trans hlay, i2,
      fun b hr => by rw [i3 b hr, SfiArm64.perm_of_cells (hcells b hr)],
      fun b hb hr => by rw [i4 b hb hr, hcells b hr],
      fun i hi => by rw [i5 i hi, hcells _ (hslot i hi)]⟩

  | @new_object g1 _ _ r h _ ih =>
    have hs := new_object_spec hok g1
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hm, -⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hm ▸ hc)
    exact ⟨i1.trans hlay, i2, fun b hr => by rw [i3 b hr, hm],
      fun b hb hr => by rw [i4 b hb hr, hm], fun i hi => by rw [i5 i hi, hm]⟩
  | map_object x len obj off w b h _ ih =>
    have hs := map_object_spec hok hl hp x len obj off w
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hcells, -⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hc.of_outside hp.fits hcells)
    exact ⟨i1.trans hlay, i2,
      fun b hr => by rw [i3 b hr, SfiArm64.perm_of_cells (hcells b hr)],
      fun b hb hr => by rw [i4 b hb hr, hcells b hr],
      fun i hi => by rw [i5 i hi, hcells _ (hslot i hi)]⟩

  | read_image x len off r h _ ih =>
    have hs := read_image_spec hok hl hp x len off
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hperm, hcells, -⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hc.of_outside hp.fits hcells)
    exact ⟨i1.trans hlay, i2, fun b hr => by rw [i3 b hr, hperm b],
      fun b hb hr => by rw [i4 b hb hr, hcells b hr],
      fun i hi => by rw [i5 i hi, hcells _ (hslot i hi)]⟩

  | input x len r h _ ih =>
    have hs := input_spec hok hl hp x len
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hperm, hcells, -⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hc.of_outside hp.fits hcells)
    exact ⟨i1.trans hlay, i2, fun b hr => by rw [i3 b hr, hperm b],
      fun b hb hr => by rw [i4 b hb hr, hcells b hr],
      fun i hi => by rw [i5 i hi, hcells _ (hslot i hi)]⟩
  | random x len b h _ ih =>
    have hs := random_spec hok hl hp x len
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hperm, hcells, -⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hc.of_outside hp.fits hcells)
    exact ⟨i1.trans hlay, i2, fun b hr => by rw [i3 b hr, hperm b],
      fun b hb hr => by rw [i4 b hb hr, hcells b hr],
      fun i hi => by rw [i5 i hi, hcells _ (hslot i hi)]⟩
  | file op hd x len arg r h _ ih =>
    have hs := file_spec hok hl hp op hd x len arg
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hperm, hcells, -⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hc.of_outside hp.fits hcells)
    exact ⟨i1.trans hlay, i2, fun b hr => by rw [i3 b hr, hperm b],
      fun b hb hr => by rw [i4 b hb hr, hcells b hr],
      fun i hi => by rw [i5 i hi, hcells _ (hslot i hi)]⟩
  | net op hd x len arg r h _ ih =>
    have hs := net_spec hok hl hp op hd x len arg
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hperm, hcells, -⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hc.of_outside hp.fits hcells)
    exact ⟨i1.trans hlay, i2, fun b hr => by rw [i3 b hr, hperm b],
      fun b hb hr => by rw [i4 b hb hr, hcells b hr],
      fun i hi => by rw [i5 i hi, hcells _ (hslot i hi)]⟩
  | named op hd nm other x len arg r h _ ih =>
    have hs := named_spec hok hl hp op hd nm other x len arg
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hperm, hcells, -⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hc.of_outside hp.fits hcells)
    exact ⟨i1.trans hlay, i2, fun b hr => by rw [i3 b hr, hperm b],
      fun b hb hr => by rw [i4 b hb hr, hcells b hr],
      fun i hi => by rw [i5 i hi, hcells _ (hslot i hi)]⟩
  | @connect g1 _ _ address port kind r h _ ih =>
    have hs := connect_spec hok g1 address port kind
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hm, -⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hm ▸ hc)
    exact ⟨i1.trans hlay, i2, fun b hr => by rw [i3 b hr, hm],
      fun b hb hr => by rw [i4 b hb hr, hm], fun i hi => by rw [i5 i hi, hm]⟩
  | @signals g1 _ _ r h _ ih =>
    have hs := signals_spec hok g1
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, hm, -⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hm ▸ hc)
    exact ⟨i1.trans hlay, i2, fun b hr => by rw [i3 b hr, hm],
      fun b hb hr => by rw [i4 b hb hr, hm], fun i hi => by rw [i5 i hi, hm]⟩
  | @wait g1 _ _ ns w h _ ih =>
    have hs := wait_spec hok g1 ns w
    rw [h] at hs
    simp only [WP.spec_ok] at hs
    obtain ⟨hlay, hm, -⟩ := hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (hlay ▸ hl) (hm ▸ hc)
    exact ⟨i1.trans hlay, i2, fun b hr => by rw [i3 b hr, hm],
      fun b hb hr => by rw [i4 b hb hr, hm], fun i hi => by rw [i5 i hi, hm]⟩

/-! ## The count of memory, whatever is called -/

/-- From one state of a gate to a later one: the tenant's limit is as it
was, an account that was within its limit still is, the gate counts no
fewer pages of code memory, no memory object is counted less far, and the
sandboxes that the account has noted are the same. -/
def Counted {H : Type} (acct : H → Account) (g g' : Gate H) : Prop :=
  (acct g'.host).limit = (acct g.host).limit ∧
    (InLimit (acct g.host) → InLimit (acct g'.host)) ∧
    g.code.val ≤ g'.code.val ∧
    (∀ j : Nat, ((acct g.host).marks.val[j]!).val ≤ ((acct g'.host).marks.val[j]!).val) ∧
    (acct g'.host).places = (acct g.host).places

theorem Counted.trans {H : Type} {acct : H → Account} {g g' g'' : Gate H}
    (h1 : Counted acct g g') (h2 : Counted acct g' g'') : Counted acct g g'' :=
  ⟨h2.1.trans h1.1, fun hw => h2.2.1 (h1.2.1 hw), Nat.le_trans h1.2.2.1 h2.2.2.1,
    fun j => Nat.le_trans (h1.2.2.2.1 j) (h2.2.2.2.1 j), h2.2.2.2.2.trans h1.2.2.2.2⟩

theorem Uncounted.counted {H : Type} {inst : Host H} {acct : H → Account}
    (hk : AccountKept inst acct) {g g' : Gate H} (hu : Uncounted inst g g') :
    Counted acct g g' := by
  have s := hu.2.2 acct hk
  refine ⟨s.1, fun hw => ?_, by rw [hu.2.1], fun j => by rw [s.2.2.1], s.2.2.2⟩
  unfold InLimit at *
  rw [s.used_val, s.limit_val]
  exact hw

/-- Whatever is called on a gate, in any order and with any arguments: the
tenant's limit is as it was, and an account that was within its limit
still is. The gate gives no memory that takes a tenant past its limit, and
no call of it makes room by counting less: the pages of code memory it
counts do not go down, and no memory object is counted less far.

Assumed: the host layer keeps the account (`AccountKept`). -/
theorem calls_account {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) (hp : Placed L) {acct : H → Account}
    (hk : AccountKept inst acct) {g g' : Gate H} (hl : LayoutRel g.layout L)
    (h : Calls inst g g') : Counted acct g g' := by
  induction h with
  | refl g => exact ⟨rfl, id, Nat.le_refl _, fun _ => Nat.le_refl _, rfl⟩
  | install a w b h _ ih =>
    have hs := install_spec hok hl a w
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, -, -, hcode, hacc⟩ := hs
    obtain ⟨a1, ap, a2, a3, -⟩ := hacc acct hk
    exact Counted.trans ⟨a1, a3, hcode, fun j => by rw [a2], ap⟩ (ih (hlay ▸ hl))
  | write x v b h _ ih =>
    have hs := write_spec hok hl hp x v
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, -, -, hu⟩ := hs
    exact (hu.counted hk).trans (ih (hlay ▸ hl))
  | output fd x len r h _ ih =>
    have hs := output_spec hok hl hp fd x len
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, -, hu⟩ := hs
    exact (hu.counted hk).trans (ih (hlay ▸ hl))
  | map x len b h _ ih =>
    have hs := map_spec hok hl hp x len
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, -, hcode, -, -, hacc⟩ := hs
    obtain ⟨a1, ap, a2, a3, -⟩ := hacc acct hk
    exact Counted.trans ⟨a1, a3, by rw [hcode], fun j => by rw [a2], ap⟩ (ih (hlay ▸ hl))
  | unmap x len b h _ ih =>
    have hs := unmap_spec hok hl hp x len
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, -, hcode, -, hacc⟩ := hs
    obtain ⟨a1, ap, a2, a3, -⟩ := hacc acct hk
    exact Counted.trans ⟨a1, a3, by rw [hcode], fun j => by rw [a2], ap⟩ (ih (hlay ▸ hl))
  | @new_object g1 _ _ r h _ ih =>
    have hs := new_object_spec hok g1
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, -, hu⟩ := hs
    exact (hu.counted hk).trans (ih (hlay ▸ hl))
  | map_object x len obj off w b h _ ih =>
    have hs := map_object_spec hok hl hp x len obj off w
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, -, hcode, -, hacc⟩ := hs
    obtain ⟨a1, ap, m1, m2, -, a3, -⟩ := hacc acct hk
    refine Counted.trans ⟨a1, a3, by rw [hcode], fun j => ?_, ap⟩ (ih (hlay ▸ hl))
    by_cases hj : j = obj.val
    · rw [hj]; exact m2
    · rw [m1 j hj]
  | read_image x len off r h _ ih =>
    have hs := read_image_spec hok hl hp x len off
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, -, -, hu⟩ := hs
    exact (hu.counted hk).trans (ih (hlay ▸ hl))
  | input x len r h _ ih =>
    have hs := input_spec hok hl hp x len
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, -, -, hu⟩ := hs
    exact (hu.counted hk).trans (ih (hlay ▸ hl))
  | random x len b h _ ih =>
    have hs := random_spec hok hl hp x len
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, -, -, hu⟩ := hs
    exact (hu.counted hk).trans (ih (hlay ▸ hl))
  | file op hd x len arg r h _ ih =>
    have hs := file_spec hok hl hp op hd x len arg
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, -, -, hu⟩ := hs
    exact (hu.counted hk).trans (ih (hlay ▸ hl))
  | net op hd x len arg r h _ ih =>
    have hs := net_spec hok hl hp op hd x len arg
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, -, -, hu⟩ := hs
    exact (hu.counted hk).trans (ih (hlay ▸ hl))
  | named op hd nm other x len arg r h _ ih =>
    have hs := named_spec hok hl hp op hd nm other x len arg
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, -, -, hu⟩ := hs
    exact (hu.counted hk).trans (ih (hlay ▸ hl))
  | @connect g1 _ _ address port kind r h _ ih =>
    have hs := connect_spec hok g1 address port kind
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, -, hu⟩ := hs
    exact (hu.counted hk).trans (ih (hlay ▸ hl))
  | @signals g1 _ _ r h _ ih =>
    have hs := signals_spec hok g1
    rw [h] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨hlay, -, hu⟩ := hs
    exact (hu.counted hk).trans (ih (hlay ▸ hl))
  | @wait g1 _ _ ns w h _ ih =>
    have hs := wait_spec hok g1 ns w
    rw [h] at hs
    simp only [WP.spec_ok] at hs
    obtain ⟨hlay, -, hu⟩ := hs
    exact (hu.counted hk).trans (ih (hlay ▸ hl))

/-! ## The invariant after the gate -/

/-- The machine starts with the registers the gate gave, in the registers
the sandbox relies on, and at the address in the code-target register. -/
structure Started (s : State) (r : Start) : Prop where
  rt : greg s Sfi.RT = r.rt.bv
  rs : greg s Sfi.RS = r.rs.bv
  ra : greg s Sfi.RA = r.ra.bv
  rc : greg s Sfi.RC = r.rc.bv
  rb : greg s Sfi.RB = r.rb.bv
  lr : greg s Sfi.LR = r.rt.bv
  pc : s.pc = r.rt.bv

/-- The first entry into the sandbox. If the memory is laid out as the
invariant asks, and the machine starts with the registers `start` gave, the
invariant holds. -/
theorem start_inv {H : Type} {inst : Host H} {mem : H → Memory} {g : Gate H} {L : Sfi.Layout}
    (hl : LayoutRel g.layout L) (hp : Placed L) {prog : Program}
    (hm : MemOk L (mem g.host)) (hc : CodeOk prog L (mem g.host))
    {sp target : U64} {r : Start} (hstart : Gate.start inst g sp target = ok (some r))
    {s : State} (hmem : s.mem = mem g.host) (hs : Started s r) : Inv prog L s := by
  have h := start_spec inst hl hp sp target
  rw [hstart] at h
  simp only [WP.spec_ok] at h
  have hr := h r rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hmem ▸ hm, hmem ▸ hc⟩
  · rw [hs.rb]; simpa using hr.rb
  · rw [hs.rc]; simpa using hr.rc
  · rw [hs.ra]; simpa using hr.ra
  · rw [hs.rs]; simpa using hr.rs
  · rw [hs.rt]; simpa using hr.rt
  · rw [hs.lr]; simpa using hr.rt
  · rw [hs.pc]; simpa using hr.rt

/-- The machine goes on after an entry into the nucleus: the four registers
that the nucleus keeps are as they were in `s`, and the two code addresses
and the pc are the address `a` the gate gave. -/
structure Resumed (s s' : State) (a : U64) : Prop where
  rs : greg s' Sfi.RS = greg s Sfi.RS
  ra : greg s' Sfi.RA = greg s Sfi.RA
  rc : greg s' Sfi.RC = greg s Sfi.RC
  rb : greg s' Sfi.RB = greg s Sfi.RB
  rt : greg s' Sfi.RT = a.bv
  lr : greg s' Sfi.LR = a.bv
  pc : s'.pc = a.bv

/-- An entry into the nucleus and back. Sandboxed code enters the nucleus
in a state `s` that satisfies the invariant. Untrusted code then calls the
gate as it likes, and asks to go back into the sandbox with `resume`. If
`resume` agrees, and the machine goes on with the gate's memory at the
address `resume` gave, with the registers the nucleus keeps as they were,
the invariant holds again.

With `Resumed` proven of the entry code, this is `HooksKeep`, the
assumption of `rust_run_inv`. -/
theorem resume_inv {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    (hok : HostOk inst mem L) {g g' : Gate H} (hl : LayoutRel g.layout L) (hp : Placed L)
    {prog : Program} {s : State} (hi : Inv prog L s) (hmem : s.mem = mem g.host)
    (hcalls : Calls inst g g') {target a : U64}
    (hres : Gate.resume inst g' target = ok (some a))
    {s' : State} (hmem' : s'.mem = mem g'.host) (hs : Resumed s s' a) : Inv prog L s' := by
  obtain ⟨hlay, hc, hperm, -, -⟩ := calls_keep hok hp hl (hmem ▸ hi.code) hcalls
  have h := resume_spec inst (hlay ▸ hl) target
  rw [hres] at h
  simp only [WP.spec_ok] at h
  have hv : Sfi.validPc L a.bv.toNat := by simpa using (h a rfl).2
  refine ⟨hs.rb ▸ hi.rb, hs.rc ▸ hi.rc, hs.ra ▸ hi.ra, hs.rs ▸ hi.rs, hs.rt ▸ hv, hs.lr ▸ hv,
    hs.pc ▸ hv, ?_, hmem' ▸ hc⟩
  rw [hmem']
  exact (hmem ▸ hi.mem).of_outside hp.fits hperm

/-- info: 'CheckerProof.named_asks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms named_asks

/-- info: 'CheckerProof.connect_asks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms connect_asks

/-- info: 'CheckerProof.named_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms named_spec

/-- info: 'CheckerProof.connect_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms connect_spec

/-- info: 'CheckerProof.resume_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms resume_inv

/-- info: 'CheckerProof.start_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms start_inv

/-- info: 'CheckerProof.calls_account' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms calls_account

/-- info: 'CheckerProof.map_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms map_spec

/-- info: 'CheckerProof.unmap_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unmap_spec

/-- info: 'CheckerProof.map_object_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms map_object_spec

/-- info: 'CheckerProof.install_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms install_spec

end CheckerProof
