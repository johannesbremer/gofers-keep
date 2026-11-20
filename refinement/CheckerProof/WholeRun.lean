/-
  One theorem about a whole run: from the host's call of the prologue to
  the return to the host.

  The pieces are proven elsewhere: the memory setup (`setup_spec`), the
  prologue and the start code (`enter_run`), sandboxed code
  (`step_exec_safe`), the entry code (`entry_call`, `entry_return`), the
  gate (`calls_keep`, `resume_spec`), and the way out (`leave_run`,
  `exit_run`). Here they are put together.

  A run (`Run`) is any sequence of these moves (`Move`):
  * the machine executes an instruction, on the nucleus's page or in the
    code cache;
  * the handler runs: untrusted code calls the gate as it likes, and the
    handler returns an address the gate's `resume` gave, or 0;
  * a thread that stopped in sandboxed code (a fault, or a word that is no
    instruction) continues at the way out, or in sandboxed code at an
    address the gate's `resume` gave, so that the guest can be told;
  * the host overwrites `x18` while sandboxed code runs;
  * bytes of the tenant's region change while sandboxed code runs. This is
    memory that is mapped in more than one place: a store shows at all of
    them, and the engine's memory knows one place only.

  `run_good` says that every state of every run from the call of the
  prologue is `Good`: the machine is at a milestone, or it is on the
  nucleus's page and runs, by machine steps alone, to a milestone. The
  milestones (`Milestone`) are:
  * sandboxed code runs, and the invariant of the sandbox theorem holds;
  * sandboxed code has stopped;
  * the machine is at the call of the handler;
  * the machine is back in the host, with `sp` and the registers the
    calling convention wants kept as they were at the call (`Done`).

  `keep_run` starts from the Rust: a gate from `Gate::setup`, any calls on
  it, and the values of `Gate::start` as the arguments of the call.

  Assumed: the host layer (`HostOk`, `SetupOk`), what the moves say about
  the handler and the fault handler, and the engine's model of the CPU.
-/
import CheckerProof.Entry
import CheckerProof.Setup

open Aeneas Aeneas.Std Result

namespace CheckerProof

open Arm64 (State Memory Program Step Steps Perm)
open SfiArm64 (Fits Inv MemOk CodeOk Confined greg inCode Code CodeAt FrameAt SlotAt Mid StepsAt
  Within PageAt StackAt SavedAt saved Ready)
open checker.gate (Gate Host Start)

/-! ## The machine -/

/-- A step is taken from a running state. -/
theorem Step.running {prog : Program} {s s' : State} (h : Step prog s s') :
    s.status = .Running := by
  cases h <;> assumption

/-- Where no entry point is hooked, the machine's step is determined. -/
theorem step_det {prog : Program} {s a b : State} (hx : prog.externAt? s.pc = none)
    (h1 : Step prog s a) (h2 : Step prog s b) : a = b := by
  cases h1 with
  | exec _ f1 =>
    cases h2 with
    | exec _ f2 => rw [f1] at f2; cases f2; rfl
    | halt_unmapped _ f2 _ => rw [f1] at f2; cases f2
    | extern _ e2 _ _ => rw [hx] at e2; cases e2
    | extern_fault _ e2 _ => rw [hx] at e2; cases e2
  | halt_unmapped _ f1 _ =>
    cases h2 with
    | exec _ f2 => rw [f1] at f2; cases f2
    | halt_unmapped _ _ _ => rfl
    | extern _ e2 _ _ => rw [hx] at e2; cases e2
    | extern_fault _ e2 _ => rw [hx] at e2; cases e2
  | extern _ e1 _ _ => rw [hx] at e1; cases e1
  | extern_fault _ e1 _ => rw [hx] at e1; cases e1

/-- A machine step from a state with a path ahead of it follows the path. -/
theorem _root_.SfiArm64.StepsAt.follow {prog : Program} {P : BitVec 64 → Prop} {t u t' : State}
    (hx : prog.externAt? t.pc = none) (hp : StepsAt prog P t u) (h : Step prog t t') :
    t = u ∨ StepsAt prog P t' u := by
  cases hp with
  | refl => exact Or.inl rfl
  | step _ h1 h2 => exact Or.inr (step_det hx h h1 ▸ h2)

/-- The program of the sandbox theorem: the machine `prog`, with the entry
slot at `S` as an entry point of the nucleus. What happens at an entry point
is the nucleus's business; in the sandbox theorem it only marks the word
there as not the tenant's. -/
def slotProg (prog : Program) (S : BitVec 64) : Program :=
  { base := S, stubs := [("slot", 0)], externs := fun _ => some id, svc := prog.svc }

theorem slotProg_at (prog : Program) (S a : BitVec 64) :
    (slotProg prog S).externAt? a = if a = S then some id else none := by
  by_cases h : a = S
  · subst h
    simp [slotProg, Program.externAt?, Program.hookAtOff?]
  · simp [slotProg, Program.externAt?, Program.hookAtOff?, h]
    intro hc
    apply h
    apply BitVec.eq_of_toNat_eq
    have := a.isLt
    have := S.isLt
    omega

/-- A step of the machine at an address that is not the entry slot is a
step of the sandbox theorem's program. -/
theorem step_slotProg {prog : Program} {S : BitVec 64} (hn : ∀ a, prog.externAt? a = none)
    {s s' : State} (hS : s.pc ≠ S) (h : Step prog s s') : Step (slotProg prog S) s s' := by
  have hxS : (slotProg prog S).externAt? s.pc = none := by rw [slotProg_at]; simp [hS]
  cases h with
  | exec h_run h_fetch =>
    rename_i inst
    have e : (slotProg prog S).evalInst inst s = prog.evalInst inst s := rfl
    rw [← e]
    exact Step.exec h_run (by simpa only [Program.fetchMem, hn, hxS] using h_fetch)
  | halt_unmapped h_run h_fetch _ =>
    exact Step.halt_unmapped h_run (by simpa only [Program.fetchMem, hn, hxS] using h_fetch) hxS
  | extern _ e _ _ => rw [hn] at e; cases e
  | extern_fault _ e _ => rw [hn] at e; cases e

/-- The same bytes and permissions: the same entry slot. -/
theorem _root_.SfiArm64.SlotAt.congr {prog : Program} {S : BitVec 64} {m m' : Memory} (h : SlotAt prog S m)
    (hcells : ∀ i, i < 4 →
      m'.cells (S + BitVec.ofNat 64 i) = m.cells (S + BitVec.ofNat 64 i)) : SlotAt prog S m' := by
  refine ⟨h.aligned, ?_, ?_, h.nohook⟩
  · rw [← h.word]; exact SfiArm64.read32_congr hcells
  · refine (SfiArm64.allPerm_iff m' _ _ 4).mpr fun k hk => ?_
    rw [SfiArm64.perm_of_cells (hcells k hk)]
    exact (SfiArm64.allPerm_iff m _ _ 4).mp h.exec k hk

/-- The code cache holds what it held if its bytes are as they were. -/
theorem _root_.SfiArm64.CodeOk.of_code {L : Sfi.Layout} (hL : Fits L) {prog : Program} {m m' : Memory}
    (hc : CodeOk prog L m)
    (hcells : ∀ a : BitVec 64, inCode L a.toNat → m'.cells a = m.cells a) : CodeOk prog L m' := by
  intro a ha hx
  have : m'.read32 a = m.read32 a :=
    SfiArm64.read32_congr fun i hi => hcells _ (SfiArm64.inCode_add hL ha hi)
  rw [this]
  exact hc a ha hx

/-! ## One sandbox -/

/-- What a run is about: the host layer and the memory it stands for, the
layout, the machine, the handler's address, where `sp` points while
sandboxed code runs, and the values the prologue saved. -/
structure World (H : Type) where
  inst : Host H
  mem : H → Memory
  L : Sfi.Layout
  prog : Program
  Hd : BitVec 64
  F : BitVec 64
  vals : Nat → BitVec 64

namespace World

variable {H : Type} (W : World H)

/-- The entry slot: the first word of the code cache. -/
def S : BitVec 64 := BitVec.ofNat 64 W.L.codeBase

/-- The nucleus's page, 16384 bytes before the code cache. -/
def E : BitVec 64 := BitVec.ofNat 64 (W.L.codeBase - 16384)

/-- The program of the sandbox theorem. -/
def progS : Program := slotProg W.prog W.S

/-- What is assumed of a world.

* The host layer does what `HostOk` says.
* The layout is placed as the Rust `setup` checks.
* The machine has no hooked entry points: every address is fetched from
  memory.
* The nucleus's page and the 176 bytes of the nucleus's stack lie outside
  the code cache and the tenant's region.
* The handler and the host's return address are neither on the nucleus's
  page nor in the code cache. -/
structure Ok : Prop where
  host : HostOk W.inst W.mem W.L
  placed : Placed W.L
  below : 16384 ≤ W.L.codeBase
  nohooks : ∀ a, W.prog.externAt? a = none
  outE : Outside W.L W.E 180
  outF : Outside W.L W.F 176
  handler : ¬ inCode W.L W.Hd.toNat ∧ ¬ Within W.E 180 W.Hd
  ret : ¬ inCode W.L (W.vals 11).toNat ∧ ¬ Within W.E 180 (W.vals 11) ∧ W.vals 11 ≠ W.Hd

variable {W}

theorem Ok.S_toNat (hW : W.Ok) : W.S.toNat = W.L.codeBase := by
  have := hW.placed.fits.code
  simp only [Sfi.codeSize] at this
  simp only [S, BitVec.toNat_ofNat]
  omega

theorem Ok.slot_inCode (hW : W.Ok) {i : Nat} (hi : i < 4) :
    inCode W.L (W.S + BitVec.ofNat 64 i).toNat := by
  have := hW.placed.fits.code
  simp only [Sfi.codeSize] at this
  rw [SfiArm64.toNat_add_ofNat _ _ (by rw [hW.S_toNat]; omega), hW.S_toNat]
  simp only [inCode, Sfi.codeSize]
  omega

/-- The entry slot's branch leads to the start of the nucleus's page. -/
theorem Ok.slot_target (hW : W.Ok) : W.S + SfiArm64.slotOffset = W.E := by
  have h1 := hW.placed.fits.code
  have h2 := hW.below
  have hcs : Sfi.codeSize = 17179869184 := rfl
  have hS : W.S.toNat = W.L.codeBase := hW.S_toNat
  have hE : W.E.toNat = W.L.codeBase - 16384 := by
    simp only [E, BitVec.toNat_ofNat]; omega
  have ho : SfiArm64.slotOffset.toNat = 18446744073709535232 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hS, hE, ho]
  omega

/-- An address on the nucleus's page is not one of the code cache. -/
theorem Ok.page_not_code (hW : W.Ok) {a : BitVec 64} (h : Within W.E 180 a) :
    ¬ inCode W.L a.toNat := by
  obtain ⟨i, hi, rfl⟩ := h
  exact (hW.outE i hi).1

theorem progS_none {a : BitVec 64} (h : a ≠ W.S) : W.progS.externAt? a = none := by
  simp [progS, slotProg_at, h]

end World

/-! ## What holds while the sandbox is set up -/

/-- Memory and `sp` as they are from the first instruction of sandboxed code
to the way out: `sp` at the lowest 16 of the 176 bytes of stack, the host's
registers saved above them, the layout's permissions, a code cache with
only what may be there, and the nucleus's page and the entry slot in
place. -/
structure Base {H : Type} (W : World H) (t : State) : Prop where
  sp : t.sp = W.F
  mem : MemOk W.L t.mem
  code : CodeOk W.progS W.L t.mem
  page : PageAt W.prog W.E W.Hd t.mem
  slot : SlotAt W.prog W.S t.mem
  stack : StackAt W.F 176 t.mem
  saved : SavedAt W.F W.vals t.mem

/-- A change of memory inside the code cache and the tenant's region, which
leaves the entry slot alone, keeps the rest of `Base`. -/
theorem Base.congr {H : Type} {W : World H} (hW : W.Ok) {t t' : State} (hb : Base W t)
    (hsp : t'.sp = W.F) (hmem : MemOk W.L t'.mem) (hcode : CodeOk W.progS W.L t'.mem)
    (hcells : ∀ a : BitVec 64, ¬ inCode W.L a.toNat → ¬ Sfi.validAddr W.L a.toNat →
      t'.mem.cells a = t.mem.cells a)
    (hslot : ∀ i, i < 4 → t'.mem.cells (W.S + BitVec.ofNat 64 i) =
      t.mem.cells (W.S + BitVec.ofNat 64 i)) : Base W t' := by
  have hF : ∀ i, i < 176 → t'.mem.cells (W.F + BitVec.ofNat 64 i) =
      t.mem.cells (W.F + BitVec.ofNat 64 i) :=
    fun i hi => hcells _ (hW.outF i hi).1 (hW.outF i hi).2
  refine ⟨hsp, hmem, hcode, hb.page.congr fun i hi => hcells _ (hW.outE i hi).1 (hW.outE i hi).2,
    hb.slot.congr hslot, hb.stack.congr hF, fun i hi => ?_⟩
  rw [← hb.saved i hi]
  refine SfiArm64.read64_congr fun k hk => ?_
  rw [SfiArm64.add_ofNat_add]
  exact hF _ (by omega)

/-- A store into the 16 bytes at `sp` keeps `Base`. -/
theorem Base.store {H : Type} {W : World H} (hW : W.Ok) {t t' : State} (hb : Base W t)
    (hsp : t'.sp = W.F) (v : BitVec 64)
    (hm : t'.mem = t.mem.writeSized .X64 (W.F + 0#64) v) : Base W t' := by
  have hrest : ∀ a, (∀ i, i < 176 → a ≠ W.F + BitVec.ofNat 64 i) →
      t'.mem.cells a = t.mem.cells a := fun a ha => by
    rw [hm]
    exact SfiArm64.outside_write (F := W.F) t.mem (x := 0) v (by omega) ha
  obtain ⟨hmem, hcode⟩ := flags_store_keeps hW.placed hb.mem hb.code (hb.stack.frame (by omega)) v
  -- a byte of the entry slot is code, and not stack
  have hslot : ∀ i, i < 4 → t'.mem.cells (W.S + BitVec.ofNat 64 i) =
      t.mem.cells (W.S + BitVec.ofNat 64 i) := fun i hi => hrest _ fun k hk heq => by
    have h1 := hb.mem.code _ (hW.slot_inCode hi)
    rw [heq, hb.stack.rw k hk] at h1
    exact absurd h1 (by decide)
  refine ⟨hsp, hm ▸ hmem, hm ▸ hcode, hb.page.congr_stack hb.stack hrest, hb.slot.congr hslot,
    ?_, fun i hi => ?_⟩
  · rw [hm]; exact hb.stack.store _ _
  · rw [hm, ← hb.saved i hi]
    exact SfiArm64.slot_read_other hb.stack.fits _ (x := 0) v (by omega) (by omega) (by omega)

/-- The machine is back in the host: at the return address the prologue
saved, with `sp` where it was at the call, and with `x19` to `x30` and the
low halves of `v8` to `v15` as the prologue saved them. -/
structure Done {H : Type} (W : World H) (d : State) : Prop where
  run : d.status = .Running
  pc : d.pc = W.vals 11
  sp : d.sp = W.F + 176#64
  regs : ∀ k : Nat, 19 ≤ k → k < 31 → greg d k = W.vals (k - 19)
  vregs : ∀ i, i < 8 →
    d.readVReg128 (BitVec.ofNat 5 (8 + i)) = (W.vals (12 + i)).zeroExtend 128

/-- The states between the stretches of the nucleus's own code. -/
inductive Milestone {H : Type} (W : World H) : State → Prop where
  /-- Sandboxed code runs. -/
  | sandbox {t : State} (hrun : t.status = .Running) (hinv : Inv W.progS W.L t) (hb : Base W t) :
      Milestone W t
  /-- Sandboxed code has stopped: a fault, or a word that is no instruction.
  The registers the sandbox relies on are as the invariant asks. -/
  | stopped {t : State} (hst : t.status ≠ .Running) (hinv : Inv W.progS W.L t) (hb : Base W t) :
      Milestone W t
  /-- The entry code has called the handler. The registers the sandbox
  relies on are still what the invariant asks. -/
  | handler {c : State} (hrun : c.status = .Running) (hpc : c.pc = W.Hd) (hb : Base W c)
      (hlr : greg c 30 = W.E + 16#64) (hrb : (greg c Sfi.RB).toNat = W.L.base)
      (hrc : (greg c Sfi.RC).toNat = W.L.codeBase) (hra : Sfi.validAddr W.L (greg c Sfi.RA).toNat)
      (hrs : Sfi.validAddr W.L (greg c Sfi.RS).toNat) : Milestone W c
  /-- The machine is back in the host. -/
  | done {d : State} (h : Done W d) : Milestone W d

/-- At a milestone, or on the nucleus's page and on the way to one by
machine steps alone. -/
def Good {H : Type} (W : World H) (t : State) : Prop :=
  ∃ u, StepsAt W.prog (Within W.E 180) t u ∧ Milestone W u

/-! ## Runs -/

/-- What the handler does, as far as the machine sees it. It is a function
of the host's calling convention: it returns to its caller with `sp` and
`x25` to `x28` as they were. Untrusted code called the gate as it liked,
from `g` to `g'`, and memory is what the host layer then has. -/
structure Handled {H : Type} (W : World H) (c r : State) (g g' : Gate H) : Prop where
  layout : LayoutRel g.layout W.L
  before : c.mem = W.mem g.host
  calls : Calls W.inst g g'
  after : r.mem = W.mem g'.host
  run : r.status = .Running
  pc : r.pc = greg c 30
  sp : r.sp = c.sp
  rs : greg r Sfi.RS = greg c Sfi.RS
  ra : greg r Sfi.RA = greg c Sfi.RA
  rc : greg r Sfi.RC = greg c Sfi.RC
  rb : greg r Sfi.RB = greg c Sfi.RB

/-- What can happen between two states of a run. -/
inductive Move {H : Type} (W : World H) : State → State → Prop where
  /-- The machine executes an instruction on the nucleus's page or in the
  code cache. -/
  | step {s s' : State} (hat : Within W.E 180 s.pc ∨ inCode W.L s.pc.toNat)
      (h : Step W.prog s s') : Move W s s'
  /-- The host overwrites `x18` while sandboxed code runs. -/
  | host {s : State} (hin : inCode W.L s.pc.toNat) (v : BitVec 64) :
      Move W s { s with regs := s.regs.write 18#5 v }
  /-- Memory of the tenant's region changes while sandboxed code runs, in
  any way. Nothing outside the region changes. This stands for memory that
  is mapped in more than one place (`Gate::map_object`): a store through
  one place shows at the others, which a step of the engine does not do.
  All the places are in the region, because only the gate maps such
  memory, and it maps into the region only (`map_object_spec`). So a step
  of the real machine is a step of the engine and then this move. -/
  | share {s : State} (hin : inCode W.L s.pc.toNat) (m : Memory)
      (hcells : ∀ a : BitVec 64, ¬ Sfi.validAddr W.L a.toNat → m.cells a = s.mem.cells a) :
      Move W s { s with mem := m }
  /-- A thread that stopped in sandboxed code continues at the way out.
  This is the host's fault delivery and the fault handler, which asks the
  proven `in_code` about the pc. -/
  | fault {s : State} (hst : s.status ≠ .Running) (hin : inCode W.L s.pc.toNat) :
      Move W s { s with pc := W.E + 40#64, status := .Running }
  /-- A thread that stopped in sandboxed code continues in sandboxed code,
  at an address that the gate's `resume` gave: the fault is to be handed to
  the guest. The registers are as they were when it stopped. The address is
  that of a stub of translated code, which enters the nucleus as any block
  does. -/
  | refault {s : State} {g : Gate H} {target a : U64} (hst : s.status ≠ .Running)
      (hin : inCode W.L s.pc.toNat) (hl : LayoutRel g.layout W.L)
      (hres : Gate.resume W.inst g target = ok (some a)) :
      Move W s { s with pc := a.bv, status := .Running }
  /-- The handler returns an address that the gate's `resume` gave. -/
  | resume {c r : State} {g g' : Gate H} (hpc : c.pc = W.Hd) (hrun : c.status = .Running)
      (hh : Handled W c r g g') {target a : U64}
      (hres : Gate.resume W.inst g' target = ok (some a)) (hx0 : greg r 0 = a.bv) : Move W c r
  /-- The handler returns 0: the sandbox is to be left. -/
  | leave {c r : State} {g g' : Gate H} (hpc : c.pc = W.Hd) (hrun : c.status = .Running)
      (hh : Handled W c r g g') (hx0 : greg r 0 = 0#64) : Move W c r

/-- A run: any number of moves. -/
inductive Run {H : Type} (W : World H) : State → State → Prop where
  | refl (s : State) : Run W s s
  | move {s1 s2 s3 : State} (h1 : Move W s1 s2) (h2 : Run W s2 s3) : Run W s1 s3

/-! ## Each stretch of a run -/

theorem within_40 {E a : BitVec 64} (h : Within E 40 a) : Within E 180 a := by
  obtain ⟨i, hi, e⟩ := h
  exact ⟨i, by omega, e⟩

/-- `Base` is about memory and `sp` only. -/
theorem Base.of_eq {H : Type} {W : World H} {t t' : State} (hb : Base W t) (hsp : t'.sp = t.sp)
    (hmem : t'.mem = t.mem) : Base W t' :=
  ⟨hsp.trans hb.sp, hmem ▸ hb.mem, hmem ▸ hb.code, hmem ▸ hb.page, hmem ▸ hb.slot,
    hmem ▸ hb.stack, hmem ▸ hb.saved⟩

/-- One instruction of sandboxed code: the sandbox theorem. The state after
it is a milestone again, and the step is confined. -/
theorem sandbox_step {H : Type} {W : World H} (hW : W.Ok) {t t' : State}
    (hinv : Inv W.progS W.L t) (hb : Base W t) (hS : t.pc ≠ W.S) (h : Step W.prog t t') :
    Milestone W t' ∧ Confined W.L t t' := by
  have hs : Step W.progS t t' := step_slotProg hW.nohooks hS h
  obtain ⟨hinv', hc⟩ := SfiArm64.step_exec_safe hW.placed.fits hinv (World.progS_none hS) hs
  have hb' : Base W t' := hb.congr hW (hc.sp.trans hb.sp) hinv'.mem hinv'.code
    (fun a _ hr => hc.cells a hr)
    (fun i hi => hc.cells _ (SfiArm64.code_not_region hW.placed.fits (hW.slot_inCode hi)))
  by_cases hr : t'.status = .Running
  · exact ⟨.sandbox hr hinv' hb', hc⟩
  · exact ⟨.stopped hr hinv' hb', hc⟩

/-- Sandboxed code jumps to the entry slot: the machine runs the entry code
to the call of the handler. -/
theorem sandbox_enter {H : Type} {W : World H} (hW : W.Ok) {t : State}
    (hrun : t.status = .Running) (hinv : Inv W.progS W.L t) (hb : Base W t) (hS : t.pc = W.S) :
    ∃ s1 c, Step W.prog t s1 ∧ StepsAt W.prog (Within W.E 180) s1 c ∧ Milestone W c := by
  obtain ⟨s1, c, hstep, hpath, hcrun, hcpc, hcsp, hclr, hcregs, ⟨v, hcmem⟩, -, -⟩ :=
    SfiArm64.entry_call hrun hS hW.slot_target hb.slot hb.sp hb.page.entry
      (hb.stack.frame (by omega))
  refine ⟨s1, c, hstep, hpath.mono fun a h => within_40 h,
    .handler hcrun hcpc (hb.store hW hcsp v hcmem) hclr ?_ ?_ ?_ ?_⟩
  · rw [hcregs Sfi.RB (by decide) (by decide) (by decide)]; exact hinv.rb
  · rw [hcregs Sfi.RC (by decide) (by decide) (by decide)]; exact hinv.rc
  · rw [hcregs Sfi.RA (by decide) (by decide) (by decide)]; exact hinv.ra
  · rw [hcregs Sfi.RS (by decide) (by decide) (by decide)]; exact hinv.rs

/-- The way out: from its first instruction the machine arrives in the
host, with the registers the prologue saved. -/
theorem exit_done {H : Type} {W : World H} {e : State} (hrun : e.status = .Running)
    (hpc : e.pc = W.E + 40#64) (hb : Base W e) :
    ∃ d, StepsAt W.prog (Within W.E 180) e d ∧ Milestone W d := by
  obtain ⟨d, hst, hdrun, hdpc, hdsp, -, hreg, -, hv⟩ :=
    SfiArm64.exit_run hrun hpc hb.page.exit hb.sp hb.stack
  refine ⟨d, hst.mono fun a h => h.shift (x := 40) (by omega), .done ⟨hdrun, ?_, hdsp, ?_, ?_⟩⟩
  · rw [hdpc]; exact hb.saved 11 (by omega)
  · intro k h19 hk
    rw [hreg k h19 hk]
    exact hb.saved (k - 19) (by omega)
  · intro i hi
    rw [hv i hi]
    have := hb.saved (12 + i) (by omega)
    rw [show 16 + 8 * (12 + i) = 112 + 8 * i by omega] at this
    rw [this]

/-- Whatever untrusted code called on the gate, memory and `sp` are still
as `Base` says when the handler returns. -/
theorem handler_base {H : Type} {W : World H} (hW : W.Ok) {c r : State} {g g' : Gate H}
    (hb : Base W c) (hh : Handled W c r g g') : Base W r ∧ g'.layout = g.layout := by
  obtain ⟨hlay, hcode, hperm, hcells, hslot⟩ :=
    calls_keep hW.host hW.placed hh.layout (hh.before ▸ hb.code) hh.calls
  refine ⟨hb.congr hW (hh.sp.trans hb.sp) ?_ (hh.after ▸ hcode) ?_ ?_, hlay⟩
  · exact hb.mem.of_outside hW.placed.fits fun a ha => by
      rw [hh.after, hh.before]; exact hperm a ha
  · intro a hc hr
    rw [hh.after, hh.before]; exact hcells a hc hr
  · intro i hi
    rw [hh.after, hh.before]; exact hslot i hi

/-- At its return the handler is at the instruction of the entry code
behind the call. -/
theorem handler_mid {H : Type} {W : World H} {c r : State} {g g' : Gate H}
    (hlr : greg c 30 = W.E + 16#64) (hh : Handled W c r g g') (hbr : Base W r) :
    Mid W.prog W.E W.Hd W.F 4 r :=
  ⟨hh.run, by rw [hh.pc, hlr], hbr.sp, hbr.page.entry, hbr.stack.frame (by omega)⟩

/-- The handler returns an address from the gate's `resume`: the machine
runs the rest of the entry code and arrives in sandboxed code, with the
invariant. -/
theorem handler_resume {H : Type} {W : World H} (hW : W.Ok) {c r : State} {g g' : Gate H}
    (hb : Base W c) (hlr : greg c 30 = W.E + 16#64) (hrb : (greg c Sfi.RB).toNat = W.L.base)
    (hrc : (greg c Sfi.RC).toNat = W.L.codeBase)
    (hra : Sfi.validAddr W.L (greg c Sfi.RA).toNat)
    (hrs : Sfi.validAddr W.L (greg c Sfi.RS).toNat) (hh : Handled W c r g g')
    {target a : U64} (hres : Gate.resume W.inst g' target = ok (some a))
    (hx0 : greg r 0 = a.bv) :
    ∃ s', StepsAt W.prog (Within W.E 180) r s' ∧ Milestone W s' := by
  obtain ⟨hbr, hlay⟩ := handler_base hW hb hh
  have hsp := resume_spec W.inst (hlay ▸ hh.layout) target
  rw [hres] at hsp
  simp only [WP.spec_ok] at hsp
  have hv : Sfi.validPc W.L (greg r 0).toNat := by
    rw [hx0]; simpa using (hsp a rfl).2
  have hne : greg r 0 ≠ 0#64 := by
    intro h0
    have h1 := hv.1
    rw [h0] at h1
    have := hW.placed.fits.codePos
    simp at h1
    omega
  obtain ⟨s', hst, hrun', hpc', hsp', h24, h30, hregs, hmem⟩ :=
    SfiArm64.entry_return (handler_mid hlr hh hbr) hne
  refine ⟨s', hst.mono fun a h => within_40 h, .sandbox hrun' ?_ (hbr.of_eq (hsp'.trans hbr.sp.symm) hmem)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hmem ▸ hbr.mem, hmem ▸ hbr.code⟩
  · rw [hregs Sfi.RB (by decide) (by decide) (by decide) (by decide), hh.rb]; exact hrb
  · rw [hregs Sfi.RC (by decide) (by decide) (by decide) (by decide), hh.rc]; exact hrc
  · rw [hregs Sfi.RA (by decide) (by decide) (by decide) (by decide), hh.ra]; exact hra
  · rw [hregs Sfi.RS (by decide) (by decide) (by decide) (by decide), hh.rs]; exact hrs
  · show Sfi.validPc W.L (greg s' 24).toNat
    rw [h24]; exact hv
  · show Sfi.validPc W.L (greg s' 30).toNat
    rw [h30]; exact hv
  · rw [hpc']; exact hv

/-- The handler returns 0: the machine runs to the way out and through it,
and arrives in the host. -/
theorem handler_leave {H : Type} {W : World H} (hW : W.Ok) {c r : State} {g g' : Gate H}
    (hb : Base W c) (hlr : greg c 30 = W.E + 16#64) (hh : Handled W c r g g')
    (hx0 : greg r 0 = 0#64) :
    ∃ d, StepsAt W.prog (Within W.E 180) r d ∧ Milestone W d := by
  obtain ⟨hbr, -⟩ := handler_base hW hb hh
  obtain ⟨e, hst1, herun, hepc, hesp, hemem⟩ := SfiArm64.leave_run (handler_mid hlr hh hbr) hx0
  obtain ⟨d, hst2, hd⟩ := exit_done herun hepc (hbr.of_eq (hesp.trans hbr.sp.symm) hemem)
  exact ⟨d, (hst1.mono fun a h => within_40 h).trans hst2, hd⟩

/-! ## Every move keeps `Good` -/

theorem move_good {H : Type} {W : World H} (hW : W.Ok) {t t' : State} (hg : Good W t)
    (hm : Move W t t') : Good W t' := by
  obtain ⟨u, hpath, hmile⟩ := hg
  cases hm with
  | step hat h =>
    rcases hpath.follow (hW.nohooks _) h with rfl | hrest
    · cases hmile with
      | sandbox hrun hinv hb =>
        by_cases hS : t.pc = W.S
        · obtain ⟨s1, c, hstep, hp, hc⟩ := sandbox_enter hW hrun hinv hb hS
          have := step_det (hW.nohooks _) h hstep
          subst this
          exact ⟨c, hp, hc⟩
        · exact ⟨t', .refl _, (sandbox_step hW hinv hb hS h).1⟩
      | stopped hst _ _ => exact absurd (Step.running h) hst
      | handler _ hpc _ _ _ _ _ _ =>
        rw [hpc] at hat
        exact absurd hat (by simp [hW.handler.1, hW.handler.2])
      | done hd =>
        rw [hd.pc] at hat
        exact absurd hat (by simp [hW.ret.1, hW.ret.2.1])
    · exact ⟨u, hrest, hmile⟩
  | host hin v =>
    cases hpath with
    | step hp _ _ => exact absurd hin (hW.page_not_code hp)
    | refl =>
      cases hmile with
      | sandbox hrun hinv hb =>
        exact ⟨_, .refl _, .sandbox hrun (SfiArm64.host_inv hinv v) (hb.of_eq rfl rfl)⟩
      | stopped hst hinv hb =>
        exact ⟨_, .refl _, .stopped hst (SfiArm64.host_inv hinv v) (hb.of_eq rfl rfl)⟩
      | handler _ hpc _ _ _ _ _ _ => rw [hpc] at hin; exact absurd hin hW.handler.1
      | done hd => rw [hd.pc] at hin; exact absurd hin hW.ret.1
  | share hin m hcells =>
    have hfits := hW.placed.fits
    cases hpath with
    | step hp _ _ => exact absurd hin (hW.page_not_code hp)
    | refl =>
      -- neither the invariant nor `Base` rests on a byte of the region
      have keep : Inv W.progS W.L t → Base W t →
          Inv W.progS W.L { t with mem := m } ∧ Base W { t with mem := m } := fun hinv hb => by
        have hmem : MemOk W.L m :=
          hinv.mem.of_outside hfits fun a ha => SfiArm64.perm_of_cells (hcells a ha)
        have hcode : CodeOk W.progS W.L m := hinv.code.of_outside hfits hcells
        exact ⟨⟨hinv.rb, hinv.rc, hinv.ra, hinv.rs, hinv.rt, hinv.lr, hinv.pc, hmem, hcode⟩,
          hb.congr hW hb.sp hmem hcode (fun a _ hr => hcells a hr)
            (fun i hi => hcells _ (SfiArm64.code_not_region hfits (hW.slot_inCode hi)))⟩
      cases hmile with
      | sandbox hrun hinv hb =>
        exact ⟨_, .refl _, .sandbox hrun (keep hinv hb).1 (keep hinv hb).2⟩
      | stopped hst hinv hb =>
        exact ⟨_, .refl _, .stopped hst (keep hinv hb).1 (keep hinv hb).2⟩
      | handler _ hpc _ _ _ _ _ _ => rw [hpc] at hin; exact absurd hin hW.handler.1
      | done hd => rw [hd.pc] at hin; exact absurd hin hW.ret.1
  | fault hst hin =>
    cases hpath with
    | step _ h1 _ => exact absurd (Step.running h1) hst
    | refl =>
      cases hmile with
      | sandbox hrun _ _ => exact absurd hrun hst
      | stopped _ _ hb => exact exit_done rfl rfl (hb.of_eq rfl rfl)
      | handler hrun _ _ _ _ _ _ _ => exact absurd hrun hst
      | done hd => exact absurd hd.run hst
  | refault hst hin hl hres =>
    rename_i g target a
    cases hpath with
    | step _ h1 _ => exact absurd (Step.running h1) hst
    | refl =>
      cases hmile with
      | sandbox hrun _ _ => exact absurd hrun hst
      | stopped _ hinv hb =>
        -- the gate's address is one of the code cache
        have hsp := resume_spec W.inst hl target
        rw [hres] at hsp
        simp only [WP.spec_ok] at hsp
        have hv : Sfi.validPc W.L a.bv.toNat := by simpa using (hsp a rfl).2
        exact ⟨_, .refl _, .sandbox rfl
          ⟨hinv.rb, hinv.rc, hinv.ra, hinv.rs, hinv.rt, hinv.lr, hv, hinv.mem, hinv.code⟩
          (hb.of_eq rfl rfl)⟩
      | handler hrun _ _ _ _ _ _ _ => exact absurd hrun hst
      | done hd => exact absurd hd.run hst
  | resume hpc hrun hh hres hx0 =>
    cases hpath with
    | step hp _ _ => rw [hpc] at hp; exact absurd hp hW.handler.2
    | refl =>
      cases hmile with
      | sandbox _ hinv _ =>
        have : inCode W.L t.pc.toNat := ⟨hinv.pc.1, hinv.pc.2.1⟩
        rw [hpc] at this
        exact absurd this hW.handler.1
      | stopped hst _ _ => exact absurd hrun hst
      | handler _ _ hb hlr hrb hrc hra hrs =>
        exact handler_resume hW hb hlr hrb hrc hra hrs hh hres hx0
      | done hd => exact absurd (hd.pc.symm.trans hpc) hW.ret.2.2
  | leave hpc hrun hh hx0 =>
    cases hpath with
    | step hp _ _ => rw [hpc] at hp; exact absurd hp hW.handler.2
    | refl =>
      cases hmile with
      | sandbox _ hinv _ =>
        have : inCode W.L t.pc.toNat := ⟨hinv.pc.1, hinv.pc.2.1⟩
        rw [hpc] at this
        exact absurd this hW.handler.1
      | stopped hst _ _ => exact absurd hrun hst
      | handler _ _ hb hlr _ _ _ _ => exact handler_leave hW hb hlr hh hx0
      | done hd => exact absurd (hd.pc.symm.trans hpc) hW.ret.2.2

/-- Every state of a run from a good state is good. -/
theorem run_good {H : Type} {W : World H} (hW : W.Ok) {s t : State} (hg : Good W s)
    (hr : Run W s t) : Good W t := by
  induction hr with
  | refl s => exact hg
  | move h1 _ ih => exact ih (move_good hW hg h1)

/-! ## What `Good` says -/

/-- Where the machine is: on the nucleus's page, in the code cache, at the
handler, or back in the host. -/
theorem Good.pc {H : Type} {W : World H} {t : State} (hg : Good W t) :
    Within W.E 180 t.pc ∨ inCode W.L t.pc.toNat ∨ t.pc = W.Hd ∨ Done W t := by
  obtain ⟨u, hpath, hmile⟩ := hg
  cases hpath with
  | step hp _ _ => exact Or.inl hp
  | refl =>
    cases hmile with
    | sandbox _ hinv _ => exact Or.inr (Or.inl ⟨hinv.pc.1, hinv.pc.2.1⟩)
    | stopped _ hinv _ => exact Or.inr (Or.inl ⟨hinv.pc.1, hinv.pc.2.1⟩)
    | handler _ hpc _ _ _ _ _ _ => exact Or.inr (Or.inr (Or.inl hpc))
    | done hd => exact Or.inr (Or.inr (Or.inr hd))

/-- While sandboxed code runs, the invariant of the sandbox theorem holds,
and `sp` is on the nucleus's stack. -/
theorem Good.sandbox {H : Type} {W : World H} (hW : W.Ok) {t : State} (hg : Good W t)
    (hin : inCode W.L t.pc.toNat) (hrun : t.status = .Running) :
    Inv W.progS W.L t ∧ Base W t := by
  obtain ⟨u, hpath, hmile⟩ := hg
  cases hpath with
  | step hp _ _ => exact absurd hin (hW.page_not_code hp)
  | refl =>
    cases hmile with
    | sandbox _ hinv hb => exact ⟨hinv, hb⟩
    | stopped hst _ _ => exact absurd hrun hst
    | handler _ hpc _ _ _ _ _ _ => rw [hpc] at hin; exact absurd hin hW.handler.1
    | done hd => rw [hd.pc] at hin; exact absurd hin hW.ret.1

/-- An instruction of sandboxed code changes no byte and no permission
outside the tenant's region, and neither `x18` nor `sp`. -/
theorem Good.confined {H : Type} {W : World H} (hW : W.Ok) {t t' : State} (hg : Good W t)
    (hin : inCode W.L t.pc.toNat) (hS : t.pc ≠ W.S) (h : Step W.prog t t') :
    Confined W.L t t' := by
  obtain ⟨hinv, hb⟩ := hg.sandbox hW hin (Step.running h)
  exact (sandbox_step hW hinv hb hS h).2

/-- At the host's return address the machine is back in the host as `Done`
says. -/
theorem Good.returned {H : Type} {W : World H} (hW : W.Ok) {t : State} (hg : Good W t)
    (hpc : t.pc = W.vals 11) : Done W t := by
  obtain ⟨u, hpath, hmile⟩ := hg
  cases hpath with
  | step hp _ _ => rw [hpc] at hp; exact absurd hp hW.ret.2.1
  | refl =>
    cases hmile with
    | sandbox _ hinv _ =>
      have : inCode W.L t.pc.toNat := ⟨hinv.pc.1, hinv.pc.2.1⟩
      rw [hpc] at this
      exact absurd this hW.ret.1
    | stopped _ hinv _ =>
      have : inCode W.L t.pc.toNat := ⟨hinv.pc.1, hinv.pc.2.1⟩
      rw [hpc] at this
      exact absurd this hW.ret.1
    | handler _ hpc' _ _ _ _ _ _ => exact absurd (hpc.symm.trans hpc') hW.ret.2.2
    | done hd => exact hd

/-! ## The start -/

/-- The call of the prologue. The host calls it with the values of the
gate's `start` in `x0` to `x4`, with 176 bytes of stack below `sp`, on memory
that is set up. Then the state is good: the machine runs the prologue and
the start code and arrives in sandboxed code with the invariant. -/
theorem start_good {H : Type} {W : World H} (hW : W.Ok) {s0 : State}
    (hrun : s0.status = .Running) (hpc : s0.pc = W.E + 104#64) (hsp : s0.sp = W.F + 176#64)
    (hstack : StackAt W.F 176 s0.mem) (hvals : W.vals = saved s0)
    (hmem : MemOk W.L s0.mem) (hcode : CodeOk W.progS W.L s0.mem)
    (hpage : PageAt W.prog W.E W.Hd s0.mem) (hslot : SlotAt W.prog W.S s0.mem)
    {r : Start} (hr : StartOk W.L r)
    (h0 : greg s0 0 = r.rt.bv) (h1 : greg s0 1 = r.rs.bv) (h2 : greg s0 2 = r.ra.bv)
    (h3 : greg s0 3 = r.rc.bv) (h4 : greg s0 4 = r.rb.bv) : Good W s0 := by
  obtain ⟨t, hst, hrunt, hpct, hspt, ht, hs, ha, hc, hb, hl, hstackt, hsaved, hpaget, hrest⟩ :=
    SfiArm64.enter_run hrun hpc hpage hsp hstack
  -- a byte of the guard zone or of the code cache is not a byte of the stack
  have guardB : ∀ a : BitVec 64, SfiArm64.inGuardZone W.L a.toNat →
      t.mem.cells a = s0.mem.cells a := fun a ha => hrest a fun i hi heq => by
    have h := (hmem.guard a ha).1
    rw [heq, hstack.rw i hi] at h
    exact absurd h (by decide)
  have codeB : ∀ a : BitVec 64, inCode W.L a.toNat → t.mem.cells a = s0.mem.cells a :=
    fun a ha => hrest a fun i hi heq => by
      have h := hmem.code a ha
      rw [heq, hstack.rw i hi] at h
      exact absurd h (by decide)
  have hv : Sfi.validPc W.L r.rt.bv.toNat := by simpa using hr.rt
  have base : Base W t :=
    ⟨hspt, ⟨fun a ha => by rw [SfiArm64.perm_of_cells (guardB a ha)]; exact hmem.guard a ha,
        fun a ha => by rw [SfiArm64.perm_of_cells (codeB a ha)]; exact hmem.code a ha⟩,
      hcode.of_code hW.placed.fits codeB, hpaget,
      hslot.congr fun i hi => codeB _ (hW.slot_inCode hi), hstackt, hvals ▸ hsaved⟩
  refine ⟨t, hst, .sandbox hrunt ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, base.mem, base.code⟩ base⟩
  · rw [hb, h4]; simpa using hr.rb
  · rw [hc, h3]; simpa using hr.rc
  · rw [ha, h2]; simpa using hr.ra
  · rw [hs, h1]; simpa using hr.rs
  · rw [ht, h0]; exact hv
  · rw [hl, h0]; exact hv
  · rw [hpct, h0]; exact hv

/-! ## From the Rust -/

/-- The world of a sandbox that the Rust `setup` made. -/
def worldOf {H : Type} (inst : Host H) (mem : H → Memory) (L : Sfi.Layout) (prog : Program)
    (handler : U64) (F : BitVec 64) (s0 : State) : World H :=
  ⟨inst, mem, L, prog, handler.bv, F, saved s0⟩

/-- A whole run, from the Rust.

`Gate::setup` returned the gate `g0`. Then there is a layout of the rules
for it, placed as the proofs assume, such that the following holds.

Untrusted code calls the gate as it likes (`Calls`): it loads the program
and installs code. The gate's `start` gives the values `r`. The host calls
the prologue, 104 bytes into the nucleus's page, in a state `s0`: with `r`
in `x0` to `x4`, with the memory the host layer has, and with 176 bytes of
stack below `sp` that lie outside the code cache and the tenant's region.

Then every state of every run from `s0` is `Good`: the machine is in
sandboxed code with the invariant of the sandbox theorem, or stopped there,
or at the handler, or back in the host with its registers, or on the
nucleus's page on the way to one of these.

Assumed: the host layer (`SetupOk`, `HostOk`); that the machine fetches
every instruction from memory; and that the handler and the host's return
address are neither on the nucleus's page nor in the code cache. -/
theorem keep_run {H : Type} {inst : Host H} {mem : H → Memory} (hs : SetupOk inst mem)
    {h0 : H} {handler : U64} {g0 : Gate H}
    (hsetup : Gate.setup inst h0 handler = ok (some g0)) :
    ∃ L : Sfi.Layout, LayoutRel g0.layout L ∧ Placed L ∧
      ∀ (_ : HostOk inst mem L) (prog : Program) (_ : ∀ a, prog.externAt? a = none)
        (g : Gate H) (_ : Calls inst g0 g) (sp target : U64) (r : Start)
        (_ : Gate.start inst g sp target = ok (some r)) (s0 : State) (F : BitVec 64),
        s0.mem = mem g.host → s0.status = .Running →
        s0.pc = (worldOf inst mem L prog handler F s0).E + 104#64 → s0.sp = F + 176#64 →
        StackAt F 176 s0.mem → Outside L F 176 →
        greg s0 0 = r.rt.bv → greg s0 1 = r.rs.bv → greg s0 2 = r.ra.bv →
        greg s0 3 = r.rc.bv → greg s0 4 = r.rb.bv →
        ¬ inCode L handler.bv.toNat →
        ¬ Within (worldOf inst mem L prog handler F s0).E 180 handler.bv →
        ¬ inCode L (greg s0 30).toNat →
        ¬ Within (worldOf inst mem L prog handler F s0).E 180 (greg s0 30) →
        greg s0 30 ≠ handler.bv →
        (worldOf inst mem L prog handler F s0).Ok ∧
        ∀ t, Run (worldOf inst mem L prog handler F s0) s0 t →
          Good (worldOf inst mem L prog handler F s0) t := by
  have hspec := setup_spec hs h0 handler
  rw [hsetup] at hspec
  simp only [WP.spec_ok] at hspec
  obtain ⟨L, hl, hp, hready⟩ := hspec g0 rfl
  refine ⟨L, hl, hp, ?_⟩
  intro hok prog hn g hcalls sp target r hstart s0 F hmem hrun hpc hsp hstack houtF h0' h1 h2 h3
    h4 hH1 hH2 hR1 hR2 hR3
  have hW : (worldOf inst mem L prog handler F s0).Ok :=
    ⟨hok, hp, hready.below, hn, hready.outside, houtF, ⟨hH1, hH2⟩, ⟨hR1, hR2, hR3⟩⟩
  refine ⟨hW, fun t hr => run_good hW ?_ hr⟩
  -- the code cache after the setup, for the program of the sandbox theorem
  have hc0 : CodeOk (worldOf inst mem L prog handler F s0).progS L (mem g0.host) :=
    hready.codeOk fun a ha hc => by
      have hS : a = (worldOf inst mem L prog handler F s0).S :=
        BitVec.eq_of_toNat_eq (hc.trans hW.S_toNat.symm)
      subst hS
      simp [World.progS, slotProg_at] at ha
  -- what the calls on the gate left
  obtain ⟨hlay, hcode, hperm, hcells, hslotc⟩ := calls_keep hok hp hl hc0 hcalls
  have hstartok := start_spec inst (hlay ▸ hl) hp sp target
  rw [hstart] at hstartok
  simp only [WP.spec_ok] at hstartok
  exact start_good hW hrun hpc hsp hstack rfl
    (hmem ▸ hready.mem.of_outside hp.fits hperm) (hmem ▸ hcode)
    (hmem ▸ (hready.page.page hn).congr fun i hi =>
      hcells _ (hready.outside i hi).1 (hready.outside i hi).2)
    (hmem ▸ (hready.slotAt hn).congr hslotc) (hstartok r rfl) h0' h1 h2 h3 h4

/-- For a run from the call of the prologue, `Done` says that the host has
its registers back: `x19` to `x29` are as they were at the call, the pc is
the return address the call left in `x30`, and `sp` is where it was. -/
theorem done_host {H : Type} {inst : Host H} {mem : H → Memory} {L : Sfi.Layout}
    {prog : Program} {handler : U64} {F : BitVec 64} {s0 d : State}
    (hsp : s0.sp = F + 176#64) (hd : Done (worldOf inst mem L prog handler F s0) d) :
    d.status = .Running ∧ d.pc = greg s0 30 ∧ d.sp = s0.sp ∧
      ∀ k : Nat, 19 ≤ k → k < 30 → greg d k = greg s0 k := by
  refine ⟨hd.run, ?_, hd.sp.trans hsp.symm, fun k h19 hk => ?_⟩
  · rw [hd.pc]; rfl
  · rw [hd.regs k h19 (by omega)]
    simp only [worldOf, saved, show k - 19 < 12 by omega, ↓reduceIte,
      show 19 + (k - 19) = k by omega]

/-- info: 'CheckerProof.keep_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keep_run

/-- info: 'CheckerProof.run_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms run_good

/-- info: 'CheckerProof.Good.confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Good.confined

end CheckerProof
