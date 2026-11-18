/-
  The toy machine, the invariant, and the proof that checked code stays in
  its sandbox. See `Sfi.lean` for the overview.
-/
import Sfi.Rules

namespace Sfi

/-! ## The machine -/

structure State where
  reg : Reg → Nat
  flags : Nat
  pc : Nat
  mem : Nat → Nat
  /-- The instruction at each address. Tenant code cannot write it: stores
  change `mem` only. Outside the code cache it is arbitrary. -/
  code : Nat → Instr

/-- The parts of the processor that do not matter for isolation. -/
structure Cpu where
  alu : Nat → Nat → Nat → Nat
  aluFlags : Nat → Nat → Nat → Nat
  cond : Nat → Nat → Bool

def setReg (s : State) (d : Reg) (v : Nat) : State :=
  { s with reg := fun r => if r = d then v else s.reg r }

/-- The address a load or store uses. -/
def ea (s : State) : Mode → Nat
  | .imm b off => s.reg b + off
  | .uxtw b n => s.reg b + s.reg n % 4294967296

/-- Why tenant code entered the nucleus. -/
inductive Exit where
  | syscall (imm : Nat)
  | dcCvau (addr : Nat)
  | icIvau (addr : Nat)
  | isb

inductive Outcome where
  /-- The instruction ran. `acc` lists the addresses it loaded or stored. -/
  | next (s : State) (acc : List Nat)
  /-- A load or store touched the guard zone. -/
  | fault
  /-- The instruction entered the nucleus; `s` is the state to resume in. -/
  | exit (k : Exit) (s : State)

/-- One instruction. A load or store outside region and guard zone is carried
out: the machine itself does not stop tenant code from reaching the rest of
the process. -/
def step (L : Layout) (cpu : Cpu) (s : State) : Outcome :=
  match s.code s.pc with
  | .ldr t m =>
    if inGuard L (ea s m) then .fault
    else .next { setReg s t (s.mem (ea s m)) with pc := s.pc + 4 } [ea s m]
  | .str t m =>
    if inGuard L (ea s m) then .fault
    else .next { s with mem := fun x => if x = ea s m then s.reg t else s.mem x,
                        pc := s.pc + 4 } [ea s m]
  | .addUxtw d b n sh =>
    .next { setReg s d (s.reg b + s.reg n % 4294967296 * 2 ^ sh) with pc := s.pc + 4 } []
  | .mov d n => .next { setReg s d (s.reg n) with pc := s.pc + 4 } []
  | .alu op d a b =>
    .next { setReg s d (cpu.alu op (s.reg a) (s.reg b)) with
            flags := cpu.aluFlags op (s.reg a) (s.reg b), pc := s.pc + 4 } []
  | .b off => .next { s with pc := target s.pc off } []
  | .bcond c off =>
    .next { s with pc := if cpu.cond c s.flags then target s.pc off else s.pc + 4 } []
  | .bl off => .next { setReg s LR (s.pc + 4) with pc := target s.pc off } []
  | .br r => .next { s with pc := s.reg r } []
  | .blr r => .next { setReg s LR (s.pc + 4) with pc := s.reg r } []
  | .ret => .next { s with pc := s.reg LR } []
  | .svc imm => .exit (.syscall imm) { s with pc := s.pc + 4 }
  | .dcCvau r => .exit (.dcCvau (s.reg r)) { s with pc := s.pc + 4 }
  | .icIvau r => .exit (.icIvau (s.reg r)) { s with pc := s.pc + 4 }
  | .isb => .exit .isb { s with pc := s.pc + 4 }

/-! ## The invariant -/

structure Inv (L : Layout) (s : State) : Prop where
  rb : s.reg RB = L.base
  rc : s.reg RC = L.codeBase
  ra : validAddr L (s.reg RA)
  rs : validAddr L (s.reg RS)
  rt : validPc L (s.reg RT)
  lr : validPc L (s.reg LR)
  pc : validPc L s.pc
  /-- Every instruction in the code cache is accepted where it stands. -/
  code : ∀ a, validPc L a → accepts L a (s.code a) = true

/-- `s'` has the host's registers as `s` has them. -/
def HostRegs (s s' : State) : Prop :=
  s'.reg X18 = s.reg X18 ∧ s'.reg SP = s.reg SP

/-- What a step from `s` may do. -/
def Safe (L : Layout) (s : State) : Outcome → Prop
  | .next s' acc => Inv L s' ∧ HostRegs s s' ∧ ∀ a ∈ acc, inRegion L a
  | .fault => True
  | .exit _ s' => Inv L s' ∧ HostRegs s s'

/-! ## One step -/

theorem reserved_false {d : Reg} (h : reserved d = false) :
    d ≠ RT ∧ d ≠ RS ∧ d ≠ RA ∧ d ≠ RC ∧ d ≠ RB ∧ d ≠ LR ∧ d ≠ X18 ∧ d ≠ SP := by
  simp only [reserved, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Moving on to a valid address keeps the invariant. -/
theorem Inv.goto {L : Layout} {s : State} (h : Inv L s) {pc' : Nat} (hpc : validPc L pc') :
    Inv L { s with pc := pc' } :=
  ⟨h.rb, h.rc, h.ra, h.rs, h.rt, h.lr, hpc, h.code⟩

/-- Writing a register that is not reserved keeps the invariant. -/
theorem Inv.setFree {L : Layout} {s : State} (h : Inv L s) {d : Reg} (v : Nat)
    (hd : reserved d = false) : Inv L (setReg s d v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := reserved_false hd
  constructor <;> simp only [setReg]
  · simp only [Ne.symm h5, ↓reduceIte]; exact h.rb
  · simp only [Ne.symm h4, ↓reduceIte]; exact h.rc
  · simp only [Ne.symm h3, ↓reduceIte]; exact h.ra
  · simp only [Ne.symm h2, ↓reduceIte]; exact h.rs
  · simp only [Ne.symm h1, ↓reduceIte]; exact h.rt
  · simp only [Ne.symm h6, ↓reduceIte]; exact h.lr
  · exact h.pc
  · exact h.code

/-- Writing a register that is not reserved leaves the host's registers. -/
theorem hostRegs_free (s : State) {d : Reg} (v : Nat) (hd : reserved d = false) :
    HostRegs s (setReg s d v) := by
  obtain ⟨-, -, -, -, -, -, h7, h8⟩ := reserved_false hd
  simp [HostRegs, setReg, Ne.symm h7, Ne.symm h8]

/-- Writing a valid address into a data-address register keeps the invariant. -/
theorem Inv.setData {L : Layout} {s : State} (h : Inv L s) {d : Reg} {v : Nat}
    (hd : d = RA ∨ d = RS) (hv : validAddr L v) : Inv L (setReg s d v) := by
  rcases hd with rfl | rfl <;> constructor <;> simp [setReg] <;>
    first | exact h.rb | exact h.rc | exact h.ra | exact h.rs | exact h.rt | exact h.lr
          | exact h.pc | exact h.code | exact hv

theorem hostRegs_data (s : State) {d : Reg} (v : Nat) (hd : d = RA ∨ d = RS) :
    HostRegs s (setReg s d v) := by
  rcases hd with rfl | rfl <;> simp [HostRegs, setReg, X18, SP, RA, RS]

/-- Writing a valid code address into a code-address register keeps the
invariant. -/
theorem Inv.setCode {L : Layout} {s : State} (h : Inv L s) {d : Reg} {v : Nat}
    (hd : d = RT ∨ d = LR) (hv : validPc L v) : Inv L (setReg s d v) := by
  rcases hd with rfl | rfl <;> constructor <;> simp [setReg] <;>
    first | exact h.rb | exact h.rc | exact h.ra | exact h.rs | exact h.rt | exact h.lr
          | exact h.pc | exact h.code | exact hv

theorem hostRegs_code (s : State) {d : Reg} (v : Nat) (hd : d = RT ∨ d = LR) :
    HostRegs s (setReg s d v) := by
  rcases hd with rfl | rfl <;> simp [HostRegs, setReg, X18, SP, RT, LR]

/-- The host overwriting `x18` keeps the invariant: nothing relies on it. -/
theorem Inv.setHost {L : Layout} {s : State} (h : Inv L s) (v : Nat) :
    Inv L (setReg s X18 v) := by
  constructor <;> simp [setReg] <;>
    first | exact h.rb | exact h.rc | exact h.ra | exact h.rs | exact h.rt | exact h.lr
          | exact h.pc | exact h.code

/-- An access through an accepted addressing mode stays inside the region or
touches the guard zone. -/
theorem ea_ok {L : Layout} {s : State} (h : Inv L s) {m : Mode} (hm : modeOk L m = true) :
    inRegion L (ea s m) ∨ inGuard L (ea s m) := by
  cases m with
  | imm b off =>
    simp only [modeOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
    have := L.guardMin
    rcases hm with ⟨hb, hoff⟩ | ⟨rfl, hoff⟩
    · have hv : validAddr L (s.reg b) := by
        rcases hb with rfl | rfl
        · exact h.ra
        · exact h.rs
      simp only [validAddr, inRegion, inGuard, ea, dataSize] at *
      omega
    · left
      simp only [inRegion, ea, h.rb, dataSize] at *
      omega
  | uxtw b n =>
    simp only [modeOk, beq_iff_eq] at hm
    subst hm
    have := L.guardMin
    have hlt : s.reg n % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
    simp only [inRegion, inGuard, ea, h.rb, dataSize] at *
    omega

/-- Safety of one step: checked code either stays in its sandbox, faults on
the guard zone, or enters the nucleus. It never changes `x18` or `sp`. -/
theorem step_safe (L : Layout) (cpu : Cpu) {s : State} (h : Inv L s) :
    Safe L s (step L cpu s) := by
  have hacc := h.code s.pc h.pc
  unfold step
  cases hi : s.code s.pc with
  | ldr t m =>
    simp only [hi, accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hacc
    obtain ⟨⟨ht, hm⟩, hf⟩ := hacc
    simp only
    split
    · trivial
    · next hg =>
      refine ⟨(h.setFree _ ht).goto hf, hostRegs_free s _ ht, ?_⟩
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      exact (ea_ok h hm).resolve_right hg
  | str t m =>
    simp only [hi, accepts, Bool.and_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨hm, hf⟩ := hacc
    simp only
    split
    · trivial
    · next hg =>
      refine ⟨⟨h.rb, h.rc, h.ra, h.rs, h.rt, h.lr, hf, h.code⟩, ⟨rfl, rfl⟩, ?_⟩
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      exact (ea_ok h hm).resolve_right hg
  | addUxtw d b n sh =>
    simp only [hi, accepts, Bool.and_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨hf, hd⟩ := hacc
    have hlt : s.reg n % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
    split at hd
    · next hdd =>
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hdd hd
      obtain ⟨rfl, rfl⟩ := hd
      refine ⟨(h.setData hdd ?_).goto hf, hostRegs_data s _ hdd, by simp⟩
      simp only [validAddr, h.rb, dataSize]
      omega
    · split at hd
      · next hdd =>
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hdd hd
        obtain ⟨rfl, rfl⟩ := hd
        refine ⟨(h.setCode hdd ?_).goto hf, hostRegs_code s _ hdd, by simp⟩
        have := L.codeAligned
        simp only [validPc, h.rc, codeSize]
        omega
      · simp only [Bool.not_eq_true'] at hd
        exact ⟨(h.setFree _ hd).goto hf, hostRegs_free s _ hd, by simp⟩
  | mov d n =>
    simp only [hi, accepts, Bool.and_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨hf, hd⟩ := hacc
    split at hd
    · next hdd =>
      simp only [Bool.or_eq_true, beq_iff_eq] at hdd hd
      refine ⟨(h.setData hdd ?_).goto hf, hostRegs_data s _ hdd, by simp⟩
      rcases hd with rfl | rfl
      · exact h.ra
      · exact h.rs
    · split at hd
      · next hdd =>
        simp only [Bool.or_eq_true, beq_iff_eq] at hdd hd
        refine ⟨(h.setCode hdd ?_).goto hf, hostRegs_code s _ hdd, by simp⟩
        rcases hd with rfl | rfl
        · exact h.rt
        · exact h.lr
      · simp only [Bool.not_eq_true'] at hd
        exact ⟨(h.setFree _ hd).goto hf, hostRegs_free s _ hd, by simp⟩
  | alu op d a b =>
    simp only [hi, accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hacc
    obtain ⟨hd, hf⟩ := hacc
    have h1 := (h.setFree (cpu.alu op (s.reg a) (s.reg b)) hd).goto hf
    exact ⟨⟨h1.rb, h1.rc, h1.ra, h1.rs, h1.rt, h1.lr, h1.pc, h1.code⟩,
      hostRegs_free s _ hd, by simp⟩
  | b off =>
    simp only [hi, accepts, decide_eq_true_eq] at hacc
    exact ⟨h.goto hacc, ⟨rfl, rfl⟩, by simp⟩
  | bcond c off =>
    simp only [hi, accepts, Bool.and_eq_true, decide_eq_true_eq] at hacc
    refine ⟨h.goto ?_, ⟨rfl, rfl⟩, by simp⟩
    split
    · exact hacc.1
    · exact hacc.2
  | bl off =>
    simp only [hi, accepts, Bool.and_eq_true, decide_eq_true_eq] at hacc
    exact ⟨(h.setCode (Or.inr rfl) hacc.2).goto hacc.1,
      hostRegs_code s (s.pc + 4) (Or.inr rfl), by simp⟩
  | br r =>
    simp only [hi, accepts, Bool.or_eq_true, beq_iff_eq] at hacc
    refine ⟨h.goto ?_, ⟨rfl, rfl⟩, by simp⟩
    rcases hacc with rfl | rfl
    · exact h.rt
    · exact h.lr
  | blr r =>
    simp only [hi, accepts, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hacc
    have hr : validPc L (s.reg r) := by
      rcases hacc.1 with rfl | rfl
      · exact h.rt
      · exact h.lr
    exact ⟨(h.setCode (Or.inr rfl) hacc.2).goto hr,
      hostRegs_code s (s.pc + 4) (Or.inr rfl), by simp⟩
  | ret => exact ⟨h.goto h.lr, ⟨rfl, rfl⟩, by simp⟩
  | svc imm =>
    simp only [hi, accepts, decide_eq_true_eq] at hacc
    exact ⟨h.goto hacc, rfl, rfl⟩
  | dcCvau r =>
    simp only [hi, accepts, decide_eq_true_eq] at hacc
    exact ⟨h.goto hacc, rfl, rfl⟩
  | icIvau r =>
    simp only [hi, accepts, decide_eq_true_eq] at hacc
    exact ⟨h.goto hacc, rfl, rfl⟩
  | isb =>
    simp only [hi, accepts, decide_eq_true_eq] at hacc
    exact ⟨h.goto hacc, rfl, rfl⟩

/-! ## Runs -/

/-- The nucleus puts instruction `i` at address `a` of the code cache, if the
checker accepts it there. Otherwise nothing changes. -/
def install (L : Layout) (s : State) (a : Nat) (i : Instr) : State :=
  if validPc L a ∧ accepts L a i = true then
    { s with code := fun x => if x = a then i else s.code x }
  else s

inductive Event where
  /-- The tenant runs one instruction. -/
  | step
  /-- The nucleus is asked to install an instruction. It may come from the
  untrusted translator, and arrive between any two steps of the tenant. -/
  | install (a : Nat) (i : Instr)
  /-- The host overwrites `x18`, as it may at any time. -/
  | host (v : Nat)

structure Trace where
  /-- Every address the tenant loaded or stored. -/
  accesses : List Nat
  /-- Every entry into the nucleus, most recent last. -/
  exits : List Exit
  /-- The state at the end; `none` if the tenant faulted. -/
  final : Option State

/-- A run of the system. After an entry into the nucleus the tenant resumes
where it left off; a fault ends the run. -/
def run (L : Layout) (cpu : Cpu) : State → List Event → Trace
  | s, [] => ⟨[], [], some s⟩
  | s, .install a i :: es => run L cpu (install L s a i) es
  | s, .host v :: es => run L cpu (setReg s X18 v) es
  | s, .step :: es =>
    match step L cpu s with
    | .next s' acc =>
      let t := run L cpu s' es
      ⟨acc ++ t.accesses, t.exits, t.final⟩
    | .fault => ⟨[], [], none⟩
    | .exit k s' =>
      let t := run L cpu s' es
      ⟨t.accesses, k :: t.exits, t.final⟩

/-- Installing an instruction keeps the invariant, whatever the instruction. -/
theorem install_inv {L : Layout} {s : State} (h : Inv L s) (a : Nat) (i : Instr) :
    Inv L (install L s a i) := by
  unfold install
  split
  · next hc =>
    refine ⟨h.rb, h.rc, h.ra, h.rs, h.rt, h.lr, h.pc, ?_⟩
    intro x hx
    by_cases hxa : x = a
    · subst hxa; simpa using hc.2
    · simpa [hxa] using h.code x hx
  · exact h

theorem install_reg (L : Layout) (s : State) (a : Nat) (i : Instr) :
    (install L s a i).reg = s.reg := by
  unfold install
  split <;> rfl

/-- Safety over arbitrary runs. From a state satisfying `Inv`, whatever the
tenant executes, whatever the nucleus is asked to install in between, and
whenever the host overwrites `x18`: every load and store of the tenant lies
inside its region; and unless the tenant faulted, the final state satisfies
`Inv` again and `sp` is where it was. -/
theorem run_safe (L : Layout) (cpu : Cpu) {s : State} (h : Inv L s) (es : List Event) :
    (∀ a ∈ (run L cpu s es).accesses, inRegion L a) ∧
    (∀ s', (run L cpu s es).final = some s' → Inv L s' ∧ s'.reg SP = s.reg SP) := by
  induction es generalizing s with
  | nil =>
    refine ⟨by simp [run], ?_⟩
    intro s' hs'
    simp only [run, Option.some.injEq] at hs'
    exact hs' ▸ ⟨h, rfl⟩
  | cons e es ih =>
    cases e with
    | install a i =>
      obtain ⟨h1, h2⟩ := ih (install_inv h a i)
      refine ⟨h1, fun s' hs' => ?_⟩
      obtain ⟨hi, hsp⟩ := h2 s' hs'
      exact ⟨hi, by rw [hsp, install_reg]⟩
    | host v =>
      obtain ⟨h1, h2⟩ := ih (h.setHost v)
      refine ⟨h1, fun s' hs' => ?_⟩
      obtain ⟨hi, hsp⟩ := h2 s' hs'
      exact ⟨hi, by rw [hsp]; simp [setReg, SP, X18]⟩
    | step =>
      have hs := step_safe L cpu h
      unfold run
      cases hstep : step L cpu s with
      | next s1 acc =>
        rw [hstep] at hs
        obtain ⟨hinv, hreg, hacc⟩ := hs
        obtain ⟨h1, h2⟩ := ih hinv
        refine ⟨?_, fun s' hs' => ?_⟩
        · intro a ha
          simp only [List.mem_append] at ha
          rcases ha with ha | ha
          · exact hacc a ha
          · exact h1 a ha
        · obtain ⟨hi, hsp⟩ := h2 s' hs'
          exact ⟨hi, hsp.trans hreg.2⟩
      | fault =>
        refine ⟨by simp, ?_⟩
        intro s' hs'
        cases hs'
      | exit k s1 =>
        rw [hstep] at hs
        obtain ⟨hinv, hreg⟩ := hs
        obtain ⟨h1, h2⟩ := ih hinv
        refine ⟨h1, fun s' hs' => ?_⟩
        obtain ⟨hi, hsp⟩ := h2 s' hs'
        exact ⟨hi, hsp.trans hreg.2⟩

/-! ## The checker accepts the code it is meant for

A checker that accepted nothing would satisfy the theorems above. These
examples show the intended instruction patterns pass, for one layout. -/

section Examples

private def exL : Layout :=
  { base := 68719476736, guard := 65536, guardMin := by decide,
    codeBase := 1099511627776, codeAligned := by decide }

/-- An address in the code cache with room before and after. -/
private abbrev exA : Nat := 1099511627776 + 4096

-- Guard an address into the data-address register, then load and store through it.
example : accepts exL exA (.addUxtw RA RB 1 0) = true := by decide
example : accepts exL exA (.ldr 0 (.imm RA 16)) = true := by decide
example : accepts exL exA (.str 0 (.imm RS 32760)) = true := by decide
-- Reach the guest's saved registers at a fixed offset from the region base.
example : accepts exL exA (.ldr 0 (.imm RB 4096)) = true := by decide
-- Load and store with the guard folded into the addressing mode.
example : accepts exL exA (.ldr 2 (.uxtw RB 3)) = true := by decide
example : accepts exL exA (.str 2 (.uxtw RB 3)) = true := by decide
-- Set the guest's stack pointer, compute, branch.
example : accepts exL exA (.addUxtw RS RB 4 0) = true := by decide
example : accepts exL exA (.alu 0 5 6 7) = true := by decide
example : accepts exL exA (.b (-64)) = true := by decide
example : accepts exL exA (.bcond 1 128) = true := by decide
example : accepts exL exA (.bl 4096) = true := by decide
-- Guard a code address into the code-target register, then jump or call through it; return.
example : accepts exL exA (.addUxtw RT RC 8 2) = true := by decide
example : accepts exL exA (.br RT) = true := by decide
example : accepts exL exA (.blr RT) = true := by decide
example : accepts exL exA .ret = true := by decide
-- Enter the nucleus.
example : accepts exL exA (.svc 0) = true := by decide
example : accepts exL exA (.dcCvau 0) = true := by decide
example : accepts exL exA (.icIvau 0) = true := by decide
example : accepts exL exA .isb = true := by decide

-- And some of what it refuses.
example : accepts exL exA (.ldr RA (.imm RA 0)) = false := by decide
example : accepts exL exA (.str 0 (.imm 5 0)) = false := by decide
example : accepts exL exA (.str 0 (.imm RA 65536)) = false := by decide
example : accepts exL exA (.addUxtw RA 5 1 0) = false := by decide
example : accepts exL exA (.mov RB 0) = false := by decide
example : accepts exL exA (.br 0) = false := by decide
-- The host's registers: no write, and no access through `sp`.
example : accepts exL exA (.mov SP 0) = false := by decide
example : accepts exL exA (.alu 0 X18 1 2) = false := by decide
example : accepts exL exA (.addUxtw SP RB 4 0) = false := by decide
example : accepts exL exA (.str 0 (.imm SP 16)) = false := by decide
example : accepts exL (1099511627776 + 17179869184 - 4) (.svc 0) = false := by decide

end Examples

end Sfi
