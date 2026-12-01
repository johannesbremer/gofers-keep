/-
  Software fault isolation for tenant code, on real arm64 semantics.

  `sfi/` proves on a toy machine that code accepted by the checker stays in
  its sandbox. This package proves it for the checker on real instruction
  words (`Sfi.acceptsWord`, from `sfi/Sfi/Word.lean`) on the arm64 semantics
  of the Arm64 verification engine: its decoder `Arm64.decode`, its
  instruction semantics, its memory with per-byte permissions, and its step
  relation `Arm64.Step`, which fetches instructions from memory.

  Main results:
  * `decode_agree` (`Decode.lean`): if the checker's decoder reads a word as
    a rule instruction, the engine's decoder reads the same word as an
    instruction that the rule instruction stands for (`Rep`). One lemma per
    whitelist entry gives the exact engine instruction. There is no
    exception: every word the checker's decoder reads, the engine decodes.
  * `step_exec_safe` (`Step.lean`): from a state that satisfies the
    invariant `Inv`, one step of the engine keeps `Inv`, and leaves memory
    and permissions outside the tenant's region, `x18` and `sp` as they
    were (`Confined`). A fault on the guard zone ends the run.
  * `steps_safe` (`Run.lean`): the same over `Arm64.Steps`.
  * `run_safe` (`Run.lean`): the same over runs in which the nucleus also
    replaces code in the code cache at any time, as long as every word is
    accepted or zero afterwards, and the host overwrites `x18` at any
    time. `run_inv`: the invariant over such runs with entries into the
    nucleus, each assumed to keep it. `installWord_run` (`Install.lean`): writing one accepted word is
    such a replacement.
  * `steps_alike`, `run_alike` (`Reads.lean`): what accepted code reads.
    From two states that are the same but for memory, and whose memory
    holds the same in the tenant's region and in the code cache, the same
    steps lead to two such states again. Nothing that accepted code
    computes depends on a byte outside its region and the code cache.
  * `step_exists`, `exState_inv` (`Run.lean`, `Example.lean`): accepted code
    runs, and there is a state that satisfies `Inv`.

  The layout and the invariant are in `Layout.lean`. `Fits` lists what the
  rules leave open because they count in natural numbers and the machine
  counts modulo `2 ^ 64`.

  Entering the nucleus: accepted code has no `svc`. `steps_safe` and
  `run_safe` assume that no address of the code cache is a hooked entry
  point (`NoHooks`), so the tenant never enters the nucleus. `steps_inv`
  and `run_inv` allow hooked entry points, each assumed to keep `Inv`;
  `move_frame` says what every other move leaves alone.

  The invariant has the shape of a running system: memory of the tenant's
  region may be unmapped, a word of the code cache may be zero (never
  written), and the word at an entry point of the nucleus is not looked
  at.

  The nucleus's entry code and start code are run on the engine in
  `Entry.lean`: `entry_inv` is the condition on entry points above, proven
  of the entry slot and the entry code as assembled, with the handler's
  part as an assumption (`Returned`). `start_run` says what the start code
  does to the registers.

  The rest of the nucleus's machine code is run in `Exit.lean`:
  `enter_run` is the prologue, which saves the host's registers, followed
  by the start code; `exit_run` is the way out, which loads them again and
  returns to the host; `leave_run` is the path from a handler that returned
  0 to the way out. All of these also say that the machine stays on the
  nucleus's page while it runs them (`StepsAt`).

  `Setup.lean` is the memory setup on the machine's memory: after the
  region and the code memory are reserved and the page's words, the
  handler's address and the entry slot are written, memory is as the run
  theorems assume (`ready_of_setup`, `PageMem.page`).
  `refinement/CheckerProof/Setup.lean` proves that the Rust `Gate::setup`
  does exactly this, and `refinement/CheckerProof/WholeRun.lean` puts all
  of it into one theorem about a whole run (`keep_run`).

  What is not covered is listed in the README.

  Check with `lake build` inside `nix develop`; see `lakefile.lean` for
  where the engine comes from. `refinement/CheckerProof/Arm64.lean` joins
  `run_safe` with the proof of the Rust checker.
-/
import SfiArm64.Bits
import SfiArm64.Decode
import SfiArm64.Layout
import SfiArm64.Step
import SfiArm64.Run
import SfiArm64.Reads
import SfiArm64.Install
import SfiArm64.Example
import SfiArm64.Entry
import SfiArm64.Exit
import SfiArm64.Setup
import SfiArm64.Axioms
