/-
  Software fault isolation for tenant code: a first proof, on a toy machine.

  The nucleus is a user-space program. Tenant code runs in the same host
  process, so no CPU privilege level separates them. Instead the nucleus only
  ever runs code from a code cache, and a checker decides for every
  instruction whether it may be put there. This file proves that checked code
  cannot leave its sandbox.

  The machine is a small subset of arm64, with decoded instructions. The
  rules follow LFI (Yedidia et al., ASPLOS 2024), with one deliberate
  difference: every accepted instruction is safe on its own, never only as
  half of a pair. So any mix of old and new instructions in the code cache is
  safe, which matters while another core replaces code.

  Two registers belong to the host and not to the sandbox. `x18` is the
  platform's on macOS and Windows. `sp` stays on a stack of the nucleus, so
  that the host delivers faults on a stack the tenant cannot write; the
  guest's own stack pointer lives in an ordinary reserved register.

  Main results:
  * `step_safe`: from a state satisfying `Inv`, one step either keeps `Inv`
    and only accesses memory inside the tenant's region, or faults on the
    guard zone, or exits to a nucleus entry point with `Inv` still holding;
  * `run_safe`: the same over arbitrary runs, in which the nucleus may also
    replace instructions in the code cache at any time, as long as the
    checker accepts each one, and the host may overwrite `x18` at any time.
    The tenant never changes `x18` or `sp`.

  What is simplified is listed in the README under "Limits".

  The rules are in `Sfi/Rules.lean`, the machine and the proofs in
  `Sfi/Machine.lean`, and the decoder for real instruction words in
  `Sfi/Word.lean`. Core Lean 4 only; check with `lake build`.
-/
import Sfi.Rules
import Sfi.Machine
import Sfi.Word
import Sfi.WordTest
