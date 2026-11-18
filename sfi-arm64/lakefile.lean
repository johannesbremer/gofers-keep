import Lake
open Lake DSL System

/-!
  `sfi-arm64`: the checker of `sfi/` against the arm64 semantics of the
  Arm64 verification engine.

  The engine is not vendored. It is read from a local clone:

      git clone --local ~/.local/src/code-verification ~/src/code-verification

  Set `CODE_VERIFICATION` to use a clone somewhere else. Lake writes the
  engine's build output into the clone (`arm64-semantics/Arm64/.lake`).

  Build inside `nix develop .#engine` (Lean 4.34.0, the engine's version).
-/

/-- The clone of the engine. -/
def engineDir : String := run_io do
  match (← IO.getEnv "CODE_VERIFICATION") with
  | some d => pure d
  | none => pure s!"{(← IO.getEnv "HOME").getD "."}/src/code-verification"

package «sfi-arm64» where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

/-- The engine's trusted ISA model. No dependencies of its own. -/
require arm64 from (engineDir : FilePath) / "arm64-semantics" / "Arm64"

/-- The checker's rules and its decoder, compiled from `sfi/` as they are.
They are built here and not through a `require`, so that this package (Lean
4.34) and `sfi/` (Lean 4.36) do not share a build directory. `Sfi.Machine`,
the toy machine, is left out. -/
lean_lib Sfi where
  srcDir := ".." / "sfi"
  roots := #[`Sfi.Rules, `Sfi.Word]
  globs := #[.one `Sfi.Rules, .one `Sfi.Word]

@[default_target]
lean_lib SfiArm64 where
