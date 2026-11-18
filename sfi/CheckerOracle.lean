/-
  The word-level checker as an executable reference.

  `checker_oracle FILE` reads lines `layout BASE GUARD CODEBASE` and
  `ADDRESS WORD` (decimal) and prints `1` or `0` for each address and word:
  what `Sfi.acceptsWord` decides. `checker/tests/model.rs` compares the Rust
  checker with it.
-/
import Sfi.Word
open Sfi

def mkLayout (base guard codeBase : Nat) : Option Layout :=
  if h : 8 ≤ guard ∧ codeBase % 4 = 0 then some ⟨base, guard, h.1, codeBase, h.2⟩ else none

def main (args : List String) : IO UInt32 := do
  let [path] := args | do
    IO.eprintln "usage: checker_oracle FILE"
    return 2
  let lines ← IO.FS.lines path
  let out ← IO.getStdout
  let mut layout : Option Layout := none
  for line in lines do
    match line.splitOn " " with
    | ["layout", b, g, c] =>
      layout := mkLayout b.toNat! g.toNat! c.toNat!
      if layout.isNone then
        IO.eprintln s!"checker_oracle: not a layout: {line}"
        return 1
    | [a, w] =>
      match layout with
      | some L => out.putStrLn (if acceptsWord L a.toNat! (BitVec.ofNat 32 w.toNat!) then "1" else "0")
      | none =>
        IO.eprintln "checker_oracle: no layout yet"
        return 1
    | _ =>
      IO.eprintln s!"checker_oracle: cannot parse: {line}"
      return 1
  return 0
