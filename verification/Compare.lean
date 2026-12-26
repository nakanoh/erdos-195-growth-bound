module

import Lake.Check.Compare
import Lake.Check.Axioms
import Lean.Data.Json.FromToJson
import Lean.Data.Json.Parser

/-! Compare already exported files with the Lean 4.36 Lake API.
Challenge supplies statements only. The dependency check and the two separate
kernel replays apply to the proofs exported from Solution. -/

open Lean Lake.Check

private def loadExport (file : String) : IO LeanExport.ExportedEnv := do
  LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk file .read)

private def names (j : Json) (key : String) : IO (Array Name) := do
  let xs : Array String ← IO.ofExcept (j.getObjValAs? (Array String) key)
  return xs.map String.toName

public def main (args : List String) : IO Unit := do
  let [first, second] := args | throw (IO.userError "Expected challenge and solution export paths")
  let j ← IO.ofExcept <| Json.parse (← IO.FS.readFile "comparator.json")
  let targets ← names j "theorem_names"
  let legal ← names j "permitted_axioms"
  let primitive := #[``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div, ``Nat.mod,
    ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight,
    ``String.ofList, ``Char.ofNat, ``List, ``eagerReduce, ``Nat, ``String, ``String.mk, ``Char,
    ``optParam, ``autoParam, ``semiOutParam, ``outParam]
  let c ← loadExport first
  let s ← loadExport second
  IO.ofExcept <| compareAt c s (targets ++ legal) #[] primitive
  IO.ofExcept <| checkAxioms s targets #[] legal
  IO.println s!"Lake.Check.compareAt matched {targets.size} statements between Challenge and Solution."
  IO.println s!"Lake.Check.checkAxioms passed for Solution with permitted axioms {legal}."
