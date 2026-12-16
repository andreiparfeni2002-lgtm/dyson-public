/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
import Dyson

/-!
# Index of the library for the blueprint

Run with `lake env lean scripts/BlueprintIndex.lean` after `lake build`.

For every constant of the library this prints one line of JSON: its name, its kind, its module,
its line in the source, whether its own body contains a `sorry`, whether it depends on `sorryAx`,
and the constants of the library that its type and its body mention.

`scripts/blueprint_sync.py` reads these lines. It uses them to check that every Lean name in the
blueprint exists, to mark as proved exactly the proofs that Lean has, and to draw the arrows of
the dependency graph from what the Lean terms use, so that none of the three is written by hand.
-/

open Lean Elab Command

/-- Print the index of the modules whose name starts with `Dyson`. -/
elab "#dyson_blueprint_index" : command => do
  let env ← getEnv
  let inLibrary (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some idx => (`Dyson).isPrefixOf env.header.moduleNames[idx.toNat]!
    | none => false
  let mut lines : Array String := #[]
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Dyson).isPrefixOf mod do continue
    let kind : String := match ci with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "def"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | .quotInfo _ => "quot"
    let typeUses := (ci.type.getUsedConstants.filter inLibrary).toList.eraseDups
    let valueConsts := match ci.value? (allowOpaque := true) with
      | some v => v.getUsedConstants
      | none => #[]
    let valueUses := (valueConsts.filter inLibrary).toList.eraseDups
    let ownSorry := valueConsts.contains ``sorryAx
    let onSorry ← if ci matches .thmInfo _ then
        pure ((← Lean.collectAxioms n).contains ``sorryAx)
      else pure false
    let line := match ← liftCoreM (findDeclarationRanges? n) with
      | some r => r.range.pos.line
      | none => 0
    let j := Json.mkObj [
      ("name", toString n), ("kind", kind), ("module", toString mod), ("line", line),
      ("internal", n.isInternal), ("structure", isStructure env n),
      ("instance", (← liftCoreM (Meta.isInstance n))),
      ("ownSorry", ownSorry), ("onSorry", onSorry),
      ("typeUses", Json.arr (typeUses.map fun m => Json.str (toString m)).toArray),
      ("valueUses", Json.arr (valueUses.map fun m => Json.str (toString m)).toArray)]
    lines := lines.push j.compress
  IO.println ("\n".intercalate lines.toList)

#dyson_blueprint_index
