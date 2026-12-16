/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
import Dyson

/-!
# Axiom report

Run with `lake env lean scripts/AxiomReport.lean` after `lake build`.

For every theorem of the library this asks Lean which axioms its proof depends on, and prints

* how many theorems there are, and how many depend on `sorryAx`, either because their own proof
  is a `sorry` or because they use a theorem whose proof is;
* the names of the theorems that depend on `sorryAx`;
* any theorem depending on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.

The theorems that may depend on a `sorry` are listed by name in `scripts/sorry_allowlist.txt`,
each as `direct` (its own proof is a `sorry`) or `inherited` (it has a proof, which uses a
theorem that depends on one). The command fails if a theorem outside that list depends on a
`sorry`, if an entry of the list no longer does, or if a theorem is listed under the wrong kind.
So a proved result cannot lose its proof, or come to rest on a new `sorry`, and a result proved
from unproved statements cannot have its own proof replaced by a `sorry`, without a change to
the list in the same commit.

A theorem that is in neither list is proved, with nothing assumed. The command fails, and the
build with it, if a theorem depends on another axiom, or if one of the results that the README
presents as proved (the list `promised` in the command) is missing or reaches a `sorry`. The
textual count of
`sorry` in `scripts/hygiene.sh` says where the gaps are; this report says what they reach.
-/

open Lean Elab Command

/-- Print the axiom report for the modules whose name starts with `Dyson`. -/
elab "#dyson_axiom_report" : command => do
  let env ← getEnv
  let mut onSorry : Array Name := #[]
  let mut ownSorry : Array Name := #[]
  let mut other : Array (Name × Array Name) := #[]
  let mut total := 0
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Dyson).isPrefixOf mod do continue
    if n.isInternal then continue
    let .thmInfo thm := ci | continue
    total := total + 1
    if thm.value.getUsedConstants.contains ``sorryAx then ownSorry := ownSorry.push n
    let axs ← Lean.collectAxioms n
    if axs.contains ``sorryAx then onSorry := onSorry.push n
    let bad := axs.filter fun a =>
      a != ``propext && a != ``Classical.choice && a != ``Quot.sound && a != ``sorryAx
    if bad.size > 0 then other := other.push (n, bad)
  -- a theorem is proved with nothing assumed when it is in neither list
  let flagged := (onSorry ++ other.map (·.1)).toList.eraseDups
  logInfo m!"theorems: {total}\nproved with nothing assumed: {total - flagged.length}\n\
    depending on sorryAx: {onSorry.size}\n  \
    whose own proof is a sorry: {ownSorry.size}\n  \
    proved from one of those: {onSorry.size - ownSorry.size}\n\n{onSorry.qsort Name.lt}\n\n\
    depending on other axioms: {other.size}\n{other}"
  -- results the README and the report present as proved: they must not reach a `sorry`
  let promised : List Name := [
    `ProbabilityTheory.tendstoWeaklyAE_realSpectralMeasure_semicircle,
    `ProbabilityTheory.tendstoWeaklyInProbability_realSpectralMeasure_semicircle,
    `ProbabilityTheory.tendstoWeaklyInExpectation_realSpectralMeasure_semicircle,
    `ProbabilityTheory.tendstoWeaklyAE_realSpectralMeasure_semicircle_of_identDistrib,
    `LeanEval.Analysis.WignerSemicircleProblem.wigner_semicircle,
    `ProbabilityTheory.betaEnsemble_loopEquation,
    `ProbabilityTheory.betaEnsemble_loopEquation_smul_multiplier,
    `ProbabilityTheory.betaEnsemble_loopEquation_smul_prod,
    `ProbabilityTheory.betaEnsemble_loopEquation_resolvent_prod,
    `ProbabilityTheory.IsGaussian.integral_bilin_eq_integral_integral_fderiv,
    `ProbabilityTheory.integral_apply_smul_gaussianUnitaryEnsemble,
    `ProbabilityTheory.integral_trace_pow_succ_mul_prod_gaussianUnitaryEnsemble,
    `ProbabilityTheory.integral_trace_pow_four_gaussianUnitaryEnsemble,
    `ProbabilityTheory.tendstoWeaklyAE_realSpectralMeasure_marchenkoPastur,
    `ProbabilityTheory.tendsto_integral_integral_realSpectralMeasure_marchenkoPastur,
    `Matrix.IsHermitian.abs_eigenvalues₀_sub_eigenvalues₀_le,
    `Matrix.IsHermitian.sum_sq_eigenvalues₀_sub_eigenvalues₀_le,
    `Matrix.IsHermitian.abs_realSpectralMeasure_Iic_sub_le,
    `ProbabilityTheory.gaussianOrthogonalEnsemble_map_conj,
    `ProbabilityTheory.gaussianUnitaryEnsemble_map_conj,
    `ProbabilityTheory.exists_isWigner_not_lindebergCondition,
    `ProbabilityTheory.exists_not_tendsto_integral_integral_realSpectralMeasure_centredErdosRenyiEnsemble,
    `ProbabilityTheory.posSemidef_sineKernel]
  let mut broken : Array Name := #[]
  for n in promised do
    unless env.contains n do
      broken := broken.push n
      continue
    let axs ← Lean.collectAxioms n
    if axs.any fun a =>
        a != ``propext && a != ``Classical.choice && a != ``Quot.sound then
      broken := broken.push n
  -- The allowlist records each theorem that depends on a `sorry` and distinguishes
  -- direct admissions from dependencies inherited through other declarations.
  let lines := ((← IO.FS.readFile "scripts/sorry_allowlist.txt").splitOn "\n").map
    (·.trimAscii.toString)
  let mut allow : Array (String × String) := #[]
  for l in lines do
    if l == "" || l.startsWith "#" then continue
    match l.splitOn " " with
    | [kind, name] =>
      unless kind == "direct" || kind == "inherited" do
        throwError "scripts/sorry_allowlist.txt: `{l}` is neither `direct` nor `inherited`"
      allow := allow.push (kind, name)
    | _ => throwError "scripts/sorry_allowlist.txt: cannot read the line `{l}`"
  let newly := onSorry.filter fun n => !(allow.any fun a => a.2 == n.toString)
  let closed := allow.filter fun a => !(onSorry.any fun n => n.toString == a.2)
  if newly.size > 0 then
    throwError "theorems that depend on a `sorry` and are not in scripts/sorry_allowlist.txt: \
      {newly.qsort Name.lt}"
  -- the list must be exact: an entry left behind after its proof is finished would let the same
  -- theorem depend on a `sorry` again later without the build noticing
  if closed.size > 0 then
    throwError "in scripts/sorry_allowlist.txt and no longer depending on a `sorry`; \
      remove from the list: {closed.map (·.2)}"
  -- the kind must be right: a theorem proved from unproved statements whose own proof is
  -- replaced by a `sorry` stays in the set of theorems that depend on one
  let wrong := allow.filter fun a =>
    (a.1 == "direct") != (ownSorry.any fun n => n.toString == a.2)
  if wrong.size > 0 then
    throwError "listed under the wrong kind in scripts/sorry_allowlist.txt (`direct`: the proof \
      is a `sorry`; `inherited`: it uses a theorem that depends on one): {wrong.map (·.2)}"
  if other.size > 0 then
    throwError "theorems depending on axioms other than the three standard ones: {other}"
  if broken.size > 0 then
    throwError "results presented as proved are missing or depend on a `sorry`: {broken}"

#dyson_axiom_report
