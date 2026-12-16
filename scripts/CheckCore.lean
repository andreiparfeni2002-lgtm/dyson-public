import Dyson.Core

/-!
Check the environment of a client importing only `Dyson.Core`. Even an unused declaration
in a transitive Dyson import must pass. The full library's allowlist does not apply here.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Dyson).isPrefixOf mod do continue
    count := count + 1
    let bad := (← Lean.collectAxioms n).filter fun a =>
      a != ``propext && a != ``Classical.choice && a != ``Quot.sound
    unless bad.isEmpty do
      logError m!"{mod}: {n} depends on {bad}"
  logInfo m!"Checked {count} Dyson declarations imported by Dyson.Core"

-- Keep the main results available to clients of this entry point.
#check ProbabilityTheory.tendstoWeaklyAE_realSpectralMeasure_semicircle
#check ProbabilityTheory.tendstoWeaklyAE_realSpectralMeasure_marchenkoPastur
#check ProbabilityTheory.betaEnsemble_loopEquation_resolvent_prod
#check ProbabilityTheory.integral_trace_pow_succ_mul_prod_gaussianUnitaryEnsemble
#check Matrix.integral_pow_spectralMeasure
