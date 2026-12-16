/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
import Dyson

/-!
# The main theorems, used at the types the README gives them

Run with `lake env lean scripts/Consumers.lean` after `lake build`.

`scripts/AxiomReport.lean` checks that the main theorems exist and depend on no `sorry`. It does
not look at their statements: a theorem that gained a hypothesis, or lost some generality, would
still pass. Each `example` below writes out the statement of one theorem in full and proves it by
the theorem of the library. If the library theorem is weakened, the example stops compiling.

An intentional change to a theorem statement also requires updating its corresponding
example here.

`Dyson/Examples/LeanEval.lean` does the same for the Wigner semicircle law in the form of the
lean-eval benchmark, from definitions of mathlib only.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped BigOperators

/-- The semicircle law, almost surely, under the Lindeberg condition, over `ℝ` or `ℂ`. -/
example {𝕜 : Type*} [RCLike 𝕜] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ∀ N : ℕ, Ω → Matrix (Fin N) (Fin N) 𝕜} (hX : ∀ N, HasWignerLaw (X N) P)
    (hL : LindebergCondition fun N ↦ P.map (X N)) :
    TendstoWeaklyAE P
      (fun (N : ℕ) ω ↦ ((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • X N ω).realSpectralMeasure) atTop
      (semicircle 0 1) :=
  tendstoWeaklyAE_realSpectralMeasure_semicircle hX hL

/-- The Marchenko–Pastur law, almost surely, for entries with bounded fourth moments. -/
example {𝕜 : Type*} [RCLike 𝕜] {p : ℕ → ℕ} {y M : ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (hy : 0 < y) (hp : Tendsto (fun N : ℕ ↦ (p N : ℝ) / N) atTop (𝓝 y))
    {X : ∀ N : ℕ, Ω → Matrix (Fin (p N)) (Fin N) 𝕜} (hX : ∀ N, AEMeasurable (X N) P)
    (hlaw : ∀ N, HasIndependentStandardizedEntries (P.map (X N)))
    (hM : ∀ N i j, MemLp (fun ω ↦ X N ω i j) 4 P ∧ ∫ ω, ‖X N ω i j‖ ^ 4 ∂P ≤ M) :
    TendstoWeaklyAE P (fun (N : ℕ) ω ↦ (X N ω).sampleCovariance.realSpectralMeasure) atTop
      (marchenkoPastur y) :=
  tendstoWeaklyAE_realSpectralMeasure_marchenkoPastur hy hp hX hlaw hM

/-- The first loop equation of a β-ensemble. -/
example {V : ℝ → ℝ} {β : ℝ} {N : ℕ} (hβ : 0 < β) (hV : ContDiff ℝ 1 V)
    (hZ : Integrable (betaEnsembleWeight V β N))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf_bdd : ∃ C, ∀ u, |f u| ≤ C)
    (hf'_bdd : ∃ C, ∀ u, |deriv f u| ≤ C)
    (hVf : ∀ i, Integrable (fun x : Fin N → ℝ ↦ deriv V (x i) * f (x i)) (betaEnsemble V β N)) :
    ∫ x, (N : ℝ)⁻¹ * ∑ i, deriv V (x i) * f (x i) ∂(betaEnsemble V β N) =
      ∫ x, (N : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, dslope f (x i) (x j) ∂(betaEnsemble V β N) +
        (2 / β - 1) * (N : ℝ)⁻¹ * ∫ x, (N : ℝ)⁻¹ * ∑ i, deriv f (x i) ∂(betaEnsemble V β N) :=
  betaEnsemble_loopEquation hβ hV hZ hf hf_bdd hf'_bdd hVf

/-- The Schwinger–Dyson equations of the GUE, for a product of traces of powers. -/
example {n : Type*} [Fintype n] [LinearOrder n] {ι : Type*} [DecidableEq ι] (k : ℕ)
    (s : Finset ι) (m : ι → ℕ) :
    ∫ A, (A ^ (k + 1)).trace * ∏ r ∈ s, (A ^ m r).trace ∂gaussianUnitaryEnsemble n =
      ∑ l ∈ Finset.range k,
          ∫ A, (A ^ l).trace * (A ^ (k - 1 - l)).trace * ∏ r ∈ s, (A ^ m r).trace
            ∂gaussianUnitaryEnsemble n +
        ∑ r ∈ s, (m r : ℂ) * ∫ A, (A ^ (k + m r - 1)).trace *
          ∏ r' ∈ s.erase r, (A ^ m r').trace ∂gaussianUnitaryEnsemble n :=
  integral_trace_pow_succ_mul_prod_gaussianUnitaryEnsemble k s m

open scoped Matrix.Norms.L2Operator in
/-- Weyl's inequality for the eigenvalues of Hermitian matrices, over `ℝ` or `ℂ`, in the operator
norm. -/
example {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜] {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin (Fintype.card n)) :
    |hA.eigenvalues₀ k - hB.eigenvalues₀ k| ≤ ‖A - B‖ :=
  hA.abs_eigenvalues₀_sub_eigenvalues₀_le hB k

/-- The sine kernel is positive semidefinite. -/
example {k : ℕ} (x : Fin k → ℝ) : (Matrix.of fun i j ↦ sineKernel (x i - x j)).PosSemidef :=
  posSemidef_sineKernel x
