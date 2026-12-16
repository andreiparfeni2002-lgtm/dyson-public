/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.Ensemble.Beta
public import Dyson.Probability.SpectralStatistics
public import Dyson.LinearAlgebra.Matrix.OrderedEigenvalues
public import Dyson.Probability.CorrelationMeasure
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Correlation measures of the eigenvalues of a random matrix

The `k`-point correlation measure of the eigenvalues of a random matrix of size `N` is the
correlation measure of the configuration of its `N` eigenvalues:

`ρ_k B = 𝔼 #{(i₁, …, i_k) pairwise distinct : (λ i₁, …, λ i_k) ∈ B}`.

It is the object in terms of which local eigenvalue statistics, and their universality, are
stated.

## Main definitions

* `ProbabilityTheory.eigenvalueCorrelationMeasure μ k`: the `k`-point correlation measure of the
  eigenvalues of a random matrix with law `μ`.

## Main results

* `Matrix.aemeasurable_orderedEigenvalues`: the ordered eigenvalues are a measurable function of
  a Hermitian matrix, so that the definition is not vacuous.
* `ProbabilityTheory.lintegral_eigenvalueCorrelationMeasure`: the defining property,
  `∫ f ∂ρ_k = 𝔼 ∑ f (λ i₁, …, λ i_k)`, the sum being over `k`-tuples of distinct indices.
* `ProbabilityTheory.lintegral_eigenvalueCorrelationMeasure_one`: the one-point correlation
  measure is `N` times the mean spectral measure.
* `ProbabilityTheory.correlationMeasure_betaEnsemble`: for a β-ensemble the `k`-point correlation
  measure is `N (N - 1) ⋯ (N - k + 1)` times the law of the first `k` particles.

## Conventions

* The matrix is not rescaled: `eigenvalueCorrelationMeasure μ k` is about the eigenvalues of `A`
  itself. Statements about `A / √N` push `μ` forward first.
* The eigenvalues enter through `Matrix.orderedEigenvalues`. The order plays no role: correlation
  measures do not depend on the labelling.

## References

* Erdős, Yau, *A dynamical approach to random matrix theory*, Definition 4.2.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}

/-- **The `k`-point correlation measure of the eigenvalues** of a random matrix with law `μ`: on
a measurable set `B` it is the mean number of `k`-tuples of eigenvalues with distinct indices
that lie in `B`. An eigenvalue of multiplicity `m` appears under `m` indices.

This is the description for a law carried by Hermitian matrices. In general the points are
`Matrix.orderedEigenvalues A`, the quantiles of `Matrix.realSpectralMeasure A`: for a complex
matrix that is not Hermitian, the real parts of the eigenvalues in increasing order; for a real
matrix that is not symmetric, a list built from its real eigenvalues only and completed by the
junk value `0`. -/
noncomputable def eigenvalueCorrelationMeasure (μ : Measure (Matrix (Fin N) (Fin N) 𝕜)) (k : ℕ) :
    Measure (Fin k → ℝ) :=
  correlationMeasure (μ.map Matrix.orderedEigenvalues) k

/-- The mass that the spectral measure gives to a half line is a measurable function of the
matrix. -/
theorem _root_.Matrix.aemeasurable_realSpectralMeasure_real_Iic {n : Type*} [Fintype n]
    [DecidableEq n] {μ : Measure (Matrix n n 𝕜)}
    (hμ : ∀ᵐ A ∂μ, A.IsHermitian) (y : ℝ) :
    AEMeasurable (fun A : Matrix n n 𝕜 ↦ A.realSpectralMeasure.real (Set.Iic y)) μ := by
  -- continuous approximations of the indicator
  let f : ℕ → ℝ → ℝ := fun m x ↦ max 0 (min 1 (1 - (m : ℝ) * (x - y)))
  have hfc : ∀ m, Continuous (f m) := fun m ↦ by fun_prop
  have hmeas : ∀ m, AEMeasurable (fun A : Matrix n n 𝕜 ↦ ∫ x, f m x ∂A.realSpectralMeasure) μ :=
    fun m ↦ by
      have h := aestronglyMeasurable_integral_realSpectralMeasure hμ 1 (hfc m)
      simpa using h.aemeasurable
  refine aemeasurable_of_tendsto_metrizable_ae Filter.atTop hmeas ?_
  filter_upwards [hμ] with A hA
  have hfin : IsFiniteMeasure A.realSpectralMeasure := by
    rw [hA.realSpectralMeasure_eq]; infer_instance
  have hlim : ∀ x, Filter.Tendsto (fun m ↦ f m x) Filter.atTop
      (nhds ((Set.Iic y).indicator (fun _ ↦ (1 : ℝ)) x)) := by
    intro x
    by_cases hx : x ≤ y
    · have : ∀ m, f m x = 1 := fun m ↦ by
        have : (m : ℝ) * (x - y) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
        simp only [f]
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      simp [this, hx]
    · have hxy : 0 < x - y := by linarith [not_le.1 hx]
      rw [Set.indicator_of_notMem (by simpa using hx)]
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / (x - y))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop M] with m hm
      have h1 : 1 ≤ (m : ℝ) * (x - y) := by
        have : (M : ℝ) ≤ m := by exact_mod_cast hm
        calc (1 : ℝ) = 1 / (x - y) * (x - y) := by field_simp
          _ ≤ m * (x - y) := by gcongr; linarith
      simp only [f]
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have hdom := tendsto_integral_of_dominated_convergence (μ := A.realSpectralMeasure)
    (F := f) (f := (Set.Iic y).indicator fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
    (fun m ↦ (hfc m).aestronglyMeasurable) (integrable_const _)
    (fun m ↦ ae_of_all _ fun x ↦ by
      simp only [f, Real.norm_eq_abs]
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _))
    (ae_of_all _ hlim)
  rw [integral_indicator_const _ measurableSet_Iic] at hdom
  simpa using hdom

/-- **The ordered eigenvalues are a measurable function of the matrix**, up to a null set, for a
law carried by Hermitian matrices. -/
theorem _root_.Matrix.aemeasurable_orderedEigenvalues {μ : Measure (Matrix (Fin N) (Fin N) 𝕜)}
    (hμ : ∀ᵐ A ∂μ, A.IsHermitian) : AEMeasurable Matrix.orderedEigenvalues μ := by
  refine aemeasurable_pi_iff.2 fun k ↦ ?_
  have hnull : NullMeasurable (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ A.orderedEigenvalues k) μ := by
    have h : Measurable (fun A : NullMeasurableSpace (Matrix (Fin N) (Fin N) 𝕜) μ ↦
        Matrix.orderedEigenvalues (N := N) (𝕜 := 𝕜) A k) := by
      refine measurable_of_Iic fun y ↦ ?_
      have h1 : NullMeasurableSet {A : Matrix (Fin N) (Fin N) 𝕜 |
          (k + 1 : ℝ) / N ≤ A.realSpectralMeasure.real (Set.Iic y)} μ :=
        nullMeasurableSet_le aemeasurable_const
          (Matrix.aemeasurable_realSpectralMeasure_real_Iic hμ y)
      refine h1.congr ?_
      filter_upwards [hμ] with A hA
      exact (hA.orderedEigenvalues_le_iff k y).symm
    exact h
  exact hnull.aemeasurable

/-- The defining property of the correlation measures of the eigenvalues: the integral of `f`
against the `k`-point measure is the mean of the sum of `f` over the `k`-tuples of eigenvalues
with distinct indices. -/
theorem lintegral_eigenvalueCorrelationMeasure {μ : Measure (Matrix (Fin N) (Fin N) 𝕜)}
    (hμ : ∀ᵐ A ∂μ, A.IsHermitian) {k : ℕ} {f : (Fin k → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂eigenvalueCorrelationMeasure μ k =
      ∫⁻ A, ∑ e : Fin k ↪ Fin N, f (fun i ↦ A.orderedEigenvalues (e i)) ∂μ := by
  have hm : Measurable fun x : Fin N → ℝ ↦ ∑ e : Fin k ↪ Fin N, f fun i ↦ x (e i) :=
    Finset.measurable_sum _ fun e _ ↦ hf.comp (measurable_comp_embedding e)
  rw [eigenvalueCorrelationMeasure, lintegral_correlationMeasure hf,
    lintegral_map' hm.aemeasurable (Matrix.aemeasurable_orderedEigenvalues hμ)]

/-- **The one-point correlation measure of the eigenvalues is `N` times the mean spectral
measure**: `∫ f ∂ρ₁ = N * 𝔼 ∫ f ∂μ_A`. -/
theorem lintegral_eigenvalueCorrelationMeasure_one {μ : Measure (Matrix (Fin N) (Fin N) 𝕜)}
    (hμ : ∀ᵐ A ∂μ, A.IsHermitian) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f (y 0) ∂eigenvalueCorrelationMeasure μ 1 =
      N * ∫⁻ A, ∫⁻ x, f x ∂A.realSpectralMeasure ∂μ := by
  have hm : Measurable fun x : Fin N → ℝ ↦ ∑ i, f (x i) :=
    Finset.measurable_sum _ fun i _ ↦ hf.comp (measurable_pi_apply i)
  rw [eigenvalueCorrelationMeasure, lintegral_correlationMeasure_one hf,
    lintegral_map' hm.aemeasurable (Matrix.aemeasurable_orderedEigenvalues hμ),
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N)]
  refine lintegral_congr_ae ?_
  filter_upwards [hμ] with A hA
  rw [← hA.empirical_orderedEigenvalues, Measure.lintegral_empirical, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top N),
      one_mul]

/-- **The correlation measures of a β-ensemble**: the `k`-point correlation measure is
`N (N - 1) ⋯ (N - k + 1)` times the law of the first `k` particles. Erdős–Yau, Definition 4.2. -/
theorem correlationMeasure_betaEnsemble (V : ℝ → ℝ) (β : ℝ) {k : ℕ} (hk : k ≤ N) :
    correlationMeasure (betaEnsemble V β N) k =
      (N.descFactorial k : ℝ≥0∞) • (betaEnsemble V β N).map fun x (i : Fin k) ↦
        x (Fin.castLE hk i) := by
  have h := correlationMeasure_eq_smul_map (k := k) (betaEnsemble_map_comp_perm V β)
    (Fin.castLEEmb hk)
  rwa [Fintype.card_fin] at h

end ProbabilityTheory
