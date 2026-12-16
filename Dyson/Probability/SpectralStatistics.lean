/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.Ensemble.Wigner.ToComplex
public import Dyson.LinearAlgebra.Matrix.Resolvent
public import Dyson.Probability.RandomMeasure
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Measurability of spectral statistics

For a law on matrices carried by Hermitian matrices, the Stieltjes transform of the spectral
measure and the integral of a continuous function against it are measurable functions of the
matrix, up to a null set. The first is a normalized trace of a resolvent; the second is a limit
of traces of polynomials in the matrix, by the Weierstrass theorem.

These facts are used by the global law, and by everything that pushes a law on matrices forward
to a law on eigenvalues.

## Main results

* `ProbabilityTheory.aestronglyMeasurable_resolventTransform_realSpectralMeasure`
* `ProbabilityTheory.aestronglyMeasurable_integral_realSpectralMeasure`
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace ProbabilityTheory

/-- The Stieltjes transform of the spectral measure of a real multiple of a Hermitian matrix, as
the normalized trace of the resolvent of the image of the matrix over the complex numbers. -/
theorem _root_.Matrix.IsHermitian.resolventTransform_realSpectralMeasure_smul_eq {n : Type*}
    [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (c : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform ((c : 𝕜) • A).realSpectralMeasure z =
      (Fintype.card n : ℂ)⁻¹ * (((c : ℂ) • A.map RCLike.toComplex).greenFunction z).trace := by
  have hH : ((c : ℂ) • A.map RCLike.toComplex).IsHermitian := by
    rw [← Matrix.map_toComplex_smul_ofReal]
    exact (hA.smul_ofReal c).map_toComplex
  rw [← (hA.smul_ofReal c).realSpectralMeasure_map_toComplex, Matrix.map_toComplex_smul_ofReal,
    hH.resolventTransform_realSpectralMeasure_eq_trace_greenFunction hz]

/-- The normalized trace of the resolvent of the image over the complex numbers of a real
multiple of a matrix is a measurable function of the matrix. -/
theorem measurable_trace_greenFunction_smul_map_toComplex {n : Type*} [Fintype n]
    [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜] (c : ℝ) (z : ℂ) :
    Measurable fun A : Matrix n n 𝕜 ↦ (Fintype.card n : ℂ)⁻¹ *
      (((c : ℂ) • A.map RCLike.toComplex).greenFunction z).trace := by
  have h1 : Measurable fun A : Matrix n n 𝕜 ↦ (c : ℂ) • A.map RCLike.toComplex :=
    Measurable.of_eval_matrix _ fun i j ↦ by
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      exact (RCLike.continuous_toComplex.measurable.comp Matrix.measurable_apply).const_mul _
  have h3 : Measurable fun B : Matrix n n ℂ ↦ B.trace := by
    unfold Matrix.trace
    exact Finset.measurable_fun_sum _ fun i _ ↦ Matrix.measurable_apply
  exact (h3.comp ((Matrix.measurable_greenFunction z).comp h1)).const_mul _

/-- The Stieltjes transform of the spectral measure is a measurable function of the matrix, up
to a null set, for a law carried by Hermitian matrices. -/
theorem aestronglyMeasurable_resolventTransform_realSpectralMeasure {n : Type*} [Fintype n]
    [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜] {μ : Measure (Matrix n n 𝕜)}
    (hμ : ∀ᵐ A ∂μ, A.IsHermitian) (c : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    AEStronglyMeasurable
      (fun A : Matrix n n 𝕜 ↦ resolventTransform ((c : 𝕜) • A).realSpectralMeasure z) μ := by
  refine (measurable_trace_greenFunction_smul_map_toComplex c z).aestronglyMeasurable.congr ?_
  filter_upwards [hμ] with A hA
  exact (hA.resolventTransform_realSpectralMeasure_smul_eq c hz).symm

/-- Integrating a continuous function against the spectral measure is a measurable function of
the matrix, up to a null set, for a law carried by Hermitian matrices. -/
theorem aestronglyMeasurable_integral_realSpectralMeasure {n : Type*} [Fintype n]
    [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜] {μ : Measure (Matrix n n 𝕜)}
    (hμ : ∀ᵐ A ∂μ, A.IsHermitian) (c : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    AEStronglyMeasurable
      (fun A : Matrix n n 𝕜 ↦ ∫ x, f x ∂((c : 𝕜) • A).realSpectralMeasure) μ := by
  have hex : ∀ k : ℕ, ∃ p : Polynomial ℝ, ∀ x ∈ Set.Icc (-(k : ℝ)) k,
      |p.eval x - f x| < 1 / ((k : ℝ) + 1) := fun k ↦
    exists_polynomial_near_of_continuousOn _ _ f hf.continuousOn _ (by positivity)
  choose p hp using hex
  let F : ℕ → Matrix n n 𝕜 → ℝ := fun k A ↦ ∑ j ∈ Finset.range ((p k).natDegree + 1),
    (p k).coeff j * ((Fintype.card n : ℝ)⁻¹ * RCLike.re ((((c : 𝕜) • A) ^ j).trace))
  have hpow : ∀ j : ℕ, Continuous fun A : Matrix n n 𝕜 ↦ (((c : 𝕜) • A) ^ j).trace := fun j ↦
    Continuous.matrix_trace ((continuous_id.const_smul (c : 𝕜)).pow j)
  have hF : ∀ k, Continuous (F k) := fun k ↦ continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (continuous_const.mul (RCLike.continuous_re.comp (hpow j)))
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hF k).aestronglyMeasurable) ?_
  filter_upwards [hμ] with A hA
  have hH := hA.smul_ofReal c
  have e1 : ∀ j : ℕ, (Fintype.card n : ℝ)⁻¹ * RCLike.re ((((c : 𝕜) • A) ^ j).trace) =
      (Fintype.card n : ℝ)⁻¹ * ∑ i, hH.eigenvalues i ^ j := fun j ↦ by
    rw [← hH.integral_pow_realSpectralMeasure, hH.integral_realSpectralMeasure, smul_eq_mul]
  have hFk : ∀ k, F k A = (Fintype.card n : ℝ)⁻¹ • ∑ i, (p k).eval (hH.eigenvalues i) :=
    fun k ↦ by
      rw [smul_eq_mul, Finset.mul_sum]
      simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [e1 j, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hH.integral_realSpectralMeasure]
  simp_rw [hFk]
  refine Tendsto.const_smul (tendsto_finsetSum _ fun i _ ↦ ?_) _
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun k ↦ dist_nonneg) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop ⌈|hH.eigenvalues i|⌉₊] with k hk
  rw [Real.dist_eq]
  have hle : |hH.eigenvalues i| ≤ k := (Nat.le_ceil _).trans (Nat.cast_le.2 hk)
  exact (hp k _ (Set.mem_Icc.2 (abs_le.1 hle))).le

/-- **The spectral measure of a random Hermitian matrix of positive size is a random probability
measure**, for the matrix multiplied by a real constant. -/
theorem isRandomProbabilityMeasure_realSpectralMeasure {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {𝕜 : Type*} [RCLike 𝕜] {μ : Measure (Matrix n n 𝕜)}
    (hH : ∀ᵐ A ∂μ, A.IsHermitian) (c : ℝ) :
    IsRandomProbabilityMeasure μ fun A ↦ ((c : 𝕜) • A).realSpectralMeasure :=
  ⟨hH.mono fun _ hA ↦ (hA.smul_ofReal c).isProbabilityMeasure_realSpectralMeasure,
    fun f ↦ aestronglyMeasurable_integral_realSpectralMeasure hH c f.continuous⟩

end ProbabilityTheory
