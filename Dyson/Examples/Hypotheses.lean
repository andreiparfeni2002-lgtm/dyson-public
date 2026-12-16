/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.Ensemble.ErdosRenyi
public import Dyson.Ensemble.Rademacher
public import Dyson.Ensemble.Wigner.ToComplex
public import Dyson.GlobalLaw.MarchenkoPastur
public import Dyson.LocalLaw.Rigidity
public import Dyson.Universality.Bulk
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Probability.ProductMeasure

/-!
# The hypotheses of the main theorems can be met

A theorem whose hypotheses nothing satisfies is true and says nothing. This file shows, for each
of the main theorems stated in the library, an explicit sequence of random matrices that
satisfies all of its hypotheses at once. The example is always the matrix of independent random
signs, `ProbabilityTheory.rademacherEnsemble`, which is not Gaussian; for the statements about
complex Hermitian matrices, which ask for a covariance that is not degenerate, it is the matrix
of complex signs, `ProbabilityTheory.complexRademacherEnsemble`.

Everything in this file is proved.

## Main results

* `ProbabilityTheory.exists_isWigner_lindebergCondition`: the hypotheses of the semicircle law
  for a sequence of laws.
* `ProbabilityTheory.exists_hasWignerLaw_lindebergCondition`: the hypotheses of the semicircle
  law almost surely, with all the matrices on one probability space.
* `ProbabilityTheory.exists_isGeneralizedWigner_hasMomentBounds`: the hypotheses of the local
  semicircle law and of rigidity.
* `ProbabilityTheory.exists_isSubexponentialWigner`: the hypotheses of the local semicircle law,
  of delocalization, of the density of eigenvalues on the optimal scale and of rigidity, for
  Wigner matrices with subexponential tails.
* `ProbabilityTheory.exists_hasIndependentStandardizedEntries_integral_norm_pow_four_le`: the
  hypotheses of the Marchenko–Pastur law, with ratio `1`.
* `ProbabilityTheory.exists_isWigner_hasMomentBounds_apply_self_eq_zero`: the hypotheses of the
  local semicircle law for Wigner matrices, by a matrix with zero diagonal.
* `ProbabilityTheory.exists_isGeneralizedWigner_hasMomentBound_real`: the hypotheses of
  the bulk universality theorems for real symmetric matrices.
* `ProbabilityTheory.exists_isGeneralizedWigner_hasNondegenerateCovariance`: the hypotheses of
  the bulk universality theorems for complex Hermitian matrices.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace ProbabilityTheory

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The matrix of random signs has every moment of every entry bounded by `1`. -/
theorem hasMomentBounds_rademacherEnsemble {n : Type*} [Fintype n] [LinearOrder n] :
    HasMomentBounds (fun _ ↦ 1) (rademacherEnsemble 𝕜 n) :=
  fun p i j ↦ ⟨memLp_apply_rademacherEnsemble i j p,
    (integral_norm_pow_rademacherEnsemble i j p).le⟩

/-- The matrices of random signs satisfy the Lindeberg condition. -/
theorem lindebergCondition_rademacherEnsemble :
    LindebergCondition fun N ↦ rademacherEnsemble 𝕜 (Fin N) :=
  lindebergCondition_of_hasMomentBounds fun _ ↦ hasMomentBounds_rademacherEnsemble

/-- **The hypotheses of the semicircle law for a sequence of laws can be met.** -/
theorem exists_isWigner_lindebergCondition :
    ∃ μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜),
      (∀ N, IsWigner (μ N)) ∧ LindebergCondition μ :=
  ⟨fun N ↦ rademacherEnsemble 𝕜 (Fin N), fun _ ↦ isWigner_rademacherEnsemble,
    lindebergCondition_rademacherEnsemble⟩

/-- **The hypotheses of the semicircle law, almost surely, can be met**: there is a probability
space carrying Wigner matrices of every size that satisfy the Lindeberg condition. The space is
the product of the spaces of matrices, with independent matrices of random signs. -/
theorem exists_hasWignerLaw_lindebergCondition :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : ∀ N : ℕ, Ω → Matrix (Fin N) (Fin N) ℝ),
      (∀ N, HasWignerLaw (X N) P) ∧ LindebergCondition fun N ↦ P.map (X N) := by
  let μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℝ) := fun N ↦ rademacherEnsemble ℝ (Fin N)
  have hmap : ∀ N, (Measure.infinitePi μ).map (fun ω ↦ ω N) = μ N :=
    fun N ↦ Measure.infinitePi_map_eval μ N
  refine ⟨∀ N : ℕ, Matrix (Fin N) (Fin N) ℝ, inferInstance, Measure.infinitePi μ,
    fun N ω ↦ ω N, fun N ↦ ⟨(measurable_pi_apply N).aemeasurable, ?_⟩, ?_⟩
  · rw [hmap]
    exact isWigner_rademacherEnsemble
  · simp_rw [hmap]
    exact lindebergCondition_rademacherEnsemble

/-- **The hypotheses of the local semicircle law and of rigidity can be met.** -/
theorem exists_isGeneralizedWigner_hasMomentBounds :
    ∃ (μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℂ)) (c C : ℝ) (M : ℕ → ℝ),
      0 < c ∧ (∀ N, IsGeneralizedWigner c C (μ N)) ∧ ∀ N, HasMomentBounds M (μ N) :=
  ⟨fun N ↦ rademacherEnsemble ℂ (Fin N), 1, 1, fun _ ↦ 1, one_pos,
    fun _ ↦ isGeneralizedWigner_rademacherEnsemble, fun _ ↦ hasMomentBounds_rademacherEnsemble⟩

/-- A probability law on matrices whose entries are bounded by `1` in absolute value has
subexponential tails, with constant `1 / 3`. -/
theorem hasSubexponentialTails_of_ae_norm_le_one {n : Type*} {μ : Measure (Matrix n n 𝕜)}
    [IsProbabilityMeasure μ] (h : ∀ i j, ∀ᵐ A ∂μ, ‖A i j‖ ≤ 1) :
    HasSubexponentialTails (1 / 3) μ := by
  intro i j x hx
  rcases le_or_gt 1 x with h1 | h1
  · have h0 : μ {A | x < ‖A i j‖} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [h i j] with A hA
      simp only [not_lt]
      exact hA.trans h1
    rw [h0]
    exact zero_le
  · have hpow : x ^ (1 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hx.le h1.le (by norm_num)
    have hexp : Real.exp (-1) ≤ Real.exp (-x ^ (1 / 3 : ℝ)) :=
      Real.exp_le_exp.2 (neg_le_neg hpow)
    have h3 : (1 : ℝ) ≤ 3 * Real.exp (-1) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos 1)]
      linarith [Real.exp_one_lt_three]
    have h4 : (1 : ℝ) ≤ (1 / 3 : ℝ)⁻¹ * Real.exp (-x ^ (1 / 3 : ℝ)) := by
      rw [show (1 / 3 : ℝ)⁻¹ = 3 by norm_num]
      exact h3.trans (mul_le_mul_of_nonneg_left hexp (by norm_num))
    exact prob_le_one.trans (ENNReal.one_le_ofReal.2 h4)

/-- The random signs are real over either scalar field, with diagonal variance `1` and
absolute value `1`. Their tails are bounded by `3 * exp (-x ^ (1/3))`. Dividing the matrix by
`√N` gives the real symmetric case of Definition 2.1 in Bourgade's chapter draft. -/
theorem isSubexponentialWigner_rademacherEnsemble {n : Type*} [Fintype n] [LinearOrder n] :
    IsSubexponentialWigner 1 (1 / 3) (rademacherEnsemble 𝕜 n) :=
  ⟨isWigner_rademacherEnsemble, fun i ↦ integral_norm_pow_rademacherEnsemble i i 2,
    hasSubexponentialTails_of_ae_norm_le_one fun i j ↦
      (ae_norm_apply_rademacherEnsemble i j).mono fun _ h ↦ h.le⟩

/-- **The hypotheses of delocalization, of the density of eigenvalues on the optimal scale and
of rigidity can be met**, for Wigner matrices with subexponential tails. -/
theorem exists_isSubexponentialWigner :
    ∃ (μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℂ)) (C₀ c : ℝ),
      0 < C₀ ∧ 0 < c ∧ ∀ N, IsSubexponentialWigner C₀ c (μ N) :=
  ⟨fun N ↦ rademacherEnsemble ℂ (Fin N), 1, 1 / 3, one_pos, by norm_num,
    fun _ ↦ isSubexponentialWigner_rademacherEnsemble⟩

/-- **The hypotheses of the Marchenko–Pastur law can be met**, with as many rows as columns, so
with ratio `1`. -/
theorem exists_hasIndependentStandardizedEntries_integral_norm_pow_four_le :
    ∃ (μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜)) (M : ℝ),
      Tendsto (fun N : ℕ ↦ (N : ℝ) / N) atTop (𝓝 1) ∧
      (∀ N, HasIndependentStandardizedEntries (μ N)) ∧
      ∀ N i j, MemLp (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ A i j) 4 (μ N) ∧
        ∫ A, ‖A i j‖ ^ 4 ∂μ N ≤ M := by
  refine ⟨fun N ↦ independentEnsemble fun _ ↦ rademacher 𝕜, 1, ?_,
    fun _ ↦ hasIndependentStandardizedEntries_independentEnsemble_rademacher, fun N i j ↦ ⟨?_, ?_⟩⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [div_self (by exact_mod_cast hN.ne')]
  · have h : MemLp id 4 ((independentEnsemble fun _ : Fin N × Fin N ↦ rademacher 𝕜).map
        fun A ↦ A i j) := by
      rw [independentEnsemble_map_apply]
      exact memLp_rademacher _ _
    exact (memLp_map_measure_iff aestronglyMeasurable_id
      Matrix.measurable_apply.aemeasurable).1 h
  · have h := integral_map (μ := independentEnsemble fun _ : Fin N × Fin N ↦ rademacher 𝕜)
      (φ := fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ A i j) Matrix.measurable_apply.aemeasurable
      (f := fun x : 𝕜 ↦ ‖x‖ ^ 4) (measurable_norm.pow_const 4).aestronglyMeasurable
    rw [← h, independentEnsemble_map_apply, integral_norm_pow_rademacher]

/-- The matrix of complex signs has nondegenerate covariance, with constant `1 / 2`. -/
theorem hasNondegenerateCovariance_complexRademacherEnsemble {n : Type*} [Fintype n]
    [LinearOrder n] : HasNondegenerateCovariance (1 / 2) (complexRademacherEnsemble n) := by
  intro i j hij w hw
  have hV := hasVarianceProfile_complexRademacherEnsemble (n := n)
  have hm : Measurable fun z : ℂ ↦ (w * z).re ^ 2 := by fun_prop
  rw [variance_re_mul_apply_of_integral_eq_zero (hV.integrable_apply i j)
    (hV.integral_eq_zero i j), ← integral_re_mul_sq_complexRademacher hw,
    ← complexRademacherEnsemble_map_apply_of_ne hij,
    integral_map Matrix.measurable_apply.aemeasurable hm.aestronglyMeasurable]

/-- **The hypotheses of the bulk universality theorems for real symmetric matrices can be met**
by matrices that are not Gaussian: the matrices of random signs are generalized Wigner matrices
with bounded moments of order `5` and subexponential tails. -/
theorem exists_isGeneralizedWigner_hasMomentBound_real :
    ∃ (μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℝ)) (c C ε : ℝ) (K : ℝ≥0) (ϑ : ℝ),
      0 < c ∧ (∀ N, IsGeneralizedWigner c C (μ N)) ∧ 0 < ε ∧
      (∀ N, HasMomentBound (4 + ε) K (μ N)) ∧
      0 < ϑ ∧ ∀ N, HasSubexponentialTails ϑ (μ N) :=
  ⟨fun N ↦ rademacherEnsemble ℝ (Fin N), 1, 1, 1, 1, 1 / 3, one_pos,
    fun _ ↦ isGeneralizedWigner_rademacherEnsemble, one_pos,
    fun _ ↦ hasMomentBound_one_of_ae_norm_eq_one
      (fun i j ↦ ae_norm_apply_rademacherEnsemble i j) _,
    by norm_num,
    fun _ ↦ hasSubexponentialTails_of_ae_norm_le_one fun i j ↦
      (ae_norm_apply_rademacherEnsemble i j).mono fun _ h ↦ h.le⟩

/-- **The hypotheses of the bulk universality theorems for complex Hermitian matrices can be
met** by matrices that are not Gaussian: the matrices of complex signs are generalized Wigner
matrices with nondegenerate covariance, bounded moments of order `5` and subexponential tails.
The matrix of real signs, seen as a complex matrix, does not have nondegenerate covariance
(`not_hasNondegenerateCovariance_of_ae_im_eq_zero`). -/
theorem exists_isGeneralizedWigner_hasNondegenerateCovariance :
    ∃ (μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℂ)) (c C c' ε : ℝ) (K : ℝ≥0) (ϑ : ℝ),
      0 < c ∧ (∀ N, IsGeneralizedWigner c C (μ N)) ∧
      0 < c' ∧ (∀ N, HasNondegenerateCovariance c' (μ N)) ∧ 0 < ε ∧
      (∀ N, HasMomentBound (4 + ε) K (μ N)) ∧
      0 < ϑ ∧ ∀ N, HasSubexponentialTails ϑ (μ N) :=
  ⟨fun N ↦ complexRademacherEnsemble (Fin N), 1, 1, 1 / 2, 1, 1, 1 / 3, one_pos,
    fun _ ↦ isGeneralizedWigner_complexRademacherEnsemble, by norm_num,
    fun _ ↦ hasNondegenerateCovariance_complexRademacherEnsemble, one_pos,
    fun _ ↦ hasMomentBound_one_of_ae_norm_eq_one
      (fun i j ↦ ae_norm_apply_complexRademacherEnsemble i j) _,
    by norm_num,
    fun _ ↦ hasSubexponentialTails_of_ae_norm_le_one fun i j ↦
      (ae_norm_apply_complexRademacherEnsemble i j).mono fun _ h ↦ h.le⟩

/-- A probability law on matrices whose entries are bounded by `B` in absolute value has moments
bounded by the powers of `B`. -/
theorem hasMomentBounds_of_ae_norm_le {n : Type*} {μ : Measure (Matrix n n 𝕜)}
    [IsProbabilityMeasure μ] {B : ℝ} (h : ∀ i j, ∀ᵐ A ∂μ, ‖A i j‖ ≤ B) :
    HasMomentBounds (fun p ↦ B ^ p) μ := by
  intro p i j
  have hm : Measurable fun A : Matrix n n 𝕜 ↦ A i j := Matrix.measurable_apply
  refine ⟨(MemLp.of_bound hm.aestronglyMeasurable B (h i j)).mono_exponent le_top, ?_⟩
  have hB : 0 ≤ B := by
    obtain ⟨A, hA⟩ := (h i j).exists
    exact (norm_nonneg _).trans hA
  calc ∫ A, ‖A i j‖ ^ p ∂μ ≤ ∫ _, B ^ p ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun A ↦ by positivity) (integrable_const _)
          ((h i j).mono fun A hA ↦ pow_le_pow_left₀ (norm_nonneg _) hA p)
    _ = B ^ p := by simp

/-- **The hypotheses of the local semicircle law for Wigner matrices can be met by a matrix with
zero diagonal**: independent signs above the diagonal and `0` on it, seen as a complex matrix.
Its variance profile has zeros on the diagonal and rows summing to `N - 1`, so that it is not a
generalized Wigner matrix in the sense of `IsGeneralizedWigner` for any constants. -/
theorem exists_isWigner_hasMomentBounds_apply_self_eq_zero :
    ∃ (μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℂ)) (M : ℕ → ℝ),
      (∀ N, IsWigner (μ N)) ∧ (∀ N, HasMomentBounds M (μ N)) ∧
      ∀ N (i : Fin N), ∀ᵐ A ∂μ N, A i i = 0 := by
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hΦ : ∀ N : ℕ, Measurable fun A : Matrix (Fin N) (Fin N) ℝ ↦ A.map RCLike.toComplex :=
    fun N ↦ Matrix.measurable_map_toComplex
  have hW : ∀ N : ℕ, IsWigner ((centredErdosRenyiEnsemble (1 / 2) (Fin N)).map
      fun A : Matrix (Fin N) (Fin N) ℝ ↦ A.map RCLike.toComplex) := fun N ↦
    (isWigner_centredErdosRenyiEnsemble hp hp1).map_toComplex
  refine ⟨fun N ↦ (centredErdosRenyiEnsemble (1 / 2) (Fin N)).map
    fun A : Matrix (Fin N) (Fin N) ℝ ↦ A.map RCLike.toComplex,
    fun p ↦ (1 / √((1 / 2 : ℝ) * (1 - 1 / 2))) ^ p, hW, fun N ↦ ?_, fun N i ↦ ?_⟩
  · have := (hW N).isProbabilityMeasure
    refine hasMomentBounds_of_ae_norm_le fun i j ↦ ?_
    refine (ae_map_iff (hΦ N).aemeasurable (measurableSet_le
      Matrix.measurable_apply.norm measurable_const)).2 ?_
    filter_upwards [ae_norm_apply_centredErdosRenyiEnsemble_le hp.le hp1.le i j] with A hA
    simpa [RCLike.norm_toComplex] using hA
  · refine (ae_map_iff (hΦ N).aemeasurable (measurableSet_eq_fun
      Matrix.measurable_apply measurable_const)).2 ?_
    have h0 : ∀ᵐ x ∂(centredErdosRenyiEnsemble (1 / 2) (Fin N)).map (fun A ↦ A i i), x = 0 := by
      rw [centredErdosRenyiEnsemble_map_apply_self hp.le hp1.le]
      simp [ae_dirac_eq]
    filter_upwards [ae_of_ae_map Matrix.measurable_apply.aemeasurable h0] with A hA
    simp [hA]

end ProbabilityTheory
