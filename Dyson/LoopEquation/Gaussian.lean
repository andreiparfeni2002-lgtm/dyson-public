/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.Ensemble.GaussianDivisible
public import Dyson.Probability.GaussianIntegrationByParts
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# The Schwinger–Dyson equations of the GUE

The Schwinger–Dyson equations of the GUE are what Gaussian integration by parts gives for
traces of powers of the matrix. With `A` of law `gaussianUnitaryEnsemble n`, whose entries have
variance `1`,

`𝔼 [tr (A ^ (k + 1)) * ∏ r, tr (A ^ m r)]`
`  = ∑ l < k, 𝔼 [tr (A ^ l) * tr (A ^ (k - 1 - l)) * ∏ r, tr (A ^ m r)]`
`    + ∑ r, m r * 𝔼 [tr (A ^ (k + m r - 1)) * ∏ r' ≠ r, tr (A ^ m r')]`.

Since `tr (A ^ 0)` is the size of the matrix, this determines every mixed moment of the traces
by induction on the total degree. This file proves the equations for the matrix itself, from
the independence and the Gaussian law of its entries. The joint law of the eigenvalues is not
used.

## Main statements

* `ProbabilityTheory.isGaussian_hermitianEnsemble`: a Hermitian ensemble with Gaussian entries
  is a Gaussian measure on the space of matrices. In particular the GOE and the GUE are.
* `ProbabilityTheory.integral_trace_mul_smul_gaussianUnitaryEnsemble`,
  `ProbabilityTheory.integral_mul_mul_apply_gaussianUnitaryEnsemble`,
  `ProbabilityTheory.integral_trace_mul_mul_mul_gaussianUnitaryEnsemble`: the contractions
  `𝔼 [tr (B M) • T B] = T M` for complex linear `T`, `𝔼 [B M B] = tr M • 1` entry by entry, and
  `𝔼 [tr (B M B N)] = tr M * tr N`.
* `ProbabilityTheory.integral_trace_mul_smul_eq_integral_fderiv_gaussianUnitaryEnsemble`:
  integration by parts for the GUE, `𝔼 [tr (A M) • F A] = 𝔼 [F' A M]`, for a complex
  differentiable `F` of temperate growth.
* `ProbabilityTheory.integral_apply_smul_gaussianUnitaryEnsemble`: the same for one entry,
  `𝔼 [A i j • F A] = 𝔼 [F' A (single j i 1)]`, where `F' A (single j i 1)` is the partial
  derivative of `F` in the entry `(j, i)`.
* `ProbabilityTheory.integral_trace_pow_succ_mul_gaussianUnitaryEnsemble`: the Schwinger–Dyson
  equation with a multiplier `Φ`,
  `𝔼 [tr (A ^ (k + 1)) * Φ A] = ∑ l < k, 𝔼 [tr (A ^ l) * tr (A ^ (k - 1 - l)) * Φ A]`
  `  + 𝔼 [Φ' A (A ^ k)]`.
* `ProbabilityTheory.integral_trace_pow_succ_mul_prod_gaussianUnitaryEnsemble`: the equations for
  products of traces of powers, displayed above.
* `ProbabilityTheory.integral_trace_gaussianUnitaryEnsemble`,
  `ProbabilityTheory.integral_trace_sq_gaussianUnitaryEnsemble`,
  `ProbabilityTheory.integral_trace_mul_trace_gaussianUnitaryEnsemble`,
  `ProbabilityTheory.integral_trace_pow_four_gaussianUnitaryEnsemble`: the values
  `𝔼 [tr A] = 0`, `𝔼 [tr (A ^ 2)] = N ^ 2`, `𝔼 [(tr A) ^ 2] = N` and
  `𝔼 [tr (A ^ 4)] = 2 * N ^ 3 + N`, with `N` the size of the matrix, read off the equations.

## Implementation notes

Derivatives of functions of a matrix need a norm on the space of matrices. The statements that
mention a derivative, and the hypothesis of temperate growth, use the operator norm of
`Matrix.Norms.L2Operator`, opened locally, as elsewhere in this library. Any other norm gives the
same derivative, but not the same term in Lean. The contractions and the equations for traces
mention no norm.

The proof applies `ProbabilityTheory.IsGaussian.integral_bilin_eq_integral_integral_fderiv` to
the pairing `(A, X) ↦ tr (A X)` and the function `A ↦ Φ A • A ^ k`, and computes the integral in
the independent copy with the contractions. These come from the covariance of the entries,
`ProbabilityTheory.integral_apply_mul_apply_gaussianUnitaryEnsemble`.

Only complex differentiable functions are treated: for these the derivative in the entry
`(j, i)` is defined although the matrix unit is not Hermitian. The GOE is not treated; its
covariance has one more term, and so have its equations.

## References

* Guionnet, *Asymptotics of random matrices and related models: the uses of Dyson–Schwinger
  equations*, Lemma 2.1 and (2.6). There the matrix is divided by `√N` and the traces of the
  second factors are centred; the equations of this file are for the matrix with entries of
  variance `1`, and nothing is centred.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset

namespace ProbabilityTheory

variable {n : Type*} [Fintype n] [LinearOrder n]

section Hermitian

variable {𝕜 : Type*} [RCLike 𝕜] {ν : {p : n × n // p.1 ≤ p.2} → Measure 𝕜}

/-- A Hermitian ensemble whose entries on and above the diagonal are Gaussian is a Gaussian
measure on the space of matrices. -/
instance isGaussian_hermitianEnsemble [∀ p, IsGaussian (ν p)] :
    IsGaussian (hermitianEnsemble ν) :=
  isGaussian_map_of_measurable (L := Matrix.hermitianOfUpperCLM n 𝕜)
    Matrix.measurable_hermitianOfUpper

end Hermitian

instance : IsGaussian (gaussianOrthogonalEnsemble n) := by
  unfold gaussianOrthogonalEnsemble
  infer_instance

instance : IsGaussian (gaussianUnitaryEnsemble n) := by
  unfold gaussianUnitaryEnsemble
  have : ∀ p : {p : n × n // p.1 ≤ p.2}, IsGaussian
      (if p.1.1 = p.1.2 then (gaussianReal 0 1).map Complex.ofReal else stdComplexGaussian) :=
    fun p ↦ by split_ifs <;> infer_instance
  infer_instance

/-! ### Contractions -/

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

omit [CompleteSpace G] in
theorem integrable_apply_mul_apply_smul_gaussianUnitaryEnsemble (a b c d : n) (v : G) :
    Integrable (fun B : Matrix n n ℂ ↦ (B a b * B c d) • v) (gaussianUnitaryEnsemble n) :=
  ((memLp_apply_gaussianUnitaryEnsemble a b 2 (by simp)).integrable_mul
    (memLp_apply_gaussianUnitaryEnsemble c d 2 (by simp))).smul_const v

theorem integral_apply_mul_apply_smul_gaussianUnitaryEnsemble (a b c d : n) (v : G) :
    ∫ B, (B a b * B c d) • v ∂gaussianUnitaryEnsemble n = if a = d ∧ b = c then v else 0 := by
  rw [integral_smul_const, integral_apply_mul_apply_gaussianUnitaryEnsemble]
  split_ifs <;> simp

omit [LinearOrder n] [CompleteSpace G] in
private theorem trace_mul_smul_eq_sum [DecidableEq n] (M : Matrix n n ℂ)
    (T : Matrix n n ℂ →ₗ[ℂ] G) (B : Matrix n n ℂ) :
    (B * M).trace • T B =
      ∑ a, ∑ b, ∑ c, ∑ d, (B a b * B c d) • (M b a • T (Matrix.single c d 1)) := by
  have hT : T B = ∑ c, ∑ d, B c d • T (Matrix.single c d 1) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single B]
    simp only [map_sum]
    refine sum_congr rfl fun c _ ↦ sum_congr rfl fun d _ ↦ ?_
    rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hT, Matrix.trace, sum_smul]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, sum_smul]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [smul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [smul_sum]
  refine sum_congr rfl fun d _ ↦ ?_
  simp only [smul_smul]
  ring_nf

omit [LinearOrder n] in
private theorem mul_mul_apply_eq_sum (M B : Matrix n n ℂ) (a d : n) :
    (B * M * B) a d = ∑ c, ∑ b, (B a b * B c d) • M b c := by
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [Matrix.mul_apply, sum_mul]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [smul_eq_mul]
  ring

omit [CompleteSpace G] in
theorem integrable_trace_mul_smul_gaussianUnitaryEnsemble (M : Matrix n n ℂ)
    (T : Matrix n n ℂ →ₗ[ℂ] G) :
    Integrable (fun B : Matrix n n ℂ ↦ (B * M).trace • T B) (gaussianUnitaryEnsemble n) := by
  simp_rw [trace_mul_smul_eq_sum]
  exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦
      integrable_apply_mul_apply_smul_gaussianUnitaryEnsemble a b c d _

/-- For the GUE, `𝔼 [tr (B M) • T B] = T M` for every complex linear `T`. -/
theorem integral_trace_mul_smul_gaussianUnitaryEnsemble (M : Matrix n n ℂ)
    (T : Matrix n n ℂ →ₗ[ℂ] G) :
    ∫ B, (B * M).trace • T B ∂gaussianUnitaryEnsemble n = T M := by
  simp_rw [trace_mul_smul_eq_sum]
  have hint := fun a b c d ↦ integrable_apply_mul_apply_smul_gaussianUnitaryEnsemble (n := n)
    a b c d (M b a • T (Matrix.single c d 1))
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ integrable_finsetSum _
    fun c _ ↦ integrable_finsetSum _ fun d _ ↦ hint a b c d]
  simp_rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _
      fun c _ ↦ integrable_finsetSum _ fun d _ ↦ hint _ b c d,
    integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦ hint _ _ c d,
    integral_finsetSum _ fun d _ ↦ hint _ _ _ d,
    integral_apply_mul_apply_smul_gaussianUnitaryEnsemble]
  conv_rhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  simp [ite_and, Finset.sum_ite_eq, ← map_smul, Matrix.smul_single]

theorem integrable_mul_mul_apply_gaussianUnitaryEnsemble (M : Matrix n n ℂ) (a d : n) :
    Integrable (fun B : Matrix n n ℂ ↦ (B * M * B) a d) (gaussianUnitaryEnsemble n) := by
  simp_rw [mul_mul_apply_eq_sum]
  exact integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_apply_mul_apply_smul_gaussianUnitaryEnsemble a b c d _

/-- For the GUE, `𝔼 [B M B] = tr M • 1`, entry by entry. -/
theorem integral_mul_mul_apply_gaussianUnitaryEnsemble (M : Matrix n n ℂ) (a d : n) :
    ∫ B, (B * M * B) a d ∂gaussianUnitaryEnsemble n = if a = d then M.trace else 0 := by
  simp_rw [mul_mul_apply_eq_sum]
  have hint := fun b c ↦ integrable_apply_mul_apply_smul_gaussianUnitaryEnsemble (n := n)
    a b c d (M b c)
  rw [integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun b _ ↦ hint b c]
  simp_rw [integral_finsetSum _ fun b _ ↦ hint b _,
    integral_apply_mul_apply_smul_gaussianUnitaryEnsemble]
  by_cases had : a = d
  · simp [had, Matrix.trace]
  · simp [had]

theorem integrable_trace_mul_mul_mul_gaussianUnitaryEnsemble (M N : Matrix n n ℂ) :
    Integrable (fun B : Matrix n n ℂ ↦ (B * M * B * N).trace) (gaussianUnitaryEnsemble n) := by
  simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := _ * _ * _) (N := N)]
  exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun d _ ↦
    (integrable_mul_mul_apply_gaussianUnitaryEnsemble M a d).mul_const _

/-- For the GUE, `𝔼 [tr (B M B N)] = tr M * tr N`. -/
theorem integral_trace_mul_mul_mul_gaussianUnitaryEnsemble (M N : Matrix n n ℂ) :
    ∫ B, (B * M * B * N).trace ∂gaussianUnitaryEnsemble n = M.trace * N.trace := by
  have hint := fun a d ↦ (integrable_mul_mul_apply_gaussianUnitaryEnsemble M a d).mul_const
    (N d a)
  simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := _ * _ * _) (N := N)]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun d _ ↦ hint a d]
  simp_rw [integral_finsetSum _ fun d _ ↦ hint _ d, integral_mul_const,
    integral_mul_mul_apply_gaussianUnitaryEnsemble]
  simp [Matrix.trace, Finset.mul_sum, Finset.sum_mul]

omit [LinearOrder n] in
private theorem trace_mul_smul_sum_add (B : Matrix n n ℂ) (c d : ℂ) (k : ℕ)
    (X : ℕ → Matrix n n ℂ) (Y : Matrix n n ℂ) :
    (B * (c • ∑ i ∈ range k, X i + d • Y)).trace =
      ∑ i ∈ range k, c * (B * X i).trace + (B * Y).trace • d := by
  simp [Matrix.mul_add, Matrix.trace_sum, mul_sum, mul_comm]

omit [LinearOrder n] in
private theorem sum_trace_pow_mul_pow_mul_pow [DecidableEq n] (A : Matrix n n ℂ) (m k : ℕ) :
    ∑ i ∈ range m, (A ^ (m.pred - i) * A ^ k * A ^ i).trace = m * (A ^ (k + m - 1)).trace := by
  have h : ∀ i ∈ range m, (A ^ (m.pred - i) * A ^ k * A ^ i).trace = (A ^ (k + m - 1)).trace :=
    fun i hi ↦ by
      rw [← pow_add, ← pow_add]
      congr 2
      have := mem_range.mp hi
      have := Nat.pred_eq_sub_one (n := m)
      omega
  rw [sum_congr rfl h, sum_const, card_range, nsmul_eq_mul]

/-! ### Integration by parts for the GUE -/

section Stein

open scoped Matrix.Norms.L2Operator

/-- The GUE is centred. -/
theorem integral_id_gaussianUnitaryEnsemble : (gaussianUnitaryEnsemble n)[id] = 0 := by
  have h0 : ∫ A : Matrix n n ℂ, A ∂gaussianUnitaryEnsemble n = 0 := by
    ext a b
    have h := ((Matrix.entryLinearMap ℝ ℂ a b).toContinuousLinearMap).integral_comp_comm
      (IsGaussian.integrable_id (μ := gaussianUnitaryEnsemble n))
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.entryLinearMap_apply, id_eq] at h
    rw [Matrix.zero_apply, ← h]
    exact hasVarianceProfile_gaussianUnitaryEnsemble.integral_eq_zero a b
  simpa using h0

/-- **Integration by parts for the GUE.** For a complex differentiable `F` of temperate growth
and every matrix `M`, `𝔼 [tr (A M) • F A] = 𝔼 [F' A M]`. -/
theorem integral_trace_mul_smul_eq_integral_fderiv_gaussianUnitaryEnsemble (M : Matrix n n ℂ)
    {F : Matrix n n ℂ → G} (hF : F.HasTemperateGrowth) (hFc : Differentiable ℂ F) :
    ∫ A, (A * M).trace • F A ∂gaussianUnitaryEnsemble n =
      ∫ A, fderiv ℂ F A M ∂gaussianUnitaryEnsemble n := by
  have h := IsGaussian.integral_smul_eq_integral_integral_fderiv_of_hasTemperateGrowth
    (𝕜 := ℂ) (integral_id_gaussianUnitaryEnsemble (n := n))
    ((Matrix.traceLinearMap n ℝ ℂ).comp (LinearMap.mulRight ℝ M)).toContinuousLinearMap hF
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulRight_apply, Matrix.traceLinearMap_apply] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun A ↦ ?_)
  simp only [(hFc A).fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars']
  exact integral_trace_mul_smul_gaussianUnitaryEnsemble M (fderiv ℂ F A : Matrix n n ℂ →ₗ[ℂ] G)

/-- **Integration by parts for the entries of the GUE**: `𝔼 [A i j • F A] = 𝔼 [∂F / ∂A j i]`
for a complex differentiable `F` of temperate growth. Guionnet, (2.6). -/
theorem integral_apply_smul_gaussianUnitaryEnsemble {F : Matrix n n ℂ → G}
    (hF : F.HasTemperateGrowth) (hFc : Differentiable ℂ F) (i j : n) :
    ∫ A, A i j • F A ∂gaussianUnitaryEnsemble n =
      ∫ A, fderiv ℂ F A (Matrix.single j i 1) ∂gaussianUnitaryEnsemble n := by
  rw [← integral_trace_mul_smul_eq_integral_fderiv_gaussianUnitaryEnsemble _ hF hFc]
  simp [Matrix.trace_mul_single]

end Stein

/-! ### The Schwinger–Dyson equations -/

section SchwingerDyson

open scoped Matrix.Norms.L2Operator

omit [LinearOrder n] in
theorem hasTemperateGrowth_matrix_pow [DecidableEq n] (k : ℕ) :
    (fun A : Matrix n n ℂ ↦ A ^ k).HasTemperateGrowth :=
  Function.HasTemperateGrowth.id'.pow k

omit [LinearOrder n] in
theorem hasTemperateGrowth_trace_pow [DecidableEq n] (k : ℕ) :
    (fun A : Matrix n n ℂ ↦ (A ^ k).trace).HasTemperateGrowth :=
  (Matrix.traceLinearMap n ℝ ℂ).toContinuousLinearMap.hasTemperateGrowth.comp
    (hasTemperateGrowth_matrix_pow k)

omit [LinearOrder n] in
/-- The pairing `(A, X) ↦ tr (A X)` as a continuous bilinear map. -/
private noncomputable def tracePairing [DecidableEq n] :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.compL ℝ (Matrix n n ℂ) (Matrix n n ℂ) ℂ
    (Matrix.traceLinearMap n ℝ ℂ).toContinuousLinearMap).comp
    (ContinuousLinearMap.mul ℝ (Matrix n n ℂ))

omit [LinearOrder n] in
private theorem tracePairing_apply [DecidableEq n] (A X : Matrix n n ℂ) :
    tracePairing A X = (A * X).trace := rfl

omit [LinearOrder n] in
private theorem fderiv_smul_pow [DecidableEq n] {Φ : Matrix n n ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (k : ℕ) (A B : Matrix n n ℂ) :
    fderiv ℝ (fun A : Matrix n n ℂ ↦ Φ A • A ^ k) A B =
      Φ A • ∑ i ∈ range k, A ^ (k.pred - i) * B * A ^ i + fderiv ℂ Φ A B • A ^ k := by
  have h1 : HasFDerivAt (fun A : Matrix n n ℂ ↦ Φ A • A ^ k) _ A :=
    (((hΦ A).restrictScalars ℝ).hasFDerivAt).smul (hasFDerivAt_pow' (𝕜 := ℝ) k (x := A))
  rw [h1.fderiv, (hΦ A).fderiv_restrictScalars ℝ]
  simp [mul_assoc]

private theorem integral_trace_mul_fderiv_smul_pow {Φ : Matrix n n ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (k : ℕ) (A : Matrix n n ℂ) :
    ∫ B, (B * fderiv ℝ (fun A : Matrix n n ℂ ↦ Φ A • A ^ k) A B).trace
        ∂gaussianUnitaryEnsemble n =
      ∑ l ∈ range k, (A ^ l).trace * (A ^ (k - 1 - l)).trace * Φ A + fderiv ℂ Φ A (A ^ k) := by
  have hpt : ∀ B : Matrix n n ℂ,
      (B * fderiv ℝ (fun A : Matrix n n ℂ ↦ Φ A • A ^ k) A B).trace =
      ∑ i ∈ range k, Φ A * (B * (A ^ (k.pred - i) * B * A ^ i)).trace +
        (B * A ^ k).trace • (fderiv ℂ Φ A : Matrix n n ℂ →ₗ[ℂ] ℂ) B := fun B ↦ by
    rw [fderiv_smul_pow hΦ]
    exact trace_mul_smul_sum_add B (Φ A) (fderiv ℂ Φ A B) k
      (fun i ↦ A ^ (k.pred - i) * B * A ^ i) (A ^ k)
  simp_rw [hpt, ← mul_assoc]
  rw [integral_add (integrable_finsetSum _ fun i _ ↦
      (integrable_trace_mul_mul_mul_gaussianUnitaryEnsemble _ _).const_mul _)
    (integrable_trace_mul_smul_gaussianUnitaryEnsemble _ _),
    integral_finsetSum _ fun i _ ↦
      (integrable_trace_mul_mul_mul_gaussianUnitaryEnsemble _ _).const_mul _,
    integral_trace_mul_smul_gaussianUnitaryEnsemble]
  simp_rw [integral_const_mul, integral_trace_mul_mul_mul_gaussianUnitaryEnsemble]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Nat.pred_eq_sub_one]
  ring

/-- **The Schwinger–Dyson equation of the GUE with a multiplier.** -/
theorem integral_trace_pow_succ_mul_gaussianUnitaryEnsemble (k : ℕ) {Φ : Matrix n n ℂ → ℂ}
    (hΦ : Φ.HasTemperateGrowth) (hΦc : Differentiable ℂ Φ) :
    ∫ A, (A ^ (k + 1)).trace * Φ A ∂gaussianUnitaryEnsemble n =
      ∑ l ∈ range k, ∫ A, (A ^ l).trace * (A ^ (k - 1 - l)).trace * Φ A
          ∂gaussianUnitaryEnsemble n +
        ∫ A, fderiv ℂ Φ A (A ^ k) ∂gaussianUnitaryEnsemble n := by
  have hF : (fun A : Matrix n n ℂ ↦ Φ A • A ^ k).HasTemperateGrowth :=
    hΦ.smul (hasTemperateGrowth_matrix_pow k)
  have h := IsGaussian.integral_bilin_eq_integral_integral_fderiv_of_hasTemperateGrowth
    (integral_id_gaussianUnitaryEnsemble (n := n)) tracePairing hF
  simp only [tracePairing_apply] at h
  -- the left side
  have hL : ∀ A : Matrix n n ℂ, (A * Φ A • A ^ k).trace = (A ^ (k + 1)).trace * Φ A :=
    fun A ↦ by
      rw [Matrix.mul_smul, Matrix.trace_smul, ← pow_succ', smul_eq_mul, mul_comm]
  simp_rw [hL, integral_trace_mul_fderiv_smul_pow hΦc] at h
  rw [h]
  -- split the outer integral
  have hI1 : ∀ l ∈ range k, Integrable (fun A : Matrix n n ℂ ↦
      (A ^ l).trace * (A ^ (k - 1 - l)).trace * Φ A) (gaussianUnitaryEnsemble n) := fun l _ ↦
    IsGaussian.integrable_of_hasTemperateGrowth
      (((hasTemperateGrowth_trace_pow l).mul (hasTemperateGrowth_trace_pow _)).mul hΦ)
  have hI2 : Integrable (fun A : Matrix n n ℂ ↦ fderiv ℂ Φ A (A ^ k))
      (gaussianUnitaryEnsemble n) := by
    have h2 : (fun A : Matrix n n ℂ ↦ fderiv ℝ Φ A (A ^ k)).HasTemperateGrowth :=
      (ContinuousLinearMap.id ℝ (Matrix n n ℂ →L[ℝ] ℂ)).bilinear_hasTemperateGrowth hΦ.fderiv
        (hasTemperateGrowth_matrix_pow k)
    refine (IsGaussian.integrable_of_hasTemperateGrowth h2).congr (ae_of_all _ fun A ↦ ?_)
    simp [(hΦc A).fderiv_restrictScalars ℝ]
  rw [integral_add (integrable_finsetSum _ hI1) hI2, integral_finsetSum _ hI1]

omit [LinearOrder n] in
theorem differentiable_trace_pow [DecidableEq n] (m : ℕ) :
    Differentiable ℂ fun A : Matrix n n ℂ ↦ (A ^ m).trace :=
  (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap.differentiable.comp (differentiable_pow m)

omit [LinearOrder n] in
private theorem fderiv_trace_pow_apply_pow [DecidableEq n] (m k : ℕ) (A : Matrix n n ℂ) :
    fderiv ℂ (fun A : Matrix n n ℂ ↦ (A ^ m).trace) A (A ^ k) =
      m * (A ^ (k + m - 1)).trace := by
  have h : HasFDerivAt (fun A : Matrix n n ℂ ↦ (A ^ m).trace) _ A :=
    ((Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap.hasFDerivAt).comp A
      (hasFDerivAt_pow' (𝕜 := ℂ) m (x := A))
  rw [h.fderiv, ← sum_trace_pow_mul_pow_mul_pow]
  simp

variable {ι : Type*}

omit [LinearOrder n] in
theorem hasTemperateGrowth_prod_trace_pow [DecidableEq n] (s : Finset ι) (m : ι → ℕ) :
    (fun A : Matrix n n ℂ ↦ ∏ r ∈ s, (A ^ m r).trace).HasTemperateGrowth := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact Function.HasTemperateGrowth.const 1
  | insert a s ha ih =>
    simp_rw [prod_insert ha]
    exact (hasTemperateGrowth_trace_pow (m a)).mul ih

/-- **The Schwinger–Dyson equations of the GUE** for traces of powers. -/
theorem integral_trace_pow_succ_mul_prod_gaussianUnitaryEnsemble [DecidableEq ι] (k : ℕ)
    (s : Finset ι) (m : ι → ℕ) :
    ∫ A, (A ^ (k + 1)).trace * ∏ r ∈ s, (A ^ m r).trace ∂gaussianUnitaryEnsemble n =
      ∑ l ∈ range k, ∫ A, (A ^ l).trace * (A ^ (k - 1 - l)).trace * ∏ r ∈ s, (A ^ m r).trace
          ∂gaussianUnitaryEnsemble n +
        ∑ r ∈ s, (m r : ℂ) * ∫ A, (A ^ (k + m r - 1)).trace *
          ∏ r' ∈ s.erase r, (A ^ m r').trace ∂gaussianUnitaryEnsemble n := by
  have hΦc : Differentiable ℂ fun A : Matrix n n ℂ ↦ ∏ r ∈ s, (A ^ m r).trace :=
    fun A ↦ (HasFDerivAt.finsetProd (g := fun r (A : Matrix n n ℂ) ↦ (A ^ m r).trace)
      fun r _ ↦ (differentiable_trace_pow (m r) A).hasFDerivAt).differentiableAt
  rw [integral_trace_pow_succ_mul_gaussianUnitaryEnsemble k
    (hasTemperateGrowth_prod_trace_pow s m) hΦc]
  congr 1
  have hd : ∀ A : Matrix n n ℂ,
      fderiv ℂ (fun A : Matrix n n ℂ ↦ ∏ r ∈ s, (A ^ m r).trace) A (A ^ k) =
      ∑ r ∈ s, (m r : ℂ) * ((A ^ (k + m r - 1)).trace *
        ∏ r' ∈ s.erase r, (A ^ m r').trace) := fun A ↦ by
    have h : fderiv ℂ (fun A : Matrix n n ℂ ↦ ∏ r ∈ s, (A ^ m r).trace) A = _ :=
      fderiv_finsetProd (g := fun r (A : Matrix n n ℂ) ↦ (A ^ m r).trace) fun r _ ↦
        differentiable_trace_pow (m r) A
    rw [h]
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, fderiv_trace_pow_apply_pow]
    exact sum_congr rfl fun r _ ↦ by ring
  simp_rw [hd]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  · intro r _
    exact (IsGaussian.integrable_of_hasTemperateGrowth
      ((hasTemperateGrowth_trace_pow _).mul (hasTemperateGrowth_prod_trace_pow _ m))).const_mul _

/-! ### Known values -/

/-- For the GUE, `𝔼 [tr A] = 0`. -/
theorem integral_trace_gaussianUnitaryEnsemble :
    ∫ A, A.trace ∂gaussianUnitaryEnsemble n = 0 := by
  simpa using integral_trace_pow_succ_mul_prod_gaussianUnitaryEnsemble (n := n) 0
    (∅ : Finset ℕ) fun _ ↦ 0

/-- For the GUE of size `N`, `𝔼 [tr (A ^ 2)] = N ^ 2`. -/
theorem integral_trace_sq_gaussianUnitaryEnsemble :
    ∫ A, (A ^ 2).trace ∂gaussianUnitaryEnsemble n = (Fintype.card n : ℂ) ^ 2 := by
  have h := integral_trace_pow_succ_mul_prod_gaussianUnitaryEnsemble (n := n) 1
    (∅ : Finset ℕ) fun _ ↦ 0
  simp only [prod_empty, mul_one, range_one, sum_singleton, pow_zero, Matrix.trace_one,
    sum_empty, add_zero, Nat.sub_self, Nat.zero_sub] at h
  rw [show (2 : ℕ) = 1 + 1 from rfl, h]
  simp [pow_two]

/-- For the GUE of size `N`, `𝔼 [(tr A) ^ 2] = N`. -/
theorem integral_trace_mul_trace_gaussianUnitaryEnsemble :
    ∫ A, A.trace * A.trace ∂gaussianUnitaryEnsemble n = Fintype.card n := by
  have h := integral_trace_pow_succ_mul_prod_gaussianUnitaryEnsemble (n := n) 0
    ({0} : Finset ℕ) fun _ ↦ 1
  simpa using h

/-- For the GUE of size `N`, `𝔼 [tr (A ^ 4)] = 2 * N ^ 3 + N`. -/
theorem integral_trace_pow_four_gaussianUnitaryEnsemble :
    ∫ A, (A ^ 4).trace ∂gaussianUnitaryEnsemble n =
      2 * (Fintype.card n : ℂ) ^ 3 + Fintype.card n := by
  have h := integral_trace_pow_succ_mul_prod_gaussianUnitaryEnsemble (n := n) 3
    (∅ : Finset ℕ) fun _ ↦ 0
  have h2 := integral_trace_sq_gaussianUnitaryEnsemble (n := n)
  have h11 := integral_trace_mul_trace_gaussianUnitaryEnsemble (n := n)
  simp only [prod_empty, mul_one, sum_empty, add_zero, sum_range_succ, range_zero, zero_add,
    pow_zero, Matrix.trace_one, pow_one] at h
  rw [show (4 : ℕ) = 3 + 1 from rfl, h]
  norm_num
  rw [integral_const_mul, integral_mul_const, h2, h11]
  ring

end SchwingerDyson

end ProbabilityTheory
