/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.Analysis.RCLike.ToComplex
public import Dyson.Ensemble.Wigner.ToComplex
public import Dyson.Probability.BoundedDifferences
public import Dyson.Probability.SpectralStatistics
public import Dyson.Ensemble.IndependentEntries
public import Dyson.LinearAlgebra.Matrix.SampleCovariance
public import Dyson.Probability.QuadraticForm
public import Dyson.LinearAlgebra.Matrix.SpectralMeasure
public import Dyson.Probability.Distributions.MarchenkoPastur
public import Dyson.Probability.RandomMeasure
public import Mathlib.Analysis.PSeries

/-!
# The Marchenko–Pastur law

Let `X N` be a random matrix with `p N` rows and `N` columns of independent centred entries of
variance `1`, whose fourth moments are bounded uniformly in `N`, and suppose `p N / N → y > 0`.
Then the spectral measures of the sample covariance matrices `N⁻¹ X N (X N)ᴴ`,
`Matrix.sampleCovariance`, converge weakly to the Marchenko–Pastur distribution with ratio `y`.
This file proves the theorem, for real or complex entries.

Centred entries of variance `1` are not enough for an array whose laws depend on `N`: the header
of `Dyson/Probability/Distributions/MarchenkoPastur.lean` has an example, with entries `±N`,
where the limit is `dirac 0`. This file assumes a uniform bound on the fourth moments.
Bai–Silverstein, Theorem 3.10, assumes their condition (3.2.1) of Lindeberg type, which is
weaker. It is also weaker than the uniform integrability of the squares of the entries: for
entries equal to `±N ^ (1/4)` with probability `1 / (2 √N)` each and to `0` otherwise, the
squares are not uniformly integrable, since `𝔼 [x² ; x² > K] = 1` once `√N > K`, while the sum in
(3.2.1) vanishes as soon as `N ^ (1/4) < η √N`, and the theorem of the book applies.

The matrix is `N⁻¹ X Xᴴ` with `N` the number of columns, not centred by the sample mean, as in
Bai–Silverstein (3.0.1), and its spectral measure is normalized by the number `p` of rows.

## Main results

* `ProbabilityTheory.tendstoWeaklyAE_realSpectralMeasure_marchenkoPastur`: the Marchenko–Pastur
  law, almost surely.
* `ProbabilityTheory.tendsto_integral_integral_realSpectralMeasure_marchenkoPastur`: the
  Marchenko–Pastur law in expectation, for a sequence of laws.
* `ProbabilityTheory.tendsto_integral_integral_realSpectralMeasure_realGinibreEnsemble`,
  `ProbabilityTheory.tendsto_integral_integral_realSpectralMeasure_complexGinibreEnsemble`: the
  law for real and complex Wishart matrices.
* `tendsto_integral_norm_resolventTransform_realSpectralMeasure_sub_marchenkoPastur` (in the
  namespace `ProbabilityTheory`): the Stieltjes transform of the spectral measure converges in
  mean, at each point of the upper half plane.
* `ProbabilityTheory.integral_norm_resolventTransform_sub_marchenkoPastur_le`: the bound at a
  fixed size, `𝔼 |s (z) - s_MP (z)| ≤ |z| / η ^ 2 * (√(4 M / (N η ^ 2)) + 2 / (N η))`.
* `ProbabilityTheory.integral_norm_resolventTransform_mul_conjTranspose_sub_integral_pow_four_le`:
  concentration of the Stieltjes transform of a sample covariance matrix with independent
  entries, with no moment assumption.

## The proof

Write `S = N⁻¹ X Xᴴ`, `G` for its resolvent at `z = E + i η`, `s = p⁻¹ tr G`, and `y_N = p / N`.
The proof follows the one of Wigner's semicircle law in this library, with rows of `X` in the
place of rows and columns of the Wigner matrix.

1. **A formula for the diagonal of the resolvent**
   (`Matrix.greenFunction_smul_mul_conjTranspose_apply_self`):
   `G i i = -1 / (z (1 + u i))` with `u i = N⁻¹ x R xᴴ`, where `x` is the row `i` of `X` and `R`
   is the resolvent of `N⁻¹ Yᴴ Y`, `Y` being `X` without that row.
2. **The equation with its error** (`Matrix.trace_greenFunction_smul_mul_conjTranspose_sq_add`):
   `y_N z s ^ 2 + (z + y_N - 1) s + 1 = -z p⁻¹ ∑ i, G i i (u i - N⁻¹ tr R)`, an identity for
   each matrix, where `R` is now the resolvent of `N⁻¹ Xᴴ X`. It uses that the resolvents of
   `Xᴴ X` and `X Xᴴ` have the same trace up to `(N - p) / z`
   (`Matrix.trace_greenFunction_smul_conjTranspose_mul_self`).
3. **Stability** (`norm_sub_resolventTransform_marchenkoPastur_le`): a number `s` with
   `im (z s + 1) ≥ 0` is within `|y z s ^ 2 + (z + y - 1) s + 1| / η` of the Stieltjes transform
   of the Marchenko–Pastur distribution `m`: the polynomial factors as
   `(s - m) (y (z s + 1) + y (z m + 1) + z - y - 1)` and the second factor has imaginary part at
   least `η`.
4. **The deterministic estimate** (`norm_resolventTransform_sub_marchenkoPastur_le_sum`), from 1
   to 3 and the bound `|tr R i - tr R| ≤ 2 / η` (`Matrix.norm_trace_rowResolvent_sub_le`).
5. **The row estimate** (`integral_norm_sq_rowForm_sub_le`):
   `𝔼 |u i - N⁻¹ tr R i| ^ 2 ≤ 4 M / (N η ^ 2)`, by the variance of a quadratic form in
   independent variables with bounded fourth moments. A row is independent of the other rows
   (`indepFun_row_submatrix_of_iIndepFun`), so the estimate is applied for fixed other rows and
   integrated.
6. **Convergence in mean**
   (`tendsto_integral_norm_resolventTransform_realSpectralMeasure_sub_marchenkoPastur`), from 4
   and 5, and the continuity of the limit in the ratio
   (`norm_resolventTransform_marchenkoPastur_sub_le`) to pass from `y_N` to `y`. The law in
   expectation follows by a general criterion
   (`tendsto_integral_integral_of_tendsto_integral_norm_resolventTransform_sub`).
7. **Concentration**
   (`integral_norm_resolventTransform_mul_conjTranspose_sub_integral_pow_four_le`):
   `𝔼 |s - 𝔼 s| ^ 4 ≤ 256 / (p ^ 2 η ^ 4)`, by bounded differences over the rows of `X`. With 6
   and the Borel–Cantelli lemma (`ae_tendsto_of_integral_norm_sub_integral_pow_four_le`) it gives
   the convergence of `s` almost surely, and the law almost surely by the criterion
   `tendstoWeaklyAE_of_forall_ae_tendsto_resolventTransform`.

Matrices over `ℝ` are treated through their image over `ℂ`
(`HasIndependentStandardizedEntries.map_toComplex`,
`Matrix.realSpectralMeasure_smul_mul_conjTranspose_map_toComplex`).

No hypothesis asks that `p N ≤ N`: for `y > 1` the limit has an atom at `0`, and the proof does
not distinguish the cases.

## Conventions

The sample covariance matrix is `N⁻¹ X Xᴴ`, of size `p`, the number of rows. The ratio is
`y = lim p / N`, as in Bai–Silverstein.

The hypothesis on the entries is a uniform bound on fourth moments. It is stronger than the
Lindeberg condition under which Bai and Silverstein prove the theorem, and simpler to state.

## References

* Bai, Silverstein, *Spectral analysis of large dimensional random matrices*, Theorems 3.6 and
  3.10.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate

/-! ### Sample covariance matrices over `ℝ` or `ℂ` -/

namespace Matrix

variable {m n : Type*} {𝕜 : Type*} [RCLike 𝕜]

/-- Mapping to the complex numbers commutes with `A ↦ A * Aᴴ`. -/
theorem map_toComplex_mul_conjTranspose [Fintype n] (A : Matrix m n 𝕜) :
    (A * Aᴴ).map RCLike.toComplex = A.map RCLike.toComplex * (A.map RCLike.toComplex)ᴴ := by
  ext i j
  simp [Matrix.mul_apply, RCLike.toComplex_conj]

variable [Fintype m] [Fintype n] [DecidableEq m]

/-- A sample covariance matrix over `ℝ` or `ℂ` and its image over the complex numbers have the
same spectral measure. -/
theorem realSpectralMeasure_smul_mul_conjTranspose_map_toComplex (A : Matrix m n 𝕜) (c : ℝ) :
    ((c : ℂ) • (A.map RCLike.toComplex * (A.map RCLike.toComplex)ᴴ)).realSpectralMeasure =
      ((c : 𝕜) • (A * Aᴴ)).realSpectralMeasure := by
  rw [← map_toComplex_mul_conjTranspose, ← map_toComplex_smul_ofReal]
  exact ((isHermitian_mul_conjTranspose_self A).smul_ofReal c).realSpectralMeasure_map_toComplex

/-- The Stieltjes transform of the spectral measure of a sample covariance matrix is the
normalized trace of the resolvent of its image over the complex numbers. -/
theorem resolventTransform_realSpectralMeasure_smul_mul_conjTranspose (A : Matrix m n 𝕜) (c : ℝ)
    {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform ((c : 𝕜) • (A * Aᴴ)).realSpectralMeasure z = (Fintype.card m : ℂ)⁻¹ *
      (((c : ℂ) • (A.map RCLike.toComplex * (A.map RCLike.toComplex)ᴴ)).greenFunction z).trace := by
  rw [← realSpectralMeasure_smul_mul_conjTranspose_map_toComplex,
    (isHermitian_smul_mul_conjTranspose _
      c).resolventTransform_realSpectralMeasure_eq_trace_greenFunction hz]

/-- The Stieltjes transform of the spectral measure of `c • (A * Aᴴ)` is a measurable function
of `A`. -/
theorem measurable_resolventTransform_realSpectralMeasure_smul_mul_conjTranspose (c : ℝ) {z : ℂ}
    (hz : z.im ≠ 0) :
    Measurable fun A : Matrix m n 𝕜 ↦
      resolventTransform ((c : 𝕜) • (A * Aᴴ)).realSpectralMeasure z := by
  simp_rw [resolventTransform_realSpectralMeasure_smul_mul_conjTranspose _ c hz]
  have h1 : Measurable fun A : Matrix m n 𝕜 ↦
      (c : ℂ) • (A.map RCLike.toComplex * (A.map RCLike.toComplex)ᴴ) :=
    Measurable.of_eval_matrix _ fun i j ↦ by
      have hc : Continuous fun A : Matrix m n 𝕜 ↦
          ((c : ℂ) • (A.map RCLike.toComplex * (A.map RCLike.toComplex)ᴴ)) i j := by
        have h2 : Continuous fun A : Matrix m n 𝕜 ↦ A.map RCLike.toComplex :=
          continuous_id.matrix_map RCLike.continuous_toComplex
        exact ((h2.matrix_mul h2.matrix_conjTranspose).const_smul (c : ℂ)).matrix_elem i j
      exact hc.measurable
  have h3 : Measurable fun B : Matrix m m ℂ ↦ B.trace := by
    unfold Matrix.trace
    exact Finset.measurable_fun_sum _ fun i _ ↦ Matrix.measurable_apply
  exact (h3.comp ((Matrix.measurable_greenFunction z).comp h1)).const_mul _

end Matrix
namespace ProbabilityTheory

/-- On a probability space the mean of a function is at most the square root of the mean of its
square. -/
theorem integral_le_sqrt_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) : ∫ ω, f ω ∂P ≤ √(∫ ω, f ω ^ 2 ∂P) := by
  have hL2 : MemLp f 2 P := (memLp_two_iff_integrable_sq hf).2 hf2
  have h := variance_nonneg f P
  rw [variance_eq_sub hL2] at h
  have h' : (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
    simpa using h
  exact (le_abs_self _).trans (Real.abs_le_sqrt h')

/-! ### The steps of the proof -/

section Steps

open scoped Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- A matrix with independent standardized entries over `ℝ` or `ℂ`, seen over `ℂ`, has
independent standardized entries. -/
theorem HasIndependentStandardizedEntries.map_toComplex {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure (Matrix m n 𝕜)} (hμ : HasIndependentStandardizedEntries μ) :
    HasIndependentStandardizedEntries (μ.map fun A : Matrix m n 𝕜 ↦ A.map RCLike.toComplex) := by
  have hΦ : Measurable fun A : Matrix m n 𝕜 ↦ A.map RCLike.toComplex :=
    Matrix.measurable_map_toComplex
  have hentry : ∀ i j, Measurable fun B : Matrix m n ℂ ↦ B i j := fun i j ↦
    Matrix.measurable_apply
  have hP := hμ.isProbabilityMeasure
  refine ⟨?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · exact iIndepFun.map (g := fun A : Matrix m n 𝕜 ↦ A.map RCLike.toComplex)
      (hμ.iIndepFun.comp (fun _ ↦ RCLike.toComplex)
        fun _ ↦ RCLike.continuous_toComplex.measurable) hΦ.aemeasurable fun p ↦ hentry _ _
  · rw [memLp_map_measure_iff (hentry i j).aestronglyMeasurable hΦ.aemeasurable]
    exact (hμ.memLp i j).congr_norm
      (RCLike.continuous_toComplex.measurable.comp Matrix.measurable_apply).aestronglyMeasurable
      (ae_of_all _ fun A ↦ (RCLike.norm_toComplex _).symm)
  · rw [integral_map hΦ.aemeasurable (hentry i j).aestronglyMeasurable]
    have hI : Integrable (fun A : Matrix m n 𝕜 ↦ A i j) μ := (hμ.memLp i j).integrable one_le_two
    have hmeas : AEStronglyMeasurable (fun A : Matrix m n 𝕜 ↦ RCLike.toComplex (A i j)) μ :=
      (RCLike.continuous_toComplex.measurable.comp Matrix.measurable_apply).aestronglyMeasurable
    have hg : Integrable (fun A : Matrix m n 𝕜 ↦ RCLike.toComplex (A i j)) μ :=
      (integrable_norm_iff hmeas).1 (by simpa only [RCLike.norm_toComplex] using hI.norm)
    simp only [Matrix.map_apply]
    apply Complex.ext
    · rw [← RCLike.re_to_complex, ← integral_re hg]
      simp only [RCLike.re_to_complex, RCLike.toComplex_re]
      rw [integral_re hI, hμ.integral_eq_zero]
      simp
    · rw [← RCLike.im_to_complex, ← integral_im hg]
      simp only [RCLike.im_to_complex, RCLike.toComplex_im]
      rw [integral_im hI, hμ.integral_eq_zero]
      simp
  · rw [integral_map hΦ.aemeasurable ((hentry i j).norm.pow_const 2).aestronglyMeasurable]
    simp only [Matrix.map_apply, RCLike.norm_toComplex]
    exact hμ.integral_norm_sq i j

/-- **The deterministic estimate.** For a matrix `X` with `p` rows and `N` columns, the Stieltjes
transform `s` of the spectral measure of `N⁻¹ X Xᴴ` is close to that of the Marchenko–Pastur
distribution with ratio `p / N` when the quadratic forms `X.rowForm N⁻¹ z i` are close to the
normalized traces of their matrices:

`|s (z) - s_MP (z)| ≤ |z| / (im z) ^ 2 * p⁻¹ ∑ i, (|u i - N⁻¹ tr R i| + 2 / (N im z))`.

It combines the identity `Matrix.trace_greenFunction_smul_mul_conjTranspose_sq_add`, the bound
`Matrix.norm_trace_rowResolvent_sub_le` and the stability of the equation. -/
theorem norm_resolventTransform_sub_marchenkoPastur_le_sum [Nonempty m] [Nonempty n]
    (X : Matrix m n ℂ) {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform ((((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) • (X * Xᴴ)).realSpectralMeasure z -
        resolventTransform (marchenkoPastur ((Fintype.card m : ℝ) / Fintype.card n)) z‖ ≤
      ‖z‖ / z.im ^ 2 * ((Fintype.card m : ℝ)⁻¹ * ∑ i,
        (‖X.rowForm (Fintype.card n : ℝ)⁻¹ z i - (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) *
          (X.rowResolvent (Fintype.card n : ℝ)⁻¹ z i).trace‖ +
          2 * (Fintype.card n : ℝ)⁻¹ / z.im)) := by
  have hp : (0 : ℝ) < Fintype.card m := Nat.cast_pos.2 Fintype.card_pos
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  set c : ℝ := (Fintype.card n : ℝ)⁻¹ with hc
  have hc0 : 0 ≤ c := inv_nonneg.2 hN.le
  have hy : 0 < (Fintype.card m : ℝ) / Fintype.card n := div_pos hp hN
  have hA := Matrix.isHermitian_smul_mul_conjTranspose X c
  have hprob := hA.isProbabilityMeasure_realSpectralMeasure
  set G : Matrix m m ℂ := ((c : ℂ) • (X * Xᴴ)).greenFunction z with hG
  set s : ℂ := resolventTransform ((c : ℂ) • (X * Xᴴ)).realSpectralMeasure z with hs
  have hsG : s = (Fintype.card m : ℂ)⁻¹ * G.trace :=
    hA.resolventTransform_realSpectralMeasure_eq_trace_greenFunction hz.ne'
  have hsim : 0 ≤ (z * s + 1).im :=
    im_mul_resolventTransform_add_one_nonneg
      (Matrix.realSpectralMeasure_smul_mul_conjTranspose_Iio X hc0) hz
  have hstab := norm_sub_resolventTransform_marchenkoPastur_le hy hz hsim
  have hid := Matrix.trace_greenFunction_smul_mul_conjTranspose_sq_add X hz.ne'
  simp only at hid
  rw [← hc, ← hG, ← hsG] at hid
  have hcast : (((Fintype.card m : ℝ) / Fintype.card n : ℝ) : ℂ) =
      (Fintype.card m : ℂ) / Fintype.card n := by push_cast; rfl
  rw [hcast, hid] at hstab
  refine hstab.trans ?_
  set R : Matrix n n ℂ := ((c : ℂ) • (Xᴴ * X)).greenFunction z with hR
  have hterm : ∀ i, ‖G i i * (X.rowForm c z i - (c : ℂ) * R.trace)‖ ≤
      z.im⁻¹ * (‖X.rowForm c z i - (c : ℂ) * (X.rowResolvent c z i).trace‖ +
        2 * c / z.im) := fun i ↦ by
    have h1 : ‖G i i‖ ≤ z.im⁻¹ := by
      have := hA.norm_greenFunction_apply_le hz.ne' i i
      rwa [abs_of_pos hz] at this
    have h2 := Matrix.norm_trace_rowResolvent_sub_le X c hz.ne' i
    rw [abs_of_pos hz, ← hR] at h2
    have h3 : X.rowForm c z i - (c : ℂ) * R.trace =
        (X.rowForm c z i - (c : ℂ) * (X.rowResolvent c z i).trace) +
          (c : ℂ) * ((X.rowResolvent c z i).trace - R.trace) := by ring
    have h4 : ‖(c : ℂ) * ((X.rowResolvent c z i).trace - R.trace)‖ ≤ 2 * c / z.im := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
      calc c * ‖(X.rowResolvent c z i).trace - R.trace‖ ≤ c * (2 * z.im⁻¹) :=
            mul_le_mul_of_nonneg_left h2 hc0
        _ = 2 * c / z.im := by ring
    rw [norm_mul, h3]
    exact mul_le_mul h1 ((norm_add_le _ _).trans (add_le_add le_rfl h4)) (norm_nonneg _)
      (inv_nonneg.2 hz.le)
  have hsum : ‖∑ i, G i i * (X.rowForm c z i - (c : ℂ) * R.trace)‖ ≤
      z.im⁻¹ * ∑ i, (‖X.rowForm c z i - (c : ℂ) * (X.rowResolvent c z i).trace‖ +
        2 * c / z.im) := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)
  rw [norm_mul, norm_neg, norm_mul, norm_inv, Complex.norm_natCast, div_le_iff₀ hz]
  calc ‖z‖ * ((Fintype.card m : ℝ)⁻¹ * ‖∑ i, G i i * (X.rowForm c z i - (c : ℂ) * R.trace)‖)
      ≤ ‖z‖ * ((Fintype.card m : ℝ)⁻¹ * (z.im⁻¹ * ∑ i,
          (‖X.rowForm c z i - (c : ℂ) * (X.rowResolvent c z i).trace‖ + 2 * c / z.im))) := by
        gcongr
    _ = _ := by
        field_simp

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- For a matrix with independent entries, a row is independent of the other rows. -/
theorem indepFun_row_submatrix_of_iIndepFun [Finite m] [Finite n] {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure (Matrix m n 𝕜)}
    (hind : iIndepFun (fun (p : m × n) (A : Matrix m n 𝕜) ↦ A p.1 p.2) μ) (i : m) :
    IndepFun (fun (A : Matrix m n 𝕜) (k : n) ↦ A i k)
      (fun A : Matrix m n 𝕜 ↦ A.submatrix (Subtype.val : {k // k ≠ i} → m) id) μ := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  let T₁ : Finset (m × n) := Finset.univ.filter fun p ↦ p.1 = i
  let T₂ : Finset (m × n) := Finset.univ.filter fun p ↦ ¬p.1 = i
  have hdisj : Disjoint T₁ T₂ := Finset.disjoint_filter.2 fun p _ h1 h2 ↦ h2 h1
  have h := hind.indepFun_finset T₁ T₂ hdisj fun p ↦ Matrix.measurable_apply
  let F₁ : (T₁ → 𝕜) → (n → 𝕜) := fun x k ↦
    x ⟨(i, k), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  let F₂ : (T₂ → 𝕜) → Matrix {k // k ≠ i} n 𝕜 := fun y ↦ Matrix.of fun a b ↦
    y ⟨(a.1, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, a.2⟩⟩
  have hF₁ : Measurable F₁ := measurable_pi_iff.2 fun k ↦ measurable_pi_apply _
  have hF₂ : Measurable F₂ := Measurable.of_eval_matrix _ fun a b ↦ measurable_pi_apply _
  exact h.comp hF₁ hF₂

/-- The quadratic form of a row in the resolvent built from the other rows: square integrability
and the bound on the second moment, together. -/
private theorem integral_norm_sq_rowForm_sub_le_aux {μ : Measure (Matrix m n ℂ)}
    (hμ : HasIndependentStandardizedEntries μ) (i : m)
    (hL4 : ∀ k, MemLp (fun A : Matrix m n ℂ ↦ A i k) 4 μ) {M : ℝ}
    (hM : ∀ k, ∫ A, ‖A i k‖ ^ 4 ∂μ ≤ M) (c : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun A : Matrix m n ℂ ↦
      ‖A.rowForm c z i - (c : ℂ) * (A.rowResolvent c z i).trace‖ ^ 2) μ ∧
    ∫ A, ‖A.rowForm c z i - (c : ℂ) * (A.rowResolvent c z i).trace‖ ^ 2 ∂μ ≤
      4 * (c ^ 2 * M) * Fintype.card n / z.im ^ 2 := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨k₀⟩⟩
  · have h0 : ∀ A : Matrix m n ℂ,
        ‖A.rowForm c z i - (c : ℂ) * (A.rowResolvent c z i).trace‖ ^ 2 = 0 := fun A ↦ by
      simp [Matrix.rowForm, Matrix.trace]
    simp only [h0]
    exact ⟨integrable_zero _ _ _, by simp⟩
  have hP := hμ.isProbabilityMeasure
  -- the row, the other rows, and the quantity as a function of both
  let R : Matrix m n ℂ → (n → ℂ) := fun A k ↦ A i k
  let Mn : Matrix m n ℂ → Matrix {k // k ≠ i} n ℂ := fun A ↦ A.submatrix Subtype.val id
  have hR : Measurable R := measurable_pi_iff.2 fun k ↦ Matrix.measurable_apply
  have hMn : Measurable Mn := Measurable.of_eval_matrix _ fun a b ↦ Matrix.measurable_apply
  let G : Matrix {k // k ≠ i} n ℂ → Matrix n n ℂ := fun Y ↦
    ((c : ℂ) • (Yᴴ * Y)).greenFunction z
  have hG : Measurable G := (Matrix.measurable_greenFunction z).comp
    (Measurable.of_eval_matrix _ fun a b ↦
      (((continuous_id.matrix_conjTranspose.matrix_mul continuous_id).const_smul
        (c : ℂ)).matrix_elem a b).measurable)
  let Φ : (n → ℂ) × Matrix {k // k ≠ i} n ℂ → ℝ := fun x ↦
    c ^ 2 * ‖∑ k, ∑ l, x.1 k * G x.2 k l * conj (x.1 l) - ∑ k, G x.2 k k‖ ^ 2
  have hΦ0 : ∀ x, 0 ≤ Φ x := fun x ↦ by positivity
  have hΦ : Measurable Φ := by
    have hG' : ∀ k l, Measurable fun x : (n → ℂ) × Matrix {k // k ≠ i} n ℂ ↦ G x.2 k l :=
      fun k l ↦ (hG.comp measurable_snd).eval_matrix
    have hx : ∀ k, Measurable fun x : (n → ℂ) × Matrix {k // k ≠ i} n ℂ ↦ x.1 k := fun k ↦
      (measurable_pi_apply k).comp measurable_fst
    refine (((Measurable.sub ?_ ?_).norm).pow_const 2).const_mul _
    · exact Finset.measurable_fun_sum _ fun k _ ↦ Finset.measurable_fun_sum _ fun l _ ↦
        ((hx k).mul (hG' k l)).mul (Complex.continuous_conj.measurable.comp (hx l))
    · exact Finset.measurable_fun_sum _ fun k _ ↦ hG' k k
  have hpt : ∀ A : Matrix m n ℂ,
      ‖A.rowForm c z i - (c : ℂ) * (A.rowResolvent c z i).trace‖ ^ 2 = Φ (R A, Mn A) := by
    intro A
    simp only [Φ, R, Mn, G, Matrix.rowForm, Matrix.rowResolvent, Matrix.trace, Matrix.diag_apply]
    rw [← mul_sub, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hM0 : 0 ≤ M := (integral_nonneg fun A ↦ by positivity).trans (hM k₀)
  have hb0 : 0 ≤ 4 * (c ^ 2 * M) * Fintype.card n / z.im ^ 2 := by positivity
  have hmeasΦ : Measurable fun A ↦ Φ (R A, Mn A) := hΦ.comp (hR.prodMk hMn)
  simp only [hpt]
  suffices hlin : ∫⁻ A, ENNReal.ofReal (Φ (R A, Mn A)) ∂μ ≤
      ENNReal.ofReal (4 * (c ^ 2 * M) * Fintype.card n / z.im ^ 2) by
    have hΦint : Integrable (fun A ↦ Φ (R A, Mn A)) μ :=
      ⟨hmeasΦ.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun A ↦ hΦ0 _)).2
          (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
    refine ⟨hΦint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun A ↦ hΦ0 _) hmeasΦ.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hb0 hlin
  -- the row and the other rows are independent: Tonelli
  have hprod : μ.map (fun A ↦ (R A, Mn A)) = (μ.map R).prod (μ.map Mn) :=
    (indepFun_iff_map_prod_eq_prod_map_map hR.aemeasurable hMn.aemeasurable).1
      (indepFun_row_submatrix_of_iIndepFun hμ.iIndepFun i)
  have hΦE : Measurable fun x ↦ ENNReal.ofReal (Φ x) := hΦ.ennreal_ofReal
  have h1 : ∫⁻ A, ENNReal.ofReal (Φ (R A, Mn A)) ∂μ =
      ∫⁻ Y, ∫⁻ r, ENNReal.ofReal (Φ (r, Y)) ∂μ.map R ∂μ.map Mn := by
    rw [← lintegral_map hΦE (hR.prodMk hMn), hprod, lintegral_prod_symm _ hΦE.aemeasurable]
  rw [h1]
  -- the entries of the row, under the law of the row
  have hcoord : ∀ k : n, Measurable fun r : n → ℂ ↦ r k := fun k ↦ measurable_pi_apply k
  have hind : iIndepFun (fun (k : n) (r : n → ℂ) ↦ r k) (μ.map R) :=
    iIndepFun.map (g := R) (f := fun (k : n) (r : n → ℂ) ↦ r k)
      (hμ.iIndepFun.precomp (g := fun k : n ↦ (i, k)) fun a b h ↦ (Prod.mk.inj h).2)
      hR.aemeasurable hcoord
  have hL4' : ∀ k : n, MemLp (fun r : n → ℂ ↦ r k) 4 (μ.map R) := fun k ↦
    (memLp_map_measure_iff (hcoord k).aestronglyMeasurable hR.aemeasurable).2 (hL4 k)
  have hmean : ∀ k : n, ∫ r, r k ∂μ.map R = 0 := fun k ↦ by
    rw [integral_map hR.aemeasurable (hcoord k).aestronglyMeasurable]
    exact hμ.integral_eq_zero i k
  have hK : ∀ k : n, ∫ r, ‖r k‖ ^ 4 ∂μ.map R ≤ M := fun k ↦ by
    rw [integral_map hR.aemeasurable ((hcoord k).norm.pow_const 4).aestronglyMeasurable]
    exact hM k
  have hv : ∀ k : n, ∫ r, ‖r k‖ ^ 2 ∂μ.map R = 1 := fun k ↦ by
    rw [integral_map hR.aemeasurable ((hcoord k).norm.pow_const 2).aestronglyMeasurable]
    exact hμ.integral_norm_sq i k
  -- the bound for fixed other rows
  have hinner : ∀ Y, ∫⁻ r, ENNReal.ofReal (Φ (r, Y)) ∂μ.map R ≤
      ENNReal.ofReal (4 * (c ^ 2 * M) * Fintype.card n / z.im ^ 2) := by
    intro Y
    have hcm : ((c : ℂ) • (Yᴴ * Y)).IsHermitian := Matrix.isHermitian_smul_conjTranspose_mul Y c
    have hP1 := integral_norm_sq_sum_mul_mul_conj_sub_le hind hL4' hmean hK (G Y)
    have hI1 := integrable_norm_sq_sum_mul_mul_conj_sub hind hL4' hmean (G Y)
    simp_rw [hv] at hP1 hI1
    simp only [Complex.ofReal_one, one_mul] at hP1 hI1
    change ∫⁻ r, ENNReal.ofReal (c ^ 2 *
      ‖∑ k, ∑ l, r k * G Y k l * conj (r l) - ∑ k, G Y k k‖ ^ 2) ∂μ.map R ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (hI1.const_mul _)
      (Eventually.of_forall fun r ↦ by positivity), integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have hHS : ∑ k, ∑ l, ‖G Y k l‖ ^ 2 ≤ Fintype.card n / z.im ^ 2 :=
      hcm.sum_sum_normSq_greenFunction_le hz
    calc c ^ 2 * ∫ r, ‖∑ k, ∑ l, r k * G Y k l * conj (r l) - ∑ k, G Y k k‖ ^ 2 ∂μ.map R
        ≤ c ^ 2 * (4 * M * ∑ k, ∑ l, ‖G Y k l‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hP1 (sq_nonneg _)
      _ ≤ c ^ 2 * (4 * M * (Fintype.card n / z.im ^ 2)) := by gcongr
      _ = 4 * (c ^ 2 * M) * Fintype.card n / z.im ^ 2 := by ring
  calc ∫⁻ Y, ∫⁻ r, ENNReal.ofReal (Φ (r, Y)) ∂μ.map R ∂μ.map Mn
      ≤ ∫⁻ _Y, ENNReal.ofReal (4 * (c ^ 2 * M) * Fintype.card n / z.im ^ 2) ∂μ.map Mn :=
        lintegral_mono hinner
    _ = ENNReal.ofReal (4 * (c ^ 2 * M) * Fintype.card n / z.im ^ 2) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- **The row estimate.** For a matrix with independent entries with bounded fourth moments, the
quadratic form of a row in the resolvent built from the other rows is close to the normalized
trace of that resolvent:

`𝔼 |c x R xᴴ - c tr R| ^ 2 ≤ 4 c ^ 2 M N / (im z) ^ 2`.

The row and the resolvent are independent; the estimate is the variance of a quadratic form,
`integral_norm_sq_sum_mul_mul_conj_sub_le`. -/
theorem integral_norm_sq_rowForm_sub_le {μ : Measure (Matrix m n ℂ)}
    (hμ : HasIndependentStandardizedEntries μ) (i : m)
    (hL4 : ∀ k, MemLp (fun A : Matrix m n ℂ ↦ A i k) 4 μ) {M : ℝ}
    (hM : ∀ k, ∫ A, ‖A i k‖ ^ 4 ∂μ ≤ M) (c : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ∫ A, ‖A.rowForm c z i - (c : ℂ) * (A.rowResolvent c z i).trace‖ ^ 2 ∂μ ≤
      4 * (c ^ 2 * M) * Fintype.card n / z.im ^ 2 :=
  (integral_norm_sq_rowForm_sub_le_aux hμ i hL4 hM c hz).2

/-- The quantity of `integral_norm_sq_rowForm_sub_le` is integrable. -/
theorem integrable_norm_sq_rowForm_sub {μ : Measure (Matrix m n ℂ)}
    (hμ : HasIndependentStandardizedEntries μ) (i : m)
    (hL4 : ∀ k, MemLp (fun A : Matrix m n ℂ ↦ A i k) 4 μ) {M : ℝ}
    (hM : ∀ k, ∫ A, ‖A i k‖ ^ 4 ∂μ ≤ M) (c : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun A : Matrix m n ℂ ↦
      ‖A.rowForm c z i - (c : ℂ) * (A.rowResolvent c z i).trace‖ ^ 2) μ :=
  (integral_norm_sq_rowForm_sub_le_aux hμ i hL4 hM c hz).1

omit [DecidableEq n] in
/-- **Concentration of the Stieltjes transform of a sample covariance matrix.** For a random
matrix `A` with `p` rows whose entries are independent, with no other assumption,

`𝔼 |s (z) - 𝔼 s (z)| ^ 4 ≤ 256 / (p ^ 2 * (im z) ^ 4)`,

where `s` is the Stieltjes transform of the spectral measure of `c • (A * Aᴴ)`. Changing one row
of `A` changes one row and one column of `A * Aᴴ`, so this is the argument of
`integral_norm_resolventTransform_sub_integral_pow_four_le` with rows as blocks. -/
theorem integral_norm_resolventTransform_mul_conjTranspose_sub_integral_pow_four_le
    {𝕜 : Type*} [RCLike 𝕜] {μ : Measure (Matrix m n 𝕜)}
    (hind : iIndepFun (fun (p : m × n) (A : Matrix m n 𝕜) ↦ A p.1 p.2) μ) (c : ℝ) {z : ℂ}
    (hz : z.im ≠ 0) :
    ∫ A, ‖resolventTransform ((c : 𝕜) • (A * Aᴴ)).realSpectralMeasure z -
        ∫ B, resolventTransform ((c : 𝕜) • (B * Bᴴ)).realSpectralMeasure z ∂μ‖ ^ 4 ∂μ ≤
      256 / ((Fintype.card m : ℝ) ^ 2 * z.im ^ 4) := by
  classical
  have hP := hind.isProbabilityMeasure
  -- the entries, and their joint law
  let ρ : Matrix m n 𝕜 → (m × n → 𝕜) := fun A p ↦ A p.1 p.2
  have hρ : Measurable ρ := measurable_pi_iff.2 fun p ↦ Matrix.measurable_apply
  let ν : m × n → Measure 𝕜 := fun p ↦ μ.map fun A : Matrix m n 𝕜 ↦ A p.1 p.2
  have hν : ∀ p, IsProbabilityMeasure (ν p) := fun p ↦ inferInstance
  have hlaw : μ.map ρ = Measure.pi ν :=
    hind.map_fun_eq_pi_map fun p ↦ Matrix.measurable_apply.aemeasurable
  -- the Stieltjes transform as a function of the entries
  let τ : Matrix m n 𝕜 → ℂ := fun A ↦
    resolventTransform ((c : 𝕜) • (A * Aᴴ)).realSpectralMeasure z
  have hτm : Measurable τ :=
    Matrix.measurable_resolventTransform_realSpectralMeasure_smul_mul_conjTranspose c hz
  let U : (m × n → 𝕜) → Matrix m n 𝕜 := fun g ↦ Matrix.of fun i j ↦ g (i, j)
  have hU : Measurable U := measurable_of_uncurry
  have hUρ : ∀ A, U (ρ A) = A := fun A ↦ rfl
  let Θ : (m × n → 𝕜) → ℂ := fun g ↦ τ (U g)
  have hΘm : Measurable Θ := hτm.comp hU
  have hHerm : ∀ A : Matrix m n 𝕜, ((c : 𝕜) • (A * Aᴴ)).IsHermitian := fun A ↦
    (Matrix.isHermitian_mul_conjTranspose_self A).smul_ofReal c
  have hΘB : ∀ g, ‖Θ g‖ ≤ |z.im|⁻¹ := fun g ↦
    (hHerm (U g)).norm_resolventTransform_realSpectralMeasure_le hz
  set c₀ : ℝ := (Fintype.card m : ℝ)⁻¹ * (2 * |z.im|⁻¹) with hc₀
  have hΘc : ∀ (k : m) (g g' : m × n → 𝕜),
      (∀ p : m × n, p.1 ≠ k → g p = g' p) → ‖Θ g - Θ g'‖ ≤ c₀ := by
    intro k g g' hgg
    have hH₁ := Matrix.isHermitian_smul_mul_conjTranspose ((U g).map RCLike.toComplex) c
    have hH₂ := Matrix.isHermitian_smul_mul_conjTranspose ((U g').map RCLike.toComplex) c
    have h := hH₁.norm_trace_greenFunction_sub_le_of_forall_apply_eq hH₂ hz k
      fun i j hi hj ↦ by
        simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply,
          Matrix.conjTranspose_apply, U, Matrix.of_apply]
        rw [Finset.sum_congr rfl fun l _ ↦ by rw [hgg (i, l) hi, hgg (j, l) hj]]
    change ‖τ (U g) - τ (U g')‖ ≤ c₀
    simp only [τ]
    rw [Matrix.resolventTransform_realSpectralMeasure_smul_mul_conjTranspose _ c hz,
      Matrix.resolventTransform_realSpectralMeasure_smul_mul_conjTranspose _ c hz,
      ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast, hc₀]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hbd := integral_norm_sub_integral_pow_four_le_of_forall_norm_sub_le (ν := ν)
    (Θ := Θ) (B := |z.im|⁻¹) (c := c₀) (Prod.fst : m × n → m) hΘm hΘB hΘc
  have hmean : ∫ B, τ B ∂μ = ∫ g, Θ g ∂Measure.pi ν := by
    rw [← hlaw, integral_map hρ.aemeasurable hΘm.aestronglyMeasurable]
    rfl
  set e : ℂ := ∫ g, Θ g ∂Measure.pi ν with he
  have hmeasn : AEStronglyMeasurable (fun g ↦ ‖Θ g - e‖ ^ 4) (Measure.pi ν) :=
    ((hΘm.sub measurable_const).norm.pow_const 4).aestronglyMeasurable
  calc ∫ A, ‖τ A - ∫ B, τ B ∂μ‖ ^ 4 ∂μ
      = ∫ A, ‖Θ (ρ A) - e‖ ^ 4 ∂μ := by
        rw [hmean]
        rfl
    _ = ∫ g, ‖Θ g - e‖ ^ 4 ∂Measure.pi ν := by
        rw [← hlaw, integral_map hρ.aemeasurable (by rw [hlaw]; exact hmeasn)]
    _ ≤ 16 * (Fintype.card m : ℝ) ^ 2 * c₀ ^ 4 := hbd
    _ = 256 / ((Fintype.card m : ℝ) ^ 2 * z.im ^ 4) := by
        rw [hc₀, mul_pow, mul_pow, inv_pow, inv_pow, Even.pow_abs (by decide)]
        rcases eq_or_ne (Fintype.card m : ℝ) 0 with h0 | h0
        · rw [h0]
          simp
        · have hz4 : z.im ^ 4 ≠ 0 := pow_ne_zero 4 hz
          field_simp
          ring

omit [DecidableEq n] in
/-- **The Stieltjes transform in mean, at a fixed size.** For a complex matrix with `p` rows and
`N` columns, with independent centred entries of variance `1` and fourth moments at most `M`,

`𝔼 |s (z) - s_MP (z)| ≤ |z| / (im z) ^ 2 * (√(4 M / (N (im z) ^ 2)) + 2 / (N im z))`,

where `s_MP` is the Stieltjes transform of the Marchenko–Pastur distribution with ratio `p / N`.
-/
theorem integral_norm_resolventTransform_sub_marchenkoPastur_le [Nonempty m] [Nonempty n]
    {μ : Measure (Matrix m n ℂ)} (hμ : HasIndependentStandardizedEntries μ) {M : ℝ}
    (hM : ∀ i j, MemLp (fun A : Matrix m n ℂ ↦ A i j) 4 μ ∧ ∫ A, ‖A i j‖ ^ 4 ∂μ ≤ M) {z : ℂ}
    (hz : 0 < z.im) :
    ∫ A, ‖resolventTransform A.sampleCovariance.realSpectralMeasure z -
        resolventTransform (marchenkoPastur ((Fintype.card m : ℝ) / Fintype.card n)) z‖ ∂μ ≤
      ‖z‖ / z.im ^ 2 * (√(4 * M / z.im ^ 2 * (Fintype.card n : ℝ)⁻¹) +
        2 * (Fintype.card n : ℝ)⁻¹ / z.im) := by
  simp only [Matrix.sampleCovariance]
  classical
  have hP := hμ.isProbabilityMeasure
  have hp : (0 : ℝ) < Fintype.card m := Nat.cast_pos.2 Fintype.card_pos
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  set c : ℝ := (Fintype.card n : ℝ)⁻¹ with hc
  let D : m → Matrix m n ℂ → ℝ := fun i A ↦
    ‖A.rowForm c z i - (c : ℂ) * (A.rowResolvent c z i).trace‖
  have hsqi : ∀ i, Integrable (fun A ↦ D i A ^ 2) μ := fun i ↦
    integrable_norm_sq_rowForm_sub hμ i (fun k ↦ (hM i k).1) (fun k ↦ (hM i k).2) c hz.ne'
  have hsq : ∀ i, ∫ A, D i A ^ 2 ∂μ ≤ 4 * (c ^ 2 * M) * Fintype.card n / z.im ^ 2 := fun i ↦
    integral_norm_sq_rowForm_sub_le hμ i (fun k ↦ (hM i k).1) (fun k ↦ (hM i k).2) c hz.ne'
  have hDm : ∀ i, AEStronglyMeasurable (D i) μ := fun i ↦ by
    have h := Real.continuous_sqrt.comp_aestronglyMeasurable (hsqi i).aestronglyMeasurable
    refine h.congr (Eventually.of_forall fun A ↦ ?_)
    exact Real.sqrt_sq (norm_nonneg _)
  have hDint : ∀ i, Integrable (D i) μ := fun i ↦
    ((memLp_two_iff_integrable_sq (hDm i)).2 (hsqi i)).integrable one_le_two
  have hD1 : ∀ i, ∫ A, D i A ∂μ ≤ √(4 * M / z.im ^ 2 * c) := fun i ↦ by
    refine (integral_le_sqrt_integral_sq (hDm i) (hsqi i)).trans (Real.sqrt_le_sqrt ?_)
    refine (hsq i).trans (le_of_eq ?_)
    rw [hc]
    field_simp
  let F : Matrix m n ℂ → ℝ := fun A ↦ ‖z‖ / z.im ^ 2 * ((Fintype.card m : ℝ)⁻¹ * ∑ i,
    (D i A + 2 * c / z.im))
  have hDc : ∀ i, Integrable (fun A ↦ D i A + 2 * c / z.im) μ := fun i ↦
    (hDint i).add (integrable_const _)
  have hFint : Integrable F μ :=
    ((integrable_finsetSum _ fun i _ ↦ hDc i).const_mul _).const_mul _
  have hFeq : ∫ A, F A ∂μ = ‖z‖ / z.im ^ 2 * ((Fintype.card m : ℝ)⁻¹ * ∑ i,
      (∫ A, D i A ∂μ + 2 * c / z.im)) := by
    simp only [F]
    rw [integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun i _ ↦ hDc i]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_add (hDint i) (integrable_const _), integral_const, probReal_univ, one_smul]
  have hz0 : 0 ≤ ‖z‖ / z.im ^ 2 := by positivity
  calc ∫ A, ‖resolventTransform (((c : ℝ) : ℂ) • (A * Aᴴ)).realSpectralMeasure z -
        resolventTransform (marchenkoPastur ((Fintype.card m : ℝ) / Fintype.card n)) z‖ ∂μ
      ≤ ∫ A, F A ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun A ↦ norm_nonneg _) hFint
          (Eventually.of_forall fun A ↦ norm_resolventTransform_sub_marchenkoPastur_le_sum A hz)
    _ = ‖z‖ / z.im ^ 2 * ((Fintype.card m : ℝ)⁻¹ * ∑ i,
          (∫ A, D i A ∂μ + 2 * c / z.im)) := hFeq
    _ ≤ ‖z‖ / z.im ^ 2 * ((Fintype.card m : ℝ)⁻¹ * ∑ _i : m,
          (√(4 * M / z.im ^ 2 * c) + 2 * c / z.im)) := by
        gcongr with i
        exact hD1 i
    _ = ‖z‖ / z.im ^ 2 * (√(4 * M / z.im ^ 2 * c) + 2 * c / z.im) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc (Fintype.card m : ℝ)⁻¹,
          inv_mul_cancel₀ hp.ne', one_mul]

omit [DecidableEq n] in
/-- The distance of the Stieltjes transform to a constant has the same mean for a law on
matrices over `ℝ` or `ℂ` and for its image over the complex numbers. -/
theorem integral_map_toComplex_norm_resolventTransform_sub {𝕜 : Type*} [RCLike 𝕜]
    (μ : Measure (Matrix m n 𝕜)) (c : ℝ) {z : ℂ} (hz : z.im ≠ 0) (L : ℂ) :
    ∫ B, ‖resolventTransform ((c : ℂ) • (B * Bᴴ)).realSpectralMeasure z - L‖
        ∂μ.map (fun A : Matrix m n 𝕜 ↦ A.map RCLike.toComplex) =
      ∫ A, ‖resolventTransform ((c : 𝕜) • (A * Aᴴ)).realSpectralMeasure z - L‖ ∂μ := by
  have hΦ : Measurable fun A : Matrix m n 𝕜 ↦ A.map RCLike.toComplex :=
    Matrix.measurable_map_toComplex
  have hF : Measurable fun B : Matrix m n ℂ ↦
      ‖resolventTransform ((c : ℂ) • (B * Bᴴ)).realSpectralMeasure z - L‖ :=
    ((Matrix.measurable_resolventTransform_realSpectralMeasure_smul_mul_conjTranspose
      c hz).sub measurable_const).norm
  rw [integral_map hΦ.aemeasurable hF.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun A ↦ ?_)
  simp only
  rw [Matrix.realSpectralMeasure_smul_mul_conjTranspose_map_toComplex]

omit [DecidableEq n] in
/-- Integrating a continuous function against the spectral measure of `c • (A * Aᴴ)` is a
measurable function of `A`, up to a null set. -/
theorem aestronglyMeasurable_integral_realSpectralMeasure_smul_mul_conjTranspose
    {𝕜 : Type*} [RCLike 𝕜] (μ : Measure (Matrix m n 𝕜)) (c : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    AEStronglyMeasurable
      (fun A : Matrix m n 𝕜 ↦ ∫ x, f x ∂((c : 𝕜) • (A * Aᴴ)).realSpectralMeasure) μ := by
  have hg : Measurable fun A : Matrix m n 𝕜 ↦ A * Aᴴ := Measurable.of_eval_matrix _ fun i j ↦
    ((continuous_id.matrix_mul continuous_id.matrix_conjTranspose).matrix_elem i j).measurable
  have hH : ∀ᵐ B ∂μ.map (fun A : Matrix m n 𝕜 ↦ A * Aᴴ), B.IsHermitian :=
    (ae_map_iff hg.aemeasurable Matrix.measurableSet_isHermitian).2
      (ae_of_all _ fun A ↦ Matrix.isHermitian_mul_conjTranspose_self A)
  exact (aestronglyMeasurable_integral_realSpectralMeasure hH c hf).comp_aemeasurable
    hg.aemeasurable

end Steps

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℕ → ℕ} {y M : ℝ}

/-- **The Stieltjes transform of the spectral measure converges in mean** to that of the
Marchenko–Pastur distribution, at every point of the upper half plane. -/
theorem tendsto_integral_norm_resolventTransform_realSpectralMeasure_sub_marchenkoPastur
    (hy : 0 < y) (hp : Tendsto (fun N : ℕ ↦ (p N : ℝ) / N) atTop (𝓝 y))
    {μ : ∀ N : ℕ, Measure (Matrix (Fin (p N)) (Fin N) 𝕜)}
    (hμ : ∀ N, HasIndependentStandardizedEntries (μ N))
    (hM : ∀ N i j, MemLp (fun A : Matrix (Fin (p N)) (Fin N) 𝕜 ↦ A i j) 4 (μ N) ∧
      ∫ A, ‖A i j‖ ^ 4 ∂μ N ≤ M) {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun N : ℕ ↦ ∫ A, ‖resolventTransform A.sampleCovariance.realSpectralMeasure z -
        resolventTransform (marchenkoPastur y) z‖ ∂μ N) atTop (𝓝 0) := by
  simp_rw [Matrix.sampleCovariance_fin]
  -- the bound
  have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ ↦ √(4 * M / z.im ^ 2 * (N : ℝ)⁻¹)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto _).comp (h1.const_mul (4 * M / z.im ^ 2))
    rw [mul_zero, Real.sqrt_zero] at h
    exact h
  have h3 : Tendsto (fun N : ℕ ↦ |(p N : ℝ) / N - y|) atTop (𝓝 0) := by
    have := (hp.sub_const y).abs
    simpa using this
  have hlim : Tendsto (fun N : ℕ ↦ ‖z‖ / z.im ^ 2 * (√(4 * M / z.im ^ 2 * (N : ℝ)⁻¹) +
      2 * (N : ℝ)⁻¹ / z.im) +
      |(p N : ℝ) / N - y| * (‖z‖ / z.im ^ 2 + 1 / z.im) / z.im) atTop (𝓝 0) := by
    have := ((h2.add ((h1.const_mul 2).div_const z.im)).const_mul (‖z‖ / z.im ^ 2)).add
      ((h3.mul_const (‖z‖ / z.im ^ 2 + 1 / z.im)).div_const z.im)
    convert this using 2
    simp
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ) / N := hp.eventually (lt_mem_nhds hy)
  refine squeeze_zero' (Eventually.of_forall fun N ↦ integral_nonneg fun A ↦ norm_nonneg _) ?_
    hlim
  filter_upwards [hpos] with N hN
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp at hN
  have hpN0 : p N ≠ 0 := by
    intro h0
    rw [h0] at hN
    simp at hN
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN0⟩⟩
  have : Nonempty (Fin (p N)) := ⟨⟨0, Nat.pos_of_ne_zero hpN0⟩⟩
  have hP := (hμ N).isProbabilityMeasure
  -- the complex matrix
  set μ' : Measure (Matrix (Fin (p N)) (Fin N) ℂ) :=
    (μ N).map fun A : Matrix (Fin (p N)) (Fin N) 𝕜 ↦ A.map RCLike.toComplex with hμ'
  have hΦ : Measurable fun A : Matrix (Fin (p N)) (Fin N) 𝕜 ↦ A.map RCLike.toComplex :=
    Matrix.measurable_map_toComplex
  have hμ'I : HasIndependentStandardizedEntries μ' := (hμ N).map_toComplex
  have hP' := hμ'I.isProbabilityMeasure
  have hentry : ∀ i j, Measurable fun B : Matrix (Fin (p N)) (Fin N) ℂ ↦ B i j := fun i j ↦
    Matrix.measurable_apply
  have hM' : ∀ i j, MemLp (fun B : Matrix (Fin (p N)) (Fin N) ℂ ↦ B i j) 4 μ' ∧
      ∫ B, ‖B i j‖ ^ 4 ∂μ' ≤ M := fun i j ↦ by
    constructor
    · rw [hμ', memLp_map_measure_iff (hentry i j).aestronglyMeasurable hΦ.aemeasurable]
      exact (hM N i j).1.congr_norm
        (RCLike.continuous_toComplex.measurable.comp Matrix.measurable_apply).aestronglyMeasurable
        (ae_of_all _ fun A ↦ (RCLike.norm_toComplex _).symm)
    · rw [hμ', integral_map hΦ.aemeasurable ((hentry i j).norm.pow_const 4).aestronglyMeasurable]
      simp only [Matrix.map_apply, RCLike.norm_toComplex]
      exact (hM N i j).2
  have hB := integral_norm_resolventTransform_sub_marchenkoPastur_le hμ'I hM' hz
  simp only [Matrix.sampleCovariance, Fintype.card_fin] at hB
  have hyN : 0 < (p N : ℝ) / N := hN
  have hcont := norm_resolventTransform_marchenkoPastur_sub_le hy hyN hz
  set L : ℂ := resolventTransform (marchenkoPastur y) z with hL
  set L' : ℂ := resolventTransform (marchenkoPastur ((p N : ℝ) / N)) z with hL'
  rw [← integral_map_toComplex_norm_resolventTransform_sub (μ N) (N : ℝ)⁻¹ hz.ne' L, ← hμ']
  -- the triangle inequality under the integral
  have hm : Measurable fun B : Matrix (Fin (p N)) (Fin N) ℂ ↦
      ‖resolventTransform ((((N : ℝ)⁻¹ : ℝ) : ℂ) • (B * Bᴴ)).realSpectralMeasure z - L'‖ :=
    ((Matrix.measurable_resolventTransform_realSpectralMeasure_smul_mul_conjTranspose
      _ hz.ne').sub measurable_const).norm
  have hi : Integrable (fun B : Matrix (Fin (p N)) (Fin N) ℂ ↦
      ‖resolventTransform ((((N : ℝ)⁻¹ : ℝ) : ℂ) • (B * Bᴴ)).realSpectralMeasure z - L'‖) μ' := by
    refine Integrable.of_bound hm.aestronglyMeasurable (|z.im|⁻¹ + ‖L'‖)
      (Eventually.of_forall fun B ↦ ?_)
    rw [norm_norm]
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    exact (Matrix.isHermitian_smul_mul_conjTranspose B
      _).norm_resolventTransform_realSpectralMeasure_le hz.ne'
  calc ∫ B, ‖resolventTransform ((((N : ℝ)⁻¹ : ℝ) : ℂ) • (B * Bᴴ)).realSpectralMeasure z - L‖ ∂μ'
      ≤ ∫ B, (‖resolventTransform ((((N : ℝ)⁻¹ : ℝ) : ℂ) • (B * Bᴴ)).realSpectralMeasure z -
          L'‖ + ‖L' - L‖) ∂μ' :=
        integral_mono_of_nonneg (Eventually.of_forall fun B ↦ norm_nonneg _)
          (hi.add (integrable_const _)) (Eventually.of_forall fun B ↦ by
            simpa using norm_sub_le_norm_sub_add_norm_sub _ L' L)
    _ = ∫ B, ‖resolventTransform ((((N : ℝ)⁻¹ : ℝ) : ℂ) • (B * Bᴴ)).realSpectralMeasure z -
          L'‖ ∂μ' + ‖L' - L‖ := by
        rw [integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ _ := add_le_add hB hcont

/-- **The Marchenko–Pastur law, in expectation**, for a sequence of laws of `p N × N` matrices
with independent centred entries of variance `1` whose fourth moments are bounded uniformly in
`N`: if `p N / N → y > 0`, the expected spectral measure of `N⁻¹ A Aᴴ` converges weakly to the
Marchenko–Pastur distribution with ratio `y`. Independence and variance `1` alone do not imply
this; see the header of `Dyson/Probability/Distributions/MarchenkoPastur.lean`. -/
theorem tendsto_integral_integral_realSpectralMeasure_marchenkoPastur (hy : 0 < y)
    (hp : Tendsto (fun N : ℕ ↦ (p N : ℝ) / N) atTop (𝓝 y))
    {μ : ∀ N : ℕ, Measure (Matrix (Fin (p N)) (Fin N) 𝕜)}
    (hμ : ∀ N, HasIndependentStandardizedEntries (μ N))
    (hM : ∀ N i j, MemLp (fun A : Matrix (Fin (p N)) (Fin N) 𝕜 ↦ A i j) 4 (μ N) ∧
      ∫ A, ‖A i j‖ ^ 4 ∂μ N ≤ M) (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ A, (∫ x, f x ∂A.sampleCovariance.realSpectralMeasure) ∂μ N) atTop
      (𝓝 (∫ x, f x ∂marchenkoPastur y)) := by
  simp_rw [Matrix.sampleCovariance_fin]
  have := isProbabilityMeasure_marchenkoPastur hy
  have hP : ∀ N, IsProbabilityMeasure (μ N) := fun N ↦ (hμ N).isProbabilityMeasure
  refine tendsto_integral_integral_of_tendsto_integral_norm_resolventTransform_sub (P := μ)
    (ξ := fun N A ↦ ((((N : ℝ)⁻¹ : ℝ) : 𝕜) • (A * A.conjTranspose)).realSpectralMeasure)
    ?_ (fun N g ↦ ?_) (fun N z hz ↦ ?_)
    (fun z hz ↦ by
      simpa only [Matrix.sampleCovariance_fin] using
        tendsto_integral_norm_resolventTransform_realSpectralMeasure_sub_marchenkoPastur
          hy hp hμ hM hz) f
  · have hpos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ) / N := hp.eventually (lt_mem_nhds hy)
    filter_upwards [hpos] with N hN
    have hpN0 : p N ≠ 0 := by
      intro h0
      rw [h0] at hN
      simp at hN
    have : Nonempty (Fin (p N)) := ⟨⟨0, Nat.pos_of_ne_zero hpN0⟩⟩
    exact Eventually.of_forall fun A ↦ ((Matrix.isHermitian_mul_conjTranspose_self A).smul_ofReal
      _).isProbabilityMeasure_realSpectralMeasure
  · exact aestronglyMeasurable_integral_realSpectralMeasure_smul_mul_conjTranspose (μ N) _
      g.continuous
  · exact (Matrix.measurable_resolventTransform_realSpectralMeasure_smul_mul_conjTranspose _
      hz.ne').aestronglyMeasurable

/-- **The Marchenko–Pastur law, almost surely**, for `p N × N` random matrices `X N` on one
probability space with independent centred entries of variance `1` whose fourth moments are
bounded uniformly in `N`: if `p N / N → y > 0`, the spectral measure of `N⁻¹ X Xᴴ` converges
weakly to the Marchenko–Pastur distribution with ratio `y`, almost surely. Nothing is assumed
about how `X N` and `X M` depend on each other.

This is Bai–Silverstein, Theorem 3.10, under a stronger hypothesis. That theorem is for the
matrix `S = n⁻¹ X Xᴴ` of their (3.0.1), with `p / n → y ∈ (0, ∞)`, independent entries with a
common mean and variance, and the condition (3.2.1) of Lindeberg type,
`(η² n p)⁻¹ ∑ 𝔼 [|x j k|² ; |x j k| ≥ η √n] → 0` for every `η > 0`. For centred entries of
variance `1` and fourth moments bounded by `M`, the left side is at most `M / (η⁴ n)`,
which tends to zero for each fixed `η > 0`. -/
theorem tendstoWeaklyAE_realSpectralMeasure_marchenkoPastur {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (hy : 0 < y) (hp : Tendsto (fun N : ℕ ↦ (p N : ℝ) / N) atTop (𝓝 y))
    {X : ∀ N : ℕ, Ω → Matrix (Fin (p N)) (Fin N) 𝕜} (hX : ∀ N, AEMeasurable (X N) P)
    (hlaw : ∀ N, HasIndependentStandardizedEntries (P.map (X N)))
    (hM : ∀ N i j, MemLp (fun ω ↦ X N ω i j) 4 P ∧ ∫ ω, ‖X N ω i j‖ ^ 4 ∂P ≤ M) :
    TendstoWeaklyAE P (fun (N : ℕ) ω ↦ (X N ω).sampleCovariance.realSpectralMeasure) atTop
      (marchenkoPastur y) := by
  simp_rw [Matrix.sampleCovariance_fin]
  have := isProbabilityMeasure_marchenkoPastur hy
  have hPprob : IsProbabilityMeasure P := ⟨by
    have h := (hlaw 0).isProbabilityMeasure.measure_univ
    rwa [Measure.map_apply_of_aemeasurable (hX 0) MeasurableSet.univ, Set.preimage_univ] at h⟩
  have hpos : ∀ᶠ N : ℕ in atTop, y / 2 < (p N : ℝ) / N :=
    hp.eventually (lt_mem_nhds (half_lt_self hy))
  have hentry : ∀ N i j, Measurable fun A : Matrix (Fin (p N)) (Fin N) 𝕜 ↦ A i j :=
    fun N i j ↦ Matrix.measurable_apply
  have hM' : ∀ N i j, MemLp (fun A : Matrix (Fin (p N)) (Fin N) 𝕜 ↦ A i j) 4 (P.map (X N)) ∧
      ∫ A, ‖A i j‖ ^ 4 ∂P.map (X N) ≤ M := fun N i j ↦ by
    constructor
    · exact (memLp_map_measure_iff (hentry N i j).aestronglyMeasurable (hX N)).2 (hM N i j).1
    · rw [integral_map (hX N) ((hentry N i j).norm.pow_const 4).aestronglyMeasurable]
      exact (hM N i j).2
  refine tendstoWeaklyAE_of_forall_ae_tendsto_resolventTransform ?_ fun z hz ↦ ?_
  · filter_upwards [hpos] with N hN
    have hpN0 : p N ≠ 0 := by
      intro h0
      rw [h0] at hN
      simp at hN
      linarith
    have : Nonempty (Fin (p N)) := ⟨⟨0, Nat.pos_of_ne_zero hpN0⟩⟩
    exact Eventually.of_forall fun ω ↦ ((Matrix.isHermitian_mul_conjTranspose_self _).smul_ofReal
      _).isProbabilityMeasure_realSpectralMeasure
  -- the Stieltjes transform at `z`, as a function of the matrix
  let τ : ∀ N : ℕ, Matrix (Fin (p N)) (Fin N) 𝕜 → ℂ := fun N A ↦
    resolventTransform ((((N : ℝ)⁻¹ : ℝ) : 𝕜) • (A * A.conjTranspose)).realSpectralMeasure z
  have hτm : ∀ N, Measurable (τ N) := fun N ↦
    Matrix.measurable_resolventTransform_realSpectralMeasure_smul_mul_conjTranspose _ hz.ne'
  have hτB : ∀ N A, ‖τ N A‖ ≤ |z.im|⁻¹ := fun N A ↦
    ((Matrix.isHermitian_mul_conjTranspose_self A).smul_ofReal
      _).norm_resolventTransform_realSpectralMeasure_le hz.ne'
  have hmn1 : ∀ (N : ℕ) (e : ℂ), Measurable fun A ↦ ‖τ N A - e‖ := fun N e ↦
    ((hτm N).sub measurable_const).norm
  have hmn4 : ∀ (N : ℕ) (e : ℂ), Measurable fun A ↦ ‖τ N A - e‖ ^ 4 := fun N e ↦
    (hmn1 N e).pow_const 4
  have hYm : ∀ N, AEStronglyMeasurable (fun ω ↦ τ N (X N ω)) P := fun N ↦
    (hτm N).aestronglyMeasurable.comp_aemeasurable (hX N)
  have hY4 : ∀ N, MemLp (fun ω ↦ τ N (X N ω)) 4 P := fun N ↦
    MemLp.of_bound (hYm N) |z.im|⁻¹ (Eventually.of_forall fun ω ↦ hτB N _)
  have hYi : ∀ N, Integrable (fun ω ↦ τ N (X N ω)) P := fun N ↦
    (hY4 N).integrable (by norm_num)
  -- the mean converges
  have hL1 := tendsto_integral_norm_resolventTransform_realSpectralMeasure_sub_marchenkoPastur
    hy hp hlaw hM' hz
  simp only [Matrix.sampleCovariance_fin] at hL1
  have hmean : Tendsto (fun N ↦ ∫ ω, τ N (X N ω) ∂P) atTop
      (𝓝 (resolventTransform (marchenkoPastur y) z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun N ↦ norm_nonneg _) (fun N ↦ ?_) hL1
    have e : ∫ ω, τ N (X N ω) ∂P - resolventTransform (marchenkoPastur y) z =
        ∫ ω, (τ N (X N ω) - resolventTransform (marchenkoPastur y) z) ∂P := by
      rw [integral_sub (hYi N) (integrable_const _), integral_const, probReal_univ, one_smul]
    have e2 : ∫ A, ‖τ N A - resolventTransform (marchenkoPastur y) z‖ ∂P.map (X N) =
        ∫ ω, ‖τ N (X N ω) - resolventTransform (marchenkoPastur y) z‖ ∂P :=
      integral_map (hX N) (hmn1 N _).aestronglyMeasurable
    rw [e]
    exact (norm_integral_le_integral_norm _).trans_eq e2.symm
  -- concentration
  have hconc : ∀ᶠ N : ℕ in atTop,
      ∫ ω, ‖τ N (X N ω) - ∫ ω', τ N (X N ω') ∂P‖ ^ 4 ∂P ≤
        1024 / (y ^ 2 * z.im ^ 4) * (1 / (N : ℝ) ^ 2) := by
    filter_upwards [hpos] with N hN
    have hN0 : N ≠ 0 := by
      rintro rfl
      simp at hN
      linarith
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
    have h : ∫ A, ‖τ N A - ∫ B, τ N B ∂P.map (X N)‖ ^ 4 ∂P.map (X N) ≤
        256 / ((Fintype.card (Fin (p N)) : ℝ) ^ 2 * z.im ^ 4) :=
      integral_norm_resolventTransform_mul_conjTranspose_sub_integral_pow_four_le
        (hlaw N).iIndepFun (N : ℝ)⁻¹ hz.ne'
    have e4 : ∫ A, ‖τ N A - ∫ ω', τ N (X N ω') ∂P‖ ^ 4 ∂P.map (X N) =
        ∫ ω, ‖τ N (X N ω) - ∫ ω', τ N (X N ω') ∂P‖ ^ 4 ∂P :=
      integral_map (hX N) (hmn4 N _).aestronglyMeasurable
    rw [Fintype.card_fin, integral_map (hX N) (hτm N).aestronglyMeasurable, e4] at h
    refine h.trans ?_
    have hpN : y / 2 * N < p N := by rwa [lt_div_iff₀ hNpos] at hN
    have h4 : (y / 2 * N) ^ 2 ≤ (p N : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hpN.le 2
    have hz4 : 0 < z.im ^ 4 := by positivity
    calc 256 / ((p N : ℝ) ^ 2 * z.im ^ 4) ≤ 256 / ((y / 2 * N) ^ 2 * z.im ^ 4) := by
          gcongr
      _ = 1024 / (y ^ 2 * z.im ^ 4) * (1 / (N : ℝ) ^ 2) := by
          field_simp
          ring
  have hsumm : Summable fun N : ℕ ↦ 1024 / (y ^ 2 * z.im ^ 4) * (1 / (N : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _
  exact ae_tendsto_of_integral_norm_sub_integral_pow_four_le hY4 hsumm hconc hmean

/-! ### Wishart matrices -/

/-- **The Marchenko–Pastur law for real Wishart matrices**, in expectation: the spectral measure
of `N⁻¹ A Aᵀ`, for `A` with `p N` rows and `N` columns of independent standard Gaussian entries
and `p N / N → y`, converges to the Marchenko–Pastur distribution with ratio `y`. -/
theorem tendsto_integral_integral_realSpectralMeasure_realGinibreEnsemble (hy : 0 < y)
    (hp : Tendsto (fun N : ℕ ↦ (p N : ℝ) / N) atTop (𝓝 y))
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ A, (∫ x, f x ∂A.sampleCovariance.realSpectralMeasure)
        ∂realGinibreEnsemble (Fin (p N)) (Fin N)) atTop (𝓝 (∫ x, f x ∂marchenkoPastur y)) :=
  tendsto_integral_integral_realSpectralMeasure_marchenkoPastur hy hp
    (fun _ ↦ hasIndependentStandardizedEntries_realGinibreEnsemble)
    (M := ∫ x, ‖x‖ ^ 4 ∂gaussianReal 0 1)
    (fun _ i j ↦ ⟨memLp_apply_independentEnsemble i j (memLp_id_gaussianReal' 4 (by simp)),
      (integral_norm_pow_apply_independentEnsemble i j 4).le⟩) f

/-- **The Marchenko–Pastur law for complex Wishart matrices**, in expectation. -/
theorem tendsto_integral_integral_realSpectralMeasure_complexGinibreEnsemble (hy : 0 < y)
    (hp : Tendsto (fun N : ℕ ↦ (p N : ℝ) / N) atTop (𝓝 y))
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ A, (∫ x, f x ∂A.sampleCovariance.realSpectralMeasure)
        ∂complexGinibreEnsemble (Fin (p N)) (Fin N)) atTop (𝓝 (∫ x, f x ∂marchenkoPastur y)) :=
  tendsto_integral_integral_realSpectralMeasure_marchenkoPastur hy hp
    (fun _ ↦ hasIndependentStandardizedEntries_complexGinibreEnsemble)
    (M := ∫ x, ‖x‖ ^ 4 ∂stdComplexGaussian)
    (fun _ i j ↦ ⟨memLp_apply_independentEnsemble i j (memLp_id_stdComplexGaussian 4 (by simp)),
      (integral_norm_pow_apply_independentEnsemble i j 4).le⟩) f

end ProbabilityTheory
