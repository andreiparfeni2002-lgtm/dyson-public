/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.Ensemble.Wigner.Minor
public import Dyson.Ensemble.Wigner.ToComplex
public import Dyson.LinearAlgebra.Matrix.Resolvent
public import Dyson.Probability.Distributions.Semicircle
public import Dyson.Probability.QuadraticForm
public import Dyson.Probability.SpectralStatistics
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# The self-consistent equation for the Stieltjes transform of a Wigner matrix

Let `A` be a Wigner matrix of size `N` whose entries have fourth moments at most `M`, let
`H = A / √N`, and let `s` be the Stieltjes transform of the spectral measure of `H`, a random
function. This file proves that `s (z)` converges in mean to the Stieltjes transform `m (z)` of
the semicircle distribution, with a rate: `𝔼 |s (z) - m (z)| ≤ C / √N`. This is the heart of
the proof of Wigner's semicircle law by the method of Stieltjes transforms.

## Main results

* `ProbabilityTheory.integral_norm_sq_schurForm_sub_le`: the quadratic form of the Schur
  complement formula is close to the normalized trace of the resolvent of the minor.
* `ProbabilityTheory.integral_norm_resolventTransform_sub_le`,
  `ProbabilityTheory.exists_integral_norm_resolventTransform_sub_le`:
  `𝔼 |s (z) - m (z)| ≤ C / √N`, for real symmetric or complex Hermitian Wigner matrices, with
  the constant written out and without.
* `ProbabilityTheory.norm_resolventTransform_sub_le_sum`: the bound for one Hermitian matrix,
  with no probability, from which both bounds in mean are obtained.
* `ProbabilityTheory.integral_norm_schurForm_sub_le`,
  `ProbabilityTheory.integral_norm_resolventTransform_sub_le_of_truncation`: the same without
  fourth moments. The bound is in terms of a level `η` and of the quantity of the Lindeberg
  condition at that level; it gives `𝔼 |s (z) - m (z)| → 0` under the Lindeberg condition.
* `ProbabilityTheory.integrable_resolventTransform_realSpectralMeasure`: the Stieltjes transform
  of the spectral measure is an integrable function of the matrix, for a law carried by
  Hermitian matrices. Its measurability is in `Dyson/Probability/SpectralStatistics.lean`.

## The proof

Write `G` for the resolvent of `H` at `z = E + i η`, with `η > 0`, and `G⁽ⁱ⁾` for the resolvent
of the minor of `H` obtained by removing row and column `i`.

1. *The Schur complement formula* (`Matrix.IsHermitian.greenFunction_apply_self_mul`):
   `G i i * (H i i - z - Q i) = 1`, where `Q i = ∑ k l ≠ i, H i k * G⁽ⁱ⁾ k l * H l i`.
2. *Summing over `i`* (`Matrix.IsHermitian.trace_greenFunction_sq_add`), with no probability:
   `s ^ 2 + z * s + 1 = -N⁻¹ * ∑ i, (Q i - s - H i i) * G i i`.
3. *The quadratic form.* Row `i` of `H` is independent of the minor
   (`HasVarianceProfile.indepFun_row_submatrix`), so `G⁽ⁱ⁾` can be held fixed while the row is
   averaged. The mean of `Q i` over the row is `N⁻¹ * tr G⁽ⁱ⁾`, because the entries off the
   diagonal have variance `1 / N`, and its variance is at most `4 M / N ^ 2` times
   `∑ k l, |G⁽ⁱ⁾ k l| ^ 2 ≤ N / η ^ 2`
   (`integral_norm_sq_sum_mul_mul_conj_sub_le`, the Ward identity). Hence
   `𝔼 |Q i - N⁻¹ * tr G⁽ⁱ⁾| ^ 2 ≤ 4 M / (N η ^ 2)`.
4. *The minor.* `|tr G - tr G⁽ⁱ⁾| ≤ 1 / η`
   (`Matrix.IsHermitian.norm_trace_greenFunction_sub_trace_submatrix_le`), so
   `|N⁻¹ * tr G⁽ⁱ⁾ - s| ≤ 1 / (N η)`.
5. *The diagonal entry.* `𝔼 |H i i| ≤ M ^ (1/4) / √N`.
6. Since `|G i i| ≤ 1 / η`, steps 2 to 5 give `𝔼 |s ^ 2 + z * s + 1| ≤ C / √N`.
7. *Stability* (`norm_sub_resolventTransform_semicircle_le`): `|s - m| ≤ |s ^ 2 + z s + 1| / η`,
   pointwise, because `s` is in the upper half plane and the other root of the equation is not.

No concentration of `s` around its mean is needed: the equation holds approximately for the
random `s` itself, and stability at a fixed `η` is elementary.

The real symmetric case is reduced to the complex case by `RCLike.toComplex`.

## References

* Anderson, Guionnet, Zeitouni, *An introduction to random matrices*, Section 2.4.2.
* Bai, Silverstein, *Spectral analysis of large dimensional random matrices*, Section 2.3.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace ProbabilityTheory

section Row

variable {n : Type*} [Fintype n] [LinearOrder n] {S : Matrix n n ℝ}
  {μ : Measure (Matrix n n ℂ)}

/-- The quadratic form of the Schur complement formula: square integrability and the bound on
the second moment, together. -/
private theorem integral_norm_sq_schurForm_sub_le_aux (hμ : HasVarianceProfile S μ) (i : n)
    (hS : ∀ k, k ≠ i → S i k = 1)
    (hint : ∀ k, Integrable (fun A : Matrix n n ℂ ↦ ‖A i k‖ ^ 4) μ) {M : ℝ}
    (hM : ∀ k, ∫ A, ‖A i k‖ ^ 4 ∂μ ≤ M) (c : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun A : Matrix n n ℂ ↦ ‖((c : ℂ) • A).schurForm z i - (c : ℂ) ^ 2 *
        ((((c : ℂ) • A).submatrix (↑) (↑) :
          Matrix {k // k ≠ i} {k // k ≠ i} ℂ).greenFunction z).trace‖ ^ 2) μ ∧
    ∫ A, ‖((c : ℂ) • A).schurForm z i - (c : ℂ) ^ 2 *
        ((((c : ℂ) • A).submatrix (↑) (↑) :
          Matrix {k // k ≠ i} {k // k ≠ i} ℂ).greenFunction z).trace‖ ^ 2 ∂μ ≤
      4 * (c ^ 4 * M) * Fintype.card n / z.im ^ 2 := by
  have hP := hμ.isProbabilityMeasure
  -- the row, the minor, and their laws
  let R : Matrix n n ℂ → ({k // k ≠ i} → ℂ) := fun A k ↦ A i k
  let Mn : Matrix n n ℂ → Matrix {k // k ≠ i} {k // k ≠ i} ℂ := fun A ↦ A.submatrix (↑) (↑)
  have hR : Measurable R := Measurable.of_eval fun k ↦ Matrix.measurable_apply
  have hMn : Measurable Mn := Measurable.of_eval_matrix _ fun a b ↦ Matrix.measurable_apply
  -- the quantity to integrate, as a function of the row and the minor
  let G : Matrix {k // k ≠ i} {k // k ≠ i} ℂ → Matrix {k // k ≠ i} {k // k ≠ i} ℂ :=
    fun m ↦ ((c : ℂ) • m).greenFunction z
  have hG : Measurable G := (Matrix.measurable_greenFunction z).comp
    (Measurable.of_eval_matrix _ fun a b ↦ Matrix.measurable_apply.const_mul _)
  let Φ : ({k // k ≠ i} → ℂ) × Matrix {k // k ≠ i} {k // k ≠ i} ℂ → ℝ := fun x ↦
    ‖∑ k, ∑ l, ((c : ℂ) * x.1 k) * G x.2 k l * conj ((c : ℂ) * x.1 l) -
      ∑ k, ((c ^ 2 : ℝ) : ℂ) * G x.2 k k‖ ^ 2
  have hΦ : Measurable Φ := by
    have hG' : ∀ k l, Measurable fun x : ({k // k ≠ i} → ℂ) ×
        Matrix {k // k ≠ i} {k // k ≠ i} ℂ ↦ G x.2 k l := fun k l ↦
      (hG.comp measurable_snd).eval_matrix
    have hx : ∀ k, Measurable fun x : ({k // k ≠ i} → ℂ) ×
        Matrix {k // k ≠ i} {k // k ≠ i} ℂ ↦ (c : ℂ) * x.1 k := fun k ↦
      ((measurable_pi_apply k).comp measurable_fst).const_mul _
    refine ((Measurable.sub ?_ ?_).norm).pow_const 2
    · exact Finset.measurable_fun_sum _ fun k _ ↦ Finset.measurable_fun_sum _ fun l _ ↦
        ((hx k).mul (hG' k l)).mul (Complex.continuous_conj.measurable.comp (hx l))
    · exact Finset.measurable_fun_sum _ fun k _ ↦ (hG' k k).const_mul _
  -- for a Hermitian matrix the integrand is `Φ` of the row and the minor
  have hae : ∀ᵐ A ∂μ, ‖((c : ℂ) • A).schurForm z i - (c : ℂ) ^ 2 *
      ((((c : ℂ) • A).submatrix (↑) (↑) :
        Matrix {k // k ≠ i} {k // k ≠ i} ℂ).greenFunction z).trace‖ ^ 2 = Φ (R A, Mn A) := by
    filter_upwards [hμ.isHermitian] with A hA
    have e1 : ((c : ℂ) • A).schurForm z i = ∑ k : {k // k ≠ i}, ∑ l : {k // k ≠ i},
        ((c : ℂ) * A i k) * G (Mn A) k l * conj ((c : ℂ) * A i l) := by
      rw [Matrix.schurForm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hconj : conj (A i l) = A l i := hA.apply l i
      rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul,
        Complex.conj_ofReal, hconj]
      rfl
    have e2 : (c : ℂ) ^ 2 * ((((c : ℂ) • A).submatrix (↑) (↑) :
        Matrix {k // k ≠ i} {k // k ≠ i} ℂ).greenFunction z).trace =
        ∑ k : {k // k ≠ i}, ((c ^ 2 : ℝ) : ℂ) * G (Mn A) k k := by
      rw [Matrix.trace, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.diag_apply]
      push_cast
      rfl
    rw [e1, e2]
  have hM0 : 0 ≤ M := (integral_nonneg fun A ↦ by positivity).trans (hM i)
  have hb0 : 0 ≤ 4 * (c ^ 4 * M) * Fintype.card n / z.im ^ 2 := by positivity
  have hmeasΦ : Measurable fun A ↦ Φ (R A, Mn A) := hΦ.comp (hR.prodMk hMn)
  suffices hlin : ∫⁻ A, ENNReal.ofReal (Φ (R A, Mn A)) ∂μ ≤
      ENNReal.ofReal (4 * (c ^ 4 * M) * Fintype.card n / z.im ^ 2) by
    have hΦint : Integrable (fun A ↦ Φ (R A, Mn A)) μ :=
      ⟨hmeasΦ.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun A ↦ sq_nonneg _)).2
          (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
    refine ⟨hΦint.congr (hae.mono fun A hA ↦ hA.symm), ?_⟩
    rw [integral_congr_ae hae, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun A ↦ sq_nonneg _) hmeasΦ.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hb0 hlin
  -- the row and the minor are independent: Tonelli
  have hprod : μ.map (fun A ↦ (R A, Mn A)) = (μ.map R).prod (μ.map Mn) :=
    (indepFun_iff_map_prod_eq_prod_map_map hR.aemeasurable hMn.aemeasurable).1
      (hμ.indepFun_row_submatrix i)
  have hΦE : Measurable fun x ↦ ENNReal.ofReal (Φ x) := hΦ.ennreal_ofReal
  have h1 : ∫⁻ A, ENNReal.ofReal (Φ (R A, Mn A)) ∂μ =
      ∫⁻ m, ∫⁻ r, ENNReal.ofReal (Φ (r, m)) ∂μ.map R ∂μ.map Mn := by
    rw [← lintegral_map hΦE (hR.prodMk hMn), hprod, lintegral_prod_symm _ hΦE.aemeasurable]
  rw [h1]
  -- the entries of the row, under the law of the row
  have hmem : ∀ k, MemLp (fun A : Matrix n n ℂ ↦ A i k) 4 μ := fun k ↦ by
    rw [← integrable_norm_rpow_iff Matrix.measurable_apply.aestronglyMeasurable (by norm_num)
      (by norm_num)]
    have he : (fun A : Matrix n n ℂ ↦ ‖A i k‖ ^ (4 : ENNReal).toReal) = fun A ↦ ‖A i k‖ ^ 4 := by
      funext A
      rw [show (4 : ENNReal).toReal = ((4 : ℕ) : ℝ) by simp, Real.rpow_natCast]
    rw [he]
    exact hint k
  have hcoord : ∀ k : {k // k ≠ i}, Measurable fun r : {k // k ≠ i} → ℂ ↦ r k := fun k ↦
    measurable_pi_apply k
  have hind : iIndepFun (fun (k : {k // k ≠ i}) (r : {k // k ≠ i} → ℂ) ↦ (c : ℂ) * r k)
      (μ.map R) :=
    (iIndepFun.map (g := R) (f := fun (k : {k // k ≠ i}) (r : {k // k ≠ i} → ℂ) ↦ r k)
      (hμ.iIndepFun_apply_of_ne i) hR.aemeasurable hcoord).comp
      (fun _ x ↦ (c : ℂ) * x) fun _ ↦ measurable_const_mul _
  have hL4 : ∀ k : {k // k ≠ i}, MemLp (fun r : {k // k ≠ i} → ℂ ↦ (c : ℂ) * r k) 4
      (μ.map R) := fun k ↦
    ((memLp_map_measure_iff (hcoord k).aestronglyMeasurable hR.aemeasurable).2
      (hmem k)).const_mul _
  have hmean : ∀ k : {k // k ≠ i}, ∫ r, (c : ℂ) * r k ∂μ.map R = 0 := fun k ↦ by
    rw [integral_const_mul, integral_map hR.aemeasurable (hcoord k).aestronglyMeasurable]
    change (c : ℂ) * ∫ A, A i k ∂μ = 0
    rw [hμ.integral_eq_zero, mul_zero]
  have hc4 : ‖(c : ℂ)‖ ^ 4 = c ^ 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Even.pow_abs ⟨2, rfl⟩ c
  have hc2 : ‖(c : ℂ)‖ ^ 2 = c ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hK : ∀ k : {k // k ≠ i}, ∫ r, ‖(c : ℂ) * r k‖ ^ 4 ∂μ.map R ≤ c ^ 4 * M := fun k ↦ by
    simp_rw [norm_mul, mul_pow, hc4]
    rw [integral_const_mul, integral_map hR.aemeasurable
      ((hcoord k).norm.pow_const 4).aestronglyMeasurable]
    exact mul_le_mul_of_nonneg_left (hM k) (by positivity)
  have hv : ∀ k : {k // k ≠ i}, ∫ r, ‖(c : ℂ) * r k‖ ^ 2 ∂μ.map R = c ^ 2 := fun k ↦ by
    simp_rw [norm_mul, mul_pow, hc2]
    rw [integral_const_mul, integral_map hR.aemeasurable
      ((hcoord k).norm.pow_const 2).aestronglyMeasurable]
    change c ^ 2 * ∫ A, ‖A i k‖ ^ 2 ∂μ = c ^ 2
    rw [hμ.integral_norm_sq, hS k k.2, mul_one]
  -- the bound for a fixed Hermitian minor
  have hinner : ∀ᵐ m ∂μ.map Mn, ∫⁻ r, ENNReal.ofReal (Φ (r, m)) ∂μ.map R ≤
      ENNReal.ofReal (4 * (c ^ 4 * M) * Fintype.card n / z.im ^ 2) := by
    have hH : ∀ᵐ m ∂μ.map Mn, m.IsHermitian :=
      (ae_map_iff hMn.aemeasurable Matrix.measurableSet_isHermitian).2
        (hμ.isHermitian.mono fun A hA ↦ hA.submatrix _)
    filter_upwards [hH] with m hm
    have hcm : ((c : ℂ) • m).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, hm.eq, Complex.star_def, Complex.conj_ofReal]
    have hP1 := integral_norm_sq_sum_mul_mul_conj_sub_le hind hL4 hmean hK (G m)
    have hI1 := integrable_norm_sq_sum_mul_mul_conj_sub hind hL4 hmean (G m)
    simp_rw [hv] at hP1 hI1
    rw [← ofReal_integral_eq_lintegral_ofReal hI1 (Eventually.of_forall fun r ↦ sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (hP1.trans ?_)
    have hHS := hcm.sum_sum_normSq_greenFunction_le hz
    have hcard : (Fintype.card {k // k ≠ i} : ℝ) ≤ Fintype.card n := by
      exact_mod_cast Fintype.card_subtype_le _
    have hK0 : 0 ≤ 4 * (c ^ 4 * M) := by positivity
    calc 4 * (c ^ 4 * M) * ∑ k, ∑ l, ‖G m k l‖ ^ 2
        ≤ 4 * (c ^ 4 * M) * (Fintype.card {k // k ≠ i} / z.im ^ 2) :=
          mul_le_mul_of_nonneg_left hHS hK0
      _ ≤ 4 * (c ^ 4 * M) * (Fintype.card n / z.im ^ 2) := by gcongr
      _ = 4 * (c ^ 4 * M) * Fintype.card n / z.im ^ 2 := by ring
  calc ∫⁻ m, ∫⁻ r, ENNReal.ofReal (Φ (r, m)) ∂μ.map R ∂μ.map Mn
      ≤ ∫⁻ _m, ENNReal.ofReal (4 * (c ^ 4 * M) * Fintype.card n / z.im ^ 2) ∂μ.map Mn :=
        lintegral_mono_ae hinner
    _ = ENNReal.ofReal (4 * (c ^ 4 * M) * Fintype.card n / z.im ^ 2) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- **The quadratic form of the Schur complement formula concentrates.** For a Hermitian random
matrix `A` with independent entries, whose entries in row `i` off the diagonal have variance `1`
and fourth moment at most `M`, and for a real number `c`, the quadratic form
`Q = schurForm (c • A) z i` satisfies

`𝔼 |Q - c ^ 2 * tr G⁽ⁱ⁾| ^ 2 ≤ 4 * c ^ 4 * M * N / (im z) ^ 2`,

where `G⁽ⁱ⁾` is the resolvent of the minor of `c • A`. With `c = 1 / √N` the bound is
`4 M / (N * (im z) ^ 2)`. -/
theorem integral_norm_sq_schurForm_sub_le (hμ : HasVarianceProfile S μ) (i : n)
    (hS : ∀ k, k ≠ i → S i k = 1)
    (hint : ∀ k, Integrable (fun A : Matrix n n ℂ ↦ ‖A i k‖ ^ 4) μ) {M : ℝ}
    (hM : ∀ k, ∫ A, ‖A i k‖ ^ 4 ∂μ ≤ M) (c : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ∫ A, ‖((c : ℂ) • A).schurForm z i - (c : ℂ) ^ 2 *
        ((((c : ℂ) • A).submatrix (↑) (↑) :
          Matrix {k // k ≠ i} {k // k ≠ i} ℂ).greenFunction z).trace‖ ^ 2 ∂μ ≤
      4 * (c ^ 4 * M) * Fintype.card n / z.im ^ 2 :=
  (integral_norm_sq_schurForm_sub_le_aux hμ i hS hint hM c hz).2

/-- The quantity of `integral_norm_sq_schurForm_sub_le` is integrable. -/
theorem integrable_norm_sq_schurForm_sub (hμ : HasVarianceProfile S μ) (i : n)
    (hS : ∀ k, k ≠ i → S i k = 1)
    (hint : ∀ k, Integrable (fun A : Matrix n n ℂ ↦ ‖A i k‖ ^ 4) μ) {M : ℝ}
    (hM : ∀ k, ∫ A, ‖A i k‖ ^ 4 ∂μ ≤ M) (c : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun A : Matrix n n ℂ ↦ ‖((c : ℂ) • A).schurForm z i - (c : ℂ) ^ 2 *
        ((((c : ℂ) • A).submatrix (↑) (↑) :
          Matrix {k // k ≠ i} {k // k ≠ i} ℂ).greenFunction z).trace‖ ^ 2) μ :=
  (integral_norm_sq_schurForm_sub_le_aux hμ i hS hint hM c hz).1

/-- The quadratic form of the Schur complement formula with second moments only: integrability
and the bound on the first moment, together. -/
private theorem integral_norm_schurForm_sub_le_aux (hμ : HasVarianceProfile S μ) (i : n)
    (hS : ∀ k, k ≠ i → S i k = 1) {c : ℝ} (hc : 0 < c) (hcn : c ^ 2 * Fintype.card n ≤ 1)
    {z : ℂ} (hz : z.im ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun A : Matrix n n ℂ ↦ ‖((c : ℂ) • A).schurForm z i - (c : ℂ) ^ 2 *
        ((((c : ℂ) • A).submatrix (↑) (↑) :
          Matrix {k // k ≠ i} {k // k ≠ i} ℂ).greenFunction z).trace‖) μ ∧
    ∫ A, ‖((c : ℂ) • A).schurForm z i - (c : ℂ) ^ 2 *
        ((((c : ℂ) • A).submatrix (↑) (↑) :
          Matrix {k // k ≠ i} {k // k ≠ i} ℂ).greenFunction z).trace‖ ∂μ ≤
      |z.im|⁻¹ * (2 * (c * τ) + (2 / (c * τ) + 4) *
        (c ^ 2 * ∑ k : {k // k ≠ i}, ∫ A in {A | τ ≤ ‖A i k‖}, ‖A i k‖ ^ 2 ∂μ)) +
      c * τ * (1 + 16 * |z.im|⁻¹ ^ 2) / 2 := by
  have hP := hμ.isProbabilityMeasure
  set t : ℝ := c * τ with ht
  have ht0 : 0 < t := by positivity
  set β : ℝ := |z.im|⁻¹ with hβ
  have hβ0 : 0 ≤ β := by positivity
  -- the row, the minor, and their laws
  let R : Matrix n n ℂ → ({k // k ≠ i} → ℂ) := fun A k ↦ A i k
  let Mn : Matrix n n ℂ → Matrix {k // k ≠ i} {k // k ≠ i} ℂ := fun A ↦ A.submatrix (↑) (↑)
  have hR : Measurable R := Measurable.of_eval fun k ↦ Matrix.measurable_apply
  have hMn : Measurable Mn := Measurable.of_eval_matrix _ fun a b ↦ Matrix.measurable_apply
  let G : Matrix {k // k ≠ i} {k // k ≠ i} ℂ → Matrix {k // k ≠ i} {k // k ≠ i} ℂ :=
    fun m ↦ ((c : ℂ) • m).greenFunction z
  have hG : Measurable G := (Matrix.measurable_greenFunction z).comp
    (Measurable.of_eval_matrix _ fun a b ↦ Matrix.measurable_apply.const_mul _)
  let Φ : ({k // k ≠ i} → ℂ) × Matrix {k // k ≠ i} {k // k ≠ i} ℂ → ℝ := fun x ↦
    ‖(∑ k, ∑ l, ((c : ℂ) * x.1 k) * G x.2 k l * conj ((c : ℂ) * x.1 l)) -
      ∑ k, ((c ^ 2 : ℝ) : ℂ) * G x.2 k k‖
  have hΦ : Measurable Φ := by
    have hG' : ∀ k l, Measurable fun x : ({k // k ≠ i} → ℂ) ×
        Matrix {k // k ≠ i} {k // k ≠ i} ℂ ↦ G x.2 k l := fun k l ↦
      (hG.comp measurable_snd).eval_matrix
    have hx : ∀ k, Measurable fun x : ({k // k ≠ i} → ℂ) ×
        Matrix {k // k ≠ i} {k // k ≠ i} ℂ ↦ (c : ℂ) * x.1 k := fun k ↦
      ((measurable_pi_apply k).comp measurable_fst).const_mul _
    refine (Measurable.sub ?_ ?_).norm
    · exact Finset.measurable_fun_sum _ fun k _ ↦ Finset.measurable_fun_sum _ fun l _ ↦
        ((hx k).mul (hG' k l)).mul (Complex.continuous_conj.measurable.comp (hx l))
    · exact Finset.measurable_fun_sum _ fun k _ ↦ (hG' k k).const_mul _
  have hae : ∀ᵐ A ∂μ, ‖((c : ℂ) • A).schurForm z i - (c : ℂ) ^ 2 *
      ((((c : ℂ) • A).submatrix (↑) (↑) :
        Matrix {k // k ≠ i} {k // k ≠ i} ℂ).greenFunction z).trace‖ = Φ (R A, Mn A) := by
    filter_upwards [hμ.isHermitian] with A hA
    have e1 : ((c : ℂ) • A).schurForm z i = ∑ k : {k // k ≠ i}, ∑ l : {k // k ≠ i},
        ((c : ℂ) * A i k) * G (Mn A) k l * conj ((c : ℂ) * A i l) := by
      rw [Matrix.schurForm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hconj : conj (A i l) = A l i := hA.apply l i
      rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul,
        Complex.conj_ofReal, hconj]
      rfl
    have e2 : (c : ℂ) ^ 2 * ((((c : ℂ) • A).submatrix (↑) (↑) :
        Matrix {k // k ≠ i} {k // k ≠ i} ℂ).greenFunction z).trace =
        ∑ k : {k // k ≠ i}, ((c ^ 2 : ℝ) : ℂ) * G (Mn A) k k := by
      rw [Matrix.trace, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.diag_apply]
      push_cast
      rfl
    rw [e1, e2]
  -- the large entries of the row, under the law of the row
  have hcoord : ∀ k : {k // k ≠ i}, Measurable fun r : {k // k ≠ i} → ℂ ↦ r k := fun k ↦
    measurable_pi_apply k
  have hc2 : ‖(c : ℂ)‖ ^ 2 = c ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hℓ : ∑ k : {k // k ≠ i}, ∫ r in {r : {k // k ≠ i} → ℂ | t ≤ ‖(c : ℂ) * r k‖},
      ‖(c : ℂ) * r k‖ ^ 2 ∂μ.map R =
      c ^ 2 * ∑ k : {k // k ≠ i}, ∫ A in {A | τ ≤ ‖A i k‖}, ‖A i k‖ ^ 2 ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hset : MeasurableSet {r : {k // k ≠ i} → ℂ | t ≤ ‖(c : ℂ) * r k‖} :=
      measurableSet_le measurable_const ((hcoord k).const_mul _).norm
    rw [setIntegral_map hset
      (((hcoord k).const_mul _).norm.pow_const 2).aestronglyMeasurable hR.aemeasurable]
    have hpre : R ⁻¹' {r : {k // k ≠ i} → ℂ | t ≤ ‖(c : ℂ) * r k‖} = {A | τ ≤ ‖A i k‖} := by
      ext A
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, R]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, ht, mul_le_mul_iff_right₀ hc]
    rw [hpre, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun A ↦ ?_)
    simp only [R]
    rw [norm_mul, mul_pow, hc2]
  set Lam : ℝ := ∑ k : {k // k ≠ i}, ∫ A in {A | τ ≤ ‖A i k‖}, ‖A i k‖ ^ 2 ∂μ with hLam
  have hLam0 : 0 ≤ Lam := Finset.sum_nonneg fun k _ ↦
    integral_nonneg fun A ↦ by positivity
  set bound : ℝ := β * (2 * t + (2 / t + 4) * (c ^ 2 * Lam)) + t * (1 + 16 * β ^ 2) / 2
    with hbound
  have hb0 : 0 ≤ bound := by positivity
  have hmeasΦ : Measurable fun A ↦ Φ (R A, Mn A) := hΦ.comp (hR.prodMk hMn)
  suffices hlin : ∫⁻ A, ENNReal.ofReal (Φ (R A, Mn A)) ∂μ ≤ ENNReal.ofReal bound by
    have hΦint : Integrable (fun A ↦ Φ (R A, Mn A)) μ :=
      ⟨hmeasΦ.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun A ↦ norm_nonneg _)).2
          (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
    refine ⟨hΦint.congr (hae.mono fun A hA ↦ hA.symm), ?_⟩
    rw [integral_congr_ae hae, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun A ↦ norm_nonneg _) hmeasΦ.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hb0 hlin
  -- the row and the minor are independent: Tonelli
  have hprod : μ.map (fun A ↦ (R A, Mn A)) = (μ.map R).prod (μ.map Mn) :=
    (indepFun_iff_map_prod_eq_prod_map_map hR.aemeasurable hMn.aemeasurable).1
      (hμ.indepFun_row_submatrix i)
  have hΦE : Measurable fun x ↦ ENNReal.ofReal (Φ x) := hΦ.ennreal_ofReal
  have h1 : ∫⁻ A, ENNReal.ofReal (Φ (R A, Mn A)) ∂μ =
      ∫⁻ m, ∫⁻ r, ENNReal.ofReal (Φ (r, m)) ∂μ.map R ∂μ.map Mn := by
    rw [← lintegral_map hΦE (hR.prodMk hMn), hprod, lintegral_prod_symm _ hΦE.aemeasurable]
  rw [h1]
  have hind : iIndepFun (fun (k : {k // k ≠ i}) (r : {k // k ≠ i} → ℂ) ↦ (c : ℂ) * r k)
      (μ.map R) :=
    (iIndepFun.map (g := R) (f := fun (k : {k // k ≠ i}) (r : {k // k ≠ i} → ℂ) ↦ r k)
      (hμ.iIndepFun_apply_of_ne i) hR.aemeasurable hcoord).comp
      (fun _ x ↦ (c : ℂ) * x) fun _ ↦ measurable_const_mul _
  have hL2 : ∀ k : {k // k ≠ i}, MemLp (fun r : {k // k ≠ i} → ℂ ↦ (c : ℂ) * r k) 2
      (μ.map R) := fun k ↦
    ((memLp_map_measure_iff (hcoord k).aestronglyMeasurable hR.aemeasurable).2
      (hμ.memLp i k)).const_mul _
  have hmean : ∀ k : {k // k ≠ i}, ∫ r, (c : ℂ) * r k ∂μ.map R = 0 := fun k ↦ by
    rw [integral_const_mul, integral_map hR.aemeasurable (hcoord k).aestronglyMeasurable]
    change (c : ℂ) * ∫ A, A i k ∂μ = 0
    rw [hμ.integral_eq_zero, mul_zero]
  have hv : ∀ k : {k // k ≠ i}, ∫ r, ‖(c : ℂ) * r k‖ ^ 2 ∂μ.map R = c ^ 2 := fun k ↦ by
    simp_rw [norm_mul, mul_pow, hc2]
    rw [integral_const_mul, integral_map hR.aemeasurable
      ((hcoord k).norm.pow_const 2).aestronglyMeasurable]
    change c ^ 2 * ∫ A, ‖A i k‖ ^ 2 ∂μ = c ^ 2
    rw [hμ.integral_norm_sq, hS k k.2, mul_one]
  have hcard : (Fintype.card {k // k ≠ i} : ℝ) ≤ Fintype.card n := by
    exact_mod_cast Fintype.card_subtype_le _
  have hcv : (Fintype.card {k // k ≠ i} : ℝ) * c ^ 2 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hcard (sq_nonneg c)
    linarith
  -- the bound for a fixed Hermitian minor
  have hinner : ∀ᵐ m ∂μ.map Mn, ∫⁻ r, ENNReal.ofReal (Φ (r, m)) ∂μ.map R ≤
      ENNReal.ofReal bound := by
    have hH : ∀ᵐ m ∂μ.map Mn, m.IsHermitian :=
      (ae_map_iff hMn.aemeasurable Matrix.measurableSet_isHermitian).2
        (hμ.isHermitian.mono fun A hA ↦ hA.submatrix _)
    filter_upwards [hH] with m hm
    have hcm : ((c : ℂ) • m).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, hm.eq, Complex.star_def, Complex.conj_ofReal]
    have hBil : ∀ a b : {k // k ≠ i} → ℂ, ‖∑ k, ∑ l, a k * G m k l * conj (b l)‖ ≤
        β * (√(∑ k, ‖a k‖ ^ 2) * √(∑ l, ‖b l‖ ^ 2)) := fun a b ↦ by
      have h := hcm.norm_sum_sum_mul_greenFunction_mul_le hz a fun l ↦ conj (b l)
      simpa only [RCLike.norm_conj] using h
    have hHS := hcm.sum_sum_normSq_greenFunction_le hz
    have hI1 := integrable_norm_sum_mul_mul_conj_sub hL2 (fun k l ↦ G m k l)
      (∑ k, ((c ^ 2 : ℝ) : ℂ) * G m k k)
    have hP1 := integral_norm_sum_mul_mul_conj_sub_le hind
      (fun k ↦ (hcoord k).const_mul _) hL2 hmean (sq_nonneg c) hv (fun k l ↦ G m k l) hβ0 ht0
      hBil (fun k ↦ hcm.norm_greenFunction_apply_le hz k k) hHS
    rw [hℓ] at hP1
    rw [← ofReal_integral_eq_lintegral_ofReal hI1 (Eventually.of_forall fun r ↦ norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (hP1.trans ?_)
    have hD : c ^ 2 * (Fintype.card {k // k ≠ i} / z.im ^ 2) ≤ β ^ 2 := by
      rw [hβ, inv_pow, sq_abs, ← mul_div_assoc, div_eq_mul_inv]
      have hz2 : 0 ≤ (z.im ^ 2)⁻¹ := by positivity
      have := mul_le_mul_of_nonneg_right hcv hz2
      linarith
    have h2 : 2 * t * ((Fintype.card {k // k ≠ i} : ℝ) * c ^ 2) ≤ 2 * t :=
      mul_le_of_le_one_right (by positivity) hcv
    have h3 : t * (1 + 16 * c ^ 2 * (Fintype.card {k // k ≠ i} / z.im ^ 2)) / 2 ≤
        t * (1 + 16 * β ^ 2) / 2 := by
      have := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 8 * t)
      linarith
    have h4 : β * (2 * t * ((Fintype.card {k // k ≠ i} : ℝ) * c ^ 2) +
        (2 / t + 4) * (c ^ 2 * Lam)) ≤ β * (2 * t + (2 / t + 4) * (c ^ 2 * Lam)) :=
      mul_le_mul_of_nonneg_left (by linarith) hβ0
    rw [hbound]
    linarith
  calc ∫⁻ m, ∫⁻ r, ENNReal.ofReal (Φ (r, m)) ∂μ.map R ∂μ.map Mn
      ≤ ∫⁻ _m, ENNReal.ofReal bound ∂μ.map Mn := lintegral_mono_ae hinner
    _ = ENNReal.ofReal bound := by rw [lintegral_const, measure_univ, mul_one]

/-- **The quadratic form of the Schur complement formula, without fourth moments.** For a
Hermitian random matrix `A` with independent entries, whose entries in row `i` off the diagonal
have variance `1`, a real number `c > 0` with `c ^ 2 * N ≤ 1` and a level `τ > 0`, the quadratic
form `Q = schurForm (c • A) z i` satisfies

`𝔼 |Q - c ^ 2 * tr G⁽ⁱ⁾| ≤
  (2 c τ + (2 / (c τ) + 4) * c ^ 2 * L) / |im z| + c τ * (1 + 16 / (im z) ^ 2) / 2`,

where `L = ∑ k ≠ i, 𝔼 [|A i k| ^ 2 ; |A i k| ≥ τ]`. With `c = 1 / √N` and `τ = η √N` the level
`c τ` is `η`, and `c ^ 2 * L` is the part of the Lindeberg sum that belongs to row `i`. -/
theorem integral_norm_schurForm_sub_le (hμ : HasVarianceProfile S μ) (i : n)
    (hS : ∀ k, k ≠ i → S i k = 1) {c : ℝ} (hc : 0 < c) (hcn : c ^ 2 * Fintype.card n ≤ 1)
    {z : ℂ} (hz : z.im ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    ∫ A, ‖((c : ℂ) • A).schurForm z i - (c : ℂ) ^ 2 *
        ((((c : ℂ) • A).submatrix (↑) (↑) :
          Matrix {k // k ≠ i} {k // k ≠ i} ℂ).greenFunction z).trace‖ ∂μ ≤
      |z.im|⁻¹ * (2 * (c * τ) + (2 / (c * τ) + 4) *
        (c ^ 2 * ∑ k : {k // k ≠ i}, ∫ A in {A | τ ≤ ‖A i k‖}, ‖A i k‖ ^ 2 ∂μ)) +
      c * τ * (1 + 16 * |z.im|⁻¹ ^ 2) / 2 :=
  (integral_norm_schurForm_sub_le_aux hμ i hS hc hcn hz hτ).2

/-- The quantity of `integral_norm_schurForm_sub_le` is integrable. -/
theorem integrable_norm_schurForm_sub (hμ : HasVarianceProfile S μ) (i : n)
    (hS : ∀ k, k ≠ i → S i k = 1) {c : ℝ} (hc : 0 < c) (hcn : c ^ 2 * Fintype.card n ≤ 1)
    {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun A : Matrix n n ℂ ↦ ‖((c : ℂ) • A).schurForm z i - (c : ℂ) ^ 2 *
        ((((c : ℂ) • A).submatrix (↑) (↑) :
          Matrix {k // k ≠ i} {k // k ≠ i} ℂ).greenFunction z).trace‖) μ :=
  (integral_norm_schurForm_sub_le_aux hμ i hS hc hcn hz one_pos).1

end Row

/-- The Stieltjes transform of the spectral measure is integrable, for a finite measure carried
by Hermitian matrices. -/
theorem integrable_resolventTransform_realSpectralMeasure {n : Type*} [Fintype n]
    [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜] {μ : Measure (Matrix n n 𝕜)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ A ∂μ, A.IsHermitian) (c : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable
      (fun A : Matrix n n 𝕜 ↦ resolventTransform ((c : 𝕜) • A).realSpectralMeasure z) μ := by
  refine Integrable.mono' (integrable_const |z.im|⁻¹)
    (aestronglyMeasurable_resolventTransform_realSpectralMeasure hμ c hz) ?_
  filter_upwards [hμ] with A hA
  exact (hA.smul_ofReal c).norm_resolventTransform_realSpectralMeasure_le hz

/-- **The self-consistent equation, for one matrix.** For a Hermitian matrix `A` of size `N ≥ 1`
and `η = im z > 0`, with `c = 1 / √N`, `s` the Stieltjes transform of the spectral measure of
`c • A` and `m` that of the semicircle distribution,

`|s - m| ≤ (N η ^ 2)⁻¹ * ∑ i, (|Q i - c ^ 2 * tr G⁽ⁱ⁾| + (N η)⁻¹ + c * |A i i|)`,

where `Q i` is the quadratic form of the Schur complement formula for row `i`. There is no
probability in this statement. -/
theorem norm_resolventTransform_sub_le_sum {N : ℕ} (hN : N ≠ 0)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).realSpectralMeasure z -
        resolventTransform (semicircle 0 1) z‖ ≤
      ((N : ℝ) * z.im ^ 2)⁻¹ * ∑ i, (‖((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).schurForm z i -
        (((√(N : ℝ))⁻¹ : ℝ) : ℂ) ^ 2 * (((((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).submatrix (↑) (↑) :
          Matrix {k // k ≠ i} {k // k ≠ i} ℂ).greenFunction z).trace)‖ +
        ((N : ℝ) * z.im)⁻¹ + (√(N : ℝ))⁻¹ * ‖A i i‖) := by
  have : NeZero N := ⟨hN⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  set r := √(N : ℝ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hNpos
  have hr2 : r ^ 2 = N := Real.sq_sqrt hNpos.le
  set c : ℝ := r⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 hr0
  have hc2 : c ^ 2 = (N : ℝ)⁻¹ := by rw [hc, inv_pow, hr2]
  have hc2C : (c : ℂ) ^ 2 = (N : ℂ)⁻¹ := by
    rw [← Complex.ofReal_pow, hc2, Complex.ofReal_inv, Complex.ofReal_natCast]
  let X : Fin N → Matrix (Fin N) (Fin N) ℂ → ℝ := fun i A ↦
    ‖((c : ℂ) • A).schurForm z i - (c : ℂ) ^ 2 * ((((c : ℂ) • A).submatrix (↑) (↑) :
      Matrix {k // k ≠ i} {k // k ≠ i} ℂ).greenFunction z).trace‖
  change ‖resolventTransform ((c : ℂ) • A).realSpectralMeasure z -
      resolventTransform (semicircle 0 1) z‖ ≤
      (N * z.im ^ 2)⁻¹ * ∑ i, (X i A + (N * z.im)⁻¹ + c * ‖A i i‖)
  have hH : ((c : ℂ) • A).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]
  have hs : resolventTransform ((c : ℂ) • A).realSpectralMeasure z =
      (N : ℂ)⁻¹ * (((c : ℂ) • A).greenFunction z).trace := by
    rw [hH.resolventTransform_realSpectralMeasure_eq_trace_greenFunction hz.ne',
      Fintype.card_fin]
  have hsim : 0 ≤ ((N : ℂ)⁻¹ * (((c : ℂ) • A).greenFunction z).trace).im := by
    rw [← hs]
    have := hH.isProbabilityMeasure_realSpectralMeasure
    exact im_resolventTransform_nonneg _ hz
  have hstab := norm_sub_resolventTransform_semicircle_le hz hsim
  have hid := hH.trace_greenFunction_sq_add hz.ne'
  simp only [Fintype.card_fin] at hid
  rw [hs]
  refine hstab.trans ?_
  rw [hid, norm_neg, norm_mul, norm_inv, Complex.norm_natCast]
  -- each term of the sum
  have hterm : ∀ i, ‖(((c : ℂ) • A).schurForm z i -
      (N : ℂ)⁻¹ * (((c : ℂ) • A).greenFunction z).trace - ((c : ℂ) • A) i i) *
      ((c : ℂ) • A).greenFunction z i i‖ ≤
      (X i A + (N * z.im)⁻¹ + c * ‖A i i‖) * z.im⁻¹ := fun i ↦ by
    rw [norm_mul]
    have hG := hH.norm_greenFunction_apply_le hz.ne' i i
    rw [abs_of_pos hz] at hG
    refine mul_le_mul ?_ hG (norm_nonneg _) (by positivity)
    have htr := hH.norm_trace_greenFunction_sub_trace_submatrix_le hz.ne' i
    rw [abs_of_pos hz] at htr
    have hsplit : ((c : ℂ) • A).schurForm z i -
        (N : ℂ)⁻¹ * (((c : ℂ) • A).greenFunction z).trace - ((c : ℂ) • A) i i =
        (((c : ℂ) • A).schurForm z i - (c : ℂ) ^ 2 * ((((c : ℂ) • A).submatrix (↑) (↑) :
          Matrix {k // k ≠ i} {k // k ≠ i} ℂ).greenFunction z).trace) -
        (N : ℂ)⁻¹ * ((((c : ℂ) • A).greenFunction z).trace -
          ((((c : ℂ) • A).submatrix (↑) (↑) :
            Matrix {k // k ≠ i} {k // k ≠ i} ℂ).greenFunction z).trace) -
        ((c : ℂ) • A) i i := by
      rw [hc2C]
      ring
    rw [hsplit]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl ?_))
      ?_)
    · rw [norm_mul, norm_inv, Complex.norm_natCast, mul_inv]
      exact mul_le_mul_of_nonneg_left htr (by positivity)
    · rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hc0.le]
  calc (N : ℝ)⁻¹ * ‖∑ i, (((c : ℂ) • A).schurForm z i -
        (N : ℂ)⁻¹ * (((c : ℂ) • A).greenFunction z).trace - ((c : ℂ) • A) i i) *
        ((c : ℂ) • A).greenFunction z i i‖ / z.im
      ≤ (N : ℝ)⁻¹ * (∑ i, (X i A + (N * z.im)⁻¹ + c * ‖A i i‖) * z.im⁻¹) / z.im := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)
    _ = (N * z.im ^ 2)⁻¹ * ∑ i, (X i A + (N * z.im)⁻¹ + c * ‖A i i‖) := by
        rw [← Finset.sum_mul]
        generalize (∑ i, (X i A + (N * z.im)⁻¹ + c * ‖A i i‖)) = T
        field_simp

/-- The bound on `𝔼 |s (z) - m (z)|` for one size, for complex matrices. This is the heart of
the proof; `integral_norm_resolventTransform_sub_le` is the same statement for real or complex
matrices. -/
private theorem integral_norm_resolventTransform_sub_le_aux {N : ℕ} (hN : N ≠ 0)
    {μ : Measure (Matrix (Fin N) (Fin N) ℂ)} (hμ : IsWigner μ)
    (hint : ∀ i j, Integrable (fun A : Matrix (Fin N) (Fin N) ℂ ↦ ‖A i j‖ ^ 4) μ) {M : ℝ}
    (hM : ∀ i j, ∫ A, ‖A i j‖ ^ 4 ∂μ ≤ M) {z : ℂ} (hz : 0 < z.im) :
    ∫ A, ‖resolventTransform ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).realSpectralMeasure z -
        resolventTransform (semicircle 0 1) z‖ ∂μ ≤
      ((1 + 4 * M / z.im ^ 2) / 2 + 1 / z.im + 1 + M) / z.im ^ 2 / √(N : ℝ) := by
  obtain ⟨S, hS, hS1⟩ := hμ
  have hP := hS.isProbabilityMeasure
  have : NeZero N := ⟨hN⟩
  have i₀ : Fin N := 0
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hM0 : 0 ≤ M := (integral_nonneg fun A ↦ by positivity).trans (hM i₀ i₀)
  set r := √(N : ℝ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hNpos
  have hr2 : r ^ 2 = N := Real.sq_sqrt hNpos.le
  set c : ℝ := r⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 hr0
  have hc2 : c ^ 2 = (N : ℝ)⁻¹ := by rw [hc, inv_pow, hr2]
  have hc4 : c ^ 4 = (N : ℝ)⁻¹ ^ 2 := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2]
  have hc2C : (c : ℂ) ^ 2 = (N : ℂ)⁻¹ := by
    rw [← Complex.ofReal_pow, hc2, Complex.ofReal_inv, Complex.ofReal_natCast]
  -- the fluctuation of the quadratic form in row `i`
  let X : Fin N → Matrix (Fin N) (Fin N) ℂ → ℝ := fun i A ↦
    ‖((c : ℂ) • A).schurForm z i - (c : ℂ) ^ 2 * ((((c : ℂ) • A).submatrix (↑) (↑) :
      Matrix {k // k ≠ i} {k // k ≠ i} ℂ).greenFunction z).trace‖
  have hX2int : ∀ i, Integrable (fun A ↦ X i A ^ 2) μ := fun i ↦
    integrable_norm_sq_schurForm_sub hS i (fun k hk ↦ hS1 i k (Ne.symm hk)) (hint i) (hM i) c
      hz.ne'
  have hX2 : ∀ i, ∫ A, X i A ^ 2 ∂μ ≤ 4 * M / (N * z.im ^ 2) := fun i ↦ by
    have h := integral_norm_sq_schurForm_sub_le hS i (fun k hk ↦ hS1 i k (Ne.symm hk)) (hint i)
      (hM i) c hz.ne'
    refine h.trans (le_of_eq ?_)
    rw [Fintype.card_fin, hc4]
    field_simp
  have hXm : ∀ i, AEStronglyMeasurable (X i) μ := fun i ↦ by
    refine (Real.continuous_sqrt.comp_aestronglyMeasurable
      (hX2int i).aestronglyMeasurable).congr (Eventually.of_forall fun A ↦ ?_)
    exact Real.sqrt_sq (norm_nonneg _)
  have hX0 : ∀ i A, 0 ≤ X i A := fun i A ↦ norm_nonneg _
  have hXint : ∀ i, Integrable (X i) μ := fun i ↦ by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add (hX2int i)) (hXm i)
      (Eventually.of_forall fun A ↦ ?_)
    rw [Real.norm_of_nonneg (hX0 i A)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (X i A - 1)]
  have hX1 : ∀ i, ∫ A, X i A ∂μ ≤ (1 + 4 * M / z.im ^ 2) / (2 * r) := fun i ↦ by
    have hle : ∀ A, X i A ≤ (r⁻¹ + r * X i A ^ 2) / 2 := fun A ↦ by
      rw [le_div_iff₀ two_pos]
      have h0 : 0 ≤ (r * X i A - 1) ^ 2 / r := div_nonneg (sq_nonneg _) hr0.le
      have h1 : (r * X i A - 1) ^ 2 / r = r⁻¹ + r * X i A ^ 2 - X i A * 2 := by
        field_simp
        ring
      linarith
    calc ∫ A, X i A ∂μ ≤ ∫ A, (r⁻¹ + r * X i A ^ 2) / 2 ∂μ :=
          integral_mono (hXint i)
            (((integrable_const _).add ((hX2int i).const_mul _)).div_const 2) hle
      _ = (r⁻¹ + r * ∫ A, X i A ^ 2 ∂μ) / 2 := by
          rw [integral_div, integral_add (integrable_const _) ((hX2int i).const_mul _),
            integral_const, integral_const_mul, probReal_univ, one_smul]
      _ ≤ (r⁻¹ + r * (4 * M / (N * z.im ^ 2))) / 2 := by
          gcongr
          exact hX2 i
      _ = (1 + 4 * M / z.im ^ 2) / (2 * r) := by
          rw [← hr2]
          field_simp
  -- the diagonal entries
  have hdiag : ∀ i, ∫ A : Matrix (Fin N) (Fin N) ℂ, ‖A i i‖ ∂μ ≤ 1 + M := fun i ↦ by
    calc ∫ A : Matrix (Fin N) (Fin N) ℂ, ‖A i i‖ ∂μ ≤ ∫ A, (1 + ‖A i i‖ ^ 4) ∂μ := by
          refine integral_mono (hS.integrable_apply i i).norm
            ((integrable_const _).add (hint i i)) fun A ↦ ?_
          change ‖A i i‖ ≤ 1 + ‖A i i‖ ^ 4
          nlinarith [sq_nonneg (‖A i i‖ ^ 2 - 1 / 2), sq_nonneg (‖A i i‖ - 1 / 2)]
      _ = 1 + ∫ A, ‖A i i‖ ^ 4 ∂μ := by
          rw [integral_add (integrable_const _) (hint i i), integral_const, probReal_univ,
            one_smul]
      _ ≤ 1 + M := by linarith [hM i i]
  -- the pointwise bound, for a Hermitian matrix
  have hpt : ∀ᵐ A ∂μ, ‖resolventTransform ((c : ℂ) • A).realSpectralMeasure z -
      resolventTransform (semicircle 0 1) z‖ ≤
      (N * z.im ^ 2)⁻¹ * ∑ i, (X i A + (N * z.im)⁻¹ + c * ‖A i i‖) := by
    filter_upwards [hS.isHermitian] with A hA
    exact norm_resolventTransform_sub_le_sum hN hA hz
  -- integrate
  have hI1 : ∀ i, Integrable (fun A : Matrix (Fin N) (Fin N) ℂ ↦ X i A + (N * z.im)⁻¹) μ :=
    fun i ↦ (hXint i).add (integrable_const _)
  have hI2 : ∀ i, Integrable (fun A : Matrix (Fin N) (Fin N) ℂ ↦ c * ‖A i i‖) μ := fun i ↦
    (hS.integrable_apply i i).norm.const_mul c
  have hI : ∀ i, Integrable (fun A : Matrix (Fin N) (Fin N) ℂ ↦
      X i A + (N * z.im)⁻¹ + c * ‖A i i‖) μ := fun i ↦ (hI1 i).add (hI2 i)
  have hgint : Integrable (fun A : Matrix (Fin N) (Fin N) ℂ ↦
      (N * z.im ^ 2)⁻¹ * ∑ i, (X i A + (N * z.im)⁻¹ + c * ‖A i i‖)) μ :=
    (integrable_finsetSum _ fun i _ ↦ hI i).const_mul _
  have hterm_le : ∀ i, ∫ A, (X i A + (N * z.im)⁻¹ + c * ‖A i i‖) ∂μ ≤
      ((1 + 4 * M / z.im ^ 2) / 2 + 1 / z.im + 1 + M) / r := fun i ↦ by
    rw [integral_add (hI1 i) (hI2 i), integral_add (hXint i) (integrable_const _),
      integral_const, integral_const_mul, probReal_univ, one_smul]
    have h1 := hX1 i
    have h2 : (N * z.im)⁻¹ ≤ 1 / z.im / r := by
      rw [← hr2, mul_inv, one_div, div_eq_mul_inv, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hz.le)
      rw [← inv_pow]
      have hr1 : r⁻¹ ≤ 1 ∨ 1 ≤ r⁻¹ := le_total _ _
      have hrN : (1 : ℝ) ≤ r := by
        rw [hr, Real.one_le_sqrt]
        exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
      have hinv : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hrN
      nlinarith [inv_pos.2 hr0]
    have h3 : c * ∫ A : Matrix (Fin N) (Fin N) ℂ, ‖A i i‖ ∂μ ≤ (1 + M) / r := by
      rw [hc, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hdiag i) (inv_nonneg.2 hr0.le)
    have h4 : (1 + 4 * M / z.im ^ 2) / (2 * r) = (1 + 4 * M / z.im ^ 2) / 2 / r := by
      rw [div_div]
    rw [h4] at h1
    have h5 : ((1 + 4 * M / z.im ^ 2) / 2 + 1 / z.im + 1 + M) / r =
        (1 + 4 * M / z.im ^ 2) / 2 / r + 1 / z.im / r + (1 + M) / r := by ring
    rw [h5]
    linarith
  calc ∫ A, ‖resolventTransform ((c : ℂ) • A).realSpectralMeasure z -
        resolventTransform (semicircle 0 1) z‖ ∂μ
      ≤ ∫ A, (N * z.im ^ 2)⁻¹ * ∑ i, (X i A + (N * z.im)⁻¹ + c * ‖A i i‖) ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun A ↦ norm_nonneg _) hgint hpt
    _ = (N * z.im ^ 2)⁻¹ * ∑ i, ∫ A, (X i A + (N * z.im)⁻¹ + c * ‖A i i‖) ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hI i]
    _ ≤ (N * z.im ^ 2)⁻¹ * ∑ _i : Fin N,
          ((1 + 4 * M / z.im ^ 2) / 2 + 1 / z.im + 1 + M) / r := by
        gcongr with i
        exact hterm_le i
    _ = ((1 + 4 * M / z.im ^ 2) / 2 + 1 / z.im + 1 + M) / z.im ^ 2 / r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- **The bound on `𝔼 |s (z) - m (z)|` for one size**, for `z` in the upper half plane, with its
constant: for a real symmetric or complex Hermitian Wigner matrix of size `N ≥ 1` whose entries
have fourth moments at most `M`, and `η = im z > 0`,

`𝔼 |s (z) - m (z)| ≤ ((1 + 4 M / η ^ 2) / 2 + 1 / η + 1 + M) / η ^ 2 / √N`.

The real case is reduced to the complex case by `RCLike.toComplex`. -/
theorem integral_norm_resolventTransform_sub_le {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} (hN : N ≠ 0)
    {μ : Measure (Matrix (Fin N) (Fin N) 𝕜)} (hμ : IsWigner μ)
    (hint : ∀ i j, Integrable (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ ‖A i j‖ ^ 4) μ) {M : ℝ}
    (hM : ∀ i j, ∫ A, ‖A i j‖ ^ 4 ∂μ ≤ M) {z : ℂ} (hz : 0 < z.im) :
    ∫ A, ‖resolventTransform ((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • A).realSpectralMeasure z -
        resolventTransform (semicircle 0 1) z‖ ∂μ ≤
      ((1 + 4 * M / z.im ^ 2) / 2 + 1 / z.im + 1 + M) / z.im ^ 2 / √(N : ℝ) := by
  have hΦ : Measurable fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ A.map RCLike.toComplex :=
    Matrix.measurable_map_toComplex
  have hν : IsWigner (μ.map fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ A.map RCLike.toComplex) := by
    obtain ⟨S, hS, h1⟩ := hμ
    exact ⟨S, hS.map_toComplex, h1⟩
  obtain ⟨S, hS, -⟩ := hμ
  have h4 : ∀ i j, Measurable fun B : Matrix (Fin N) (Fin N) ℂ ↦ ‖B i j‖ ^ 4 := fun i j ↦
    Matrix.measurable_apply.norm.pow_const 4
  have hint' : ∀ i j, Integrable (fun B : Matrix (Fin N) (Fin N) ℂ ↦ ‖B i j‖ ^ 4)
      (μ.map fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ A.map RCLike.toComplex) := fun i j ↦ by
    rw [integrable_map_measure (h4 i j).aestronglyMeasurable hΦ.aemeasurable]
    simpa only [Function.comp_def, Matrix.map_apply, RCLike.norm_toComplex] using hint i j
  have hM' : ∀ i j, ∫ B : Matrix (Fin N) (Fin N) ℂ, ‖B i j‖ ^ 4
      ∂(μ.map fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ A.map RCLike.toComplex) ≤ M := fun i j ↦ by
    rw [integral_map hΦ.aemeasurable (h4 i j).aestronglyMeasurable]
    simpa only [Matrix.map_apply, RCLike.norm_toComplex] using hM i j
  have key := integral_norm_resolventTransform_sub_le_aux hN hν hint' hM' hz
  obtain ⟨S', hS', -⟩ := hν
  have hm : AEStronglyMeasurable (fun B : Matrix (Fin N) (Fin N) ℂ ↦
      ‖resolventTransform ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • B).realSpectralMeasure z -
        resolventTransform (semicircle 0 1) z‖)
      (μ.map fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ A.map RCLike.toComplex) :=
    ((aestronglyMeasurable_resolventTransform_realSpectralMeasure hS'.isHermitian
      (√(N : ℝ))⁻¹ hz.ne').sub aestronglyMeasurable_const).norm
  rw [integral_map hΦ.aemeasurable hm] at key
  refine (le_of_eq (integral_congr_ae ?_)).trans key
  filter_upwards [hS.isHermitian] with A hA
  rw [← Matrix.map_toComplex_smul_ofReal,
    (hA.smul_ofReal _).realSpectralMeasure_map_toComplex]

/-- **The Stieltjes transform of a Wigner matrix converges in mean to that of the semicircle
distribution, with a rate.** For real symmetric or complex Hermitian Wigner matrices `A` of size
`N` whose entries have fourth moments at most `M`, and `z` off the real axis, there is a constant
`C` such that

`𝔼 |s (z) - m (z)| ≤ C / √N`,

where `s` is the Stieltjes transform of the spectral measure of `A / √N` and `m` that of the
semicircle distribution. -/
theorem exists_integral_norm_resolventTransform_sub_le {𝕜 : Type*} [RCLike 𝕜]
    {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜)} {M : ℝ} (hμ : ∀ N, IsWigner (μ N))
    (hint : ∀ N i j, Integrable (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ ‖A i j‖ ^ 4) (μ N))
    (hM : ∀ N i j, ∫ A, ‖A i j‖ ^ 4 ∂μ N ≤ M) {z : ℂ} (hz : z.im ≠ 0) :
    ∃ C : ℝ, ∀ N : ℕ, N ≠ 0 →
      ∫ A, ‖resolventTransform ((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • A).realSpectralMeasure z -
        resolventTransform (semicircle 0 1) z‖ ∂μ N ≤ C / √(N : ℝ) := by
  have key : ∀ w : ℂ, 0 < w.im → ∃ C : ℝ, ∀ N : ℕ, N ≠ 0 →
      ∫ A, ‖resolventTransform ((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • A).realSpectralMeasure w -
        resolventTransform (semicircle 0 1) w‖ ∂μ N ≤ C / √(N : ℝ) := fun w hw ↦
    ⟨_, fun N hN ↦ integral_norm_resolventTransform_sub_le hN (hμ N) (hint N) (hM N) hw⟩
  rcases lt_or_gt_of_ne hz with h | h
  · obtain ⟨C, hC⟩ := key (conj z) (by simpa using h)
    refine ⟨C, fun N hN ↦ ?_⟩
    have heq : ∀ ν : Measure ℝ, ‖resolventTransform ν z - resolventTransform (semicircle 0 1) z‖ =
        ‖resolventTransform ν (conj z) - resolventTransform (semicircle 0 1) (conj z)‖ :=
      fun ν ↦ by
        rw [resolventTransform_conj, resolventTransform_conj, ← map_sub, RCLike.norm_conj]
    simp_rw [heq]
    exact hC N hN
  · exact key z h

/-! ### Without fourth moments -/

/-- The bound on `𝔼 |s (z) - m (z)|` for one size without fourth moments, for complex
matrices. -/
private theorem integral_norm_resolventTransform_sub_le_of_truncation_aux {N : ℕ} (hN : N ≠ 0)
    {μ : Measure (Matrix (Fin N) (Fin N) ℂ)} (hμ : IsWigner μ) {z : ℂ} (hz : 0 < z.im) {η : ℝ}
    (hη : 0 < η) :
    ∫ A, ‖resolventTransform ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).realSpectralMeasure z -
        resolventTransform (semicircle 0 1) z‖ ∂μ ≤
      (z.im⁻¹ * (2 * η + (2 / η + 4) * (((N : ℝ) ^ 2)⁻¹ *
          ∑ i, ∑ j, ∫ A in {A | η * √(N : ℝ) ≤ ‖A i j‖}, ‖A i j‖ ^ 2 ∂μ)) +
        η * (1 + 16 * z.im⁻¹ ^ 2) / 2 + ((N : ℝ) * z.im)⁻¹ + η +
        η⁻¹ * (((N : ℝ) ^ 2)⁻¹ *
          ∑ i, ∑ j, ∫ A in {A | η * √(N : ℝ) ≤ ‖A i j‖}, ‖A i j‖ ^ 2 ∂μ)) / z.im ^ 2 := by
  obtain ⟨S, hS, hS1⟩ := hμ
  have hP := hS.isProbabilityMeasure
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  set r := √(N : ℝ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hNpos
  have hr2 : r ^ 2 = N := Real.sq_sqrt hNpos.le
  set c : ℝ := r⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 hr0
  have hc2 : c ^ 2 = (N : ℝ)⁻¹ := by rw [hc, inv_pow, hr2]
  set τ : ℝ := η * r with hτ
  have hτ0 : 0 < τ := by positivity
  have hcτ : c * τ = η := by
    rw [hc, hτ]
    field_simp
  have hcn : c ^ 2 * Fintype.card (Fin N) ≤ 1 := by
    rw [Fintype.card_fin, hc2, inv_mul_cancel₀ hNpos.ne']
  -- the entries above the level `τ`
  set e : Fin N → Fin N → ℝ := fun i j ↦ ∫ A in {A | τ ≤ ‖A i j‖}, ‖A i j‖ ^ 2 ∂μ with he
  have he0 : ∀ i j, 0 ≤ e i j := fun i j ↦ integral_nonneg fun A ↦ by positivity
  set Lam : ℝ := ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, e i j with hLam
  -- the quadratic forms
  let X : Fin N → Matrix (Fin N) (Fin N) ℂ → ℝ := fun i A ↦
    ‖((c : ℂ) • A).schurForm z i - (c : ℂ) ^ 2 * ((((c : ℂ) • A).submatrix (↑) (↑) :
      Matrix {k // k ≠ i} {k // k ≠ i} ℂ).greenFunction z).trace‖
  have hXint : ∀ i, Integrable (X i) μ := fun i ↦
    integrable_norm_schurForm_sub hS i (fun k hk ↦ hS1 i k (Ne.symm hk)) hc0 hcn hz.ne'
  have hX1 : ∀ i, ∫ A, X i A ∂μ ≤ z.im⁻¹ * (2 * η + (2 / η + 4) *
      (c ^ 2 * ∑ k : {k // k ≠ i}, e i k)) + η * (1 + 16 * z.im⁻¹ ^ 2) / 2 := fun i ↦ by
    have h := integral_norm_schurForm_sub_le hS i (fun k hk ↦ hS1 i k (Ne.symm hk)) hc0 hcn
      hz.ne' hτ0
    rwa [hcτ, abs_of_pos hz] at h
  -- the diagonal entries
  have hdiag : ∀ i, ∫ A : Matrix (Fin N) (Fin N) ℂ, c * ‖A i i‖ ∂μ ≤
      η + η⁻¹ * (c ^ 2 * e i i) := fun i ↦ by
    have hset : MeasurableSet {A : Matrix (Fin N) (Fin N) ℂ | τ ≤ ‖A i i‖} :=
      measurableSet_le measurable_const Matrix.measurable_apply.norm
    have hind : Integrable (Set.indicator {A : Matrix (Fin N) (Fin N) ℂ | τ ≤ ‖A i i‖}
        fun A ↦ ‖A i i‖ ^ 2) μ := (hS.integrable_norm_sq_apply i i).indicator hset
    have hrhs : Integrable (fun A : Matrix (Fin N) (Fin N) ℂ ↦ η + η⁻¹ * c ^ 2 *
        Set.indicator {A : Matrix (Fin N) (Fin N) ℂ | τ ≤ ‖A i i‖} (fun A ↦ ‖A i i‖ ^ 2) A) μ :=
      (integrable_const _).add (hind.const_mul _)
    have hpt : ∀ A : Matrix (Fin N) (Fin N) ℂ, c * ‖A i i‖ ≤ η + η⁻¹ * c ^ 2 *
        Set.indicator {A : Matrix (Fin N) (Fin N) ℂ | τ ≤ ‖A i i‖} (fun A ↦ ‖A i i‖ ^ 2) A := by
      intro A
      by_cases hA : τ ≤ ‖A i i‖
      · rw [Set.indicator_of_mem (by exact hA)]
        have h1 : c * ‖A i i‖ * τ ≤ c * ‖A i i‖ * ‖A i i‖ :=
          mul_le_mul_of_nonneg_left hA (by positivity)
        have h2 : η⁻¹ * c ^ 2 * ‖A i i‖ ^ 2 = c * ‖A i i‖ * ‖A i i‖ / τ := by
          rw [← hcτ]
          field_simp
        rw [h2]
        have h3 : c * ‖A i i‖ ≤ c * ‖A i i‖ * ‖A i i‖ / τ := by
          rw [le_div_iff₀ hτ0]
          exact h1
        linarith
      · rw [Set.indicator_of_notMem (by exact hA), mul_zero, add_zero, ← hcτ]
        exact mul_le_mul_of_nonneg_left (not_le.1 hA).le hc0.le
    calc ∫ A : Matrix (Fin N) (Fin N) ℂ, c * ‖A i i‖ ∂μ
        ≤ ∫ A : Matrix (Fin N) (Fin N) ℂ, (η + η⁻¹ * c ^ 2 *
          Set.indicator {A : Matrix (Fin N) (Fin N) ℂ | τ ≤ ‖A i i‖}
            (fun A ↦ ‖A i i‖ ^ 2) A) ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun A ↦ by positivity) hrhs
            (Eventually.of_forall hpt)
      _ = η + η⁻¹ * (c ^ 2 * e i i) := by
          rw [integral_add (integrable_const _) (hind.const_mul _), integral_const,
            probReal_univ, one_smul, integral_const_mul, integral_indicator hset]
          ring
  -- integrate the bound for one matrix
  have hpt : ∀ᵐ A ∂μ, ‖resolventTransform ((c : ℂ) • A).realSpectralMeasure z -
      resolventTransform (semicircle 0 1) z‖ ≤
      (N * z.im ^ 2)⁻¹ * ∑ i, (X i A + (N * z.im)⁻¹ + c * ‖A i i‖) := by
    filter_upwards [hS.isHermitian] with A hA
    exact norm_resolventTransform_sub_le_sum hN hA hz
  have hI1 : ∀ i, Integrable (fun A : Matrix (Fin N) (Fin N) ℂ ↦ X i A + (N * z.im)⁻¹) μ :=
    fun i ↦ (hXint i).add (integrable_const _)
  have hI2 : ∀ i, Integrable (fun A : Matrix (Fin N) (Fin N) ℂ ↦ c * ‖A i i‖) μ := fun i ↦
    (hS.integrable_apply i i).norm.const_mul c
  have hI : ∀ i, Integrable (fun A : Matrix (Fin N) (Fin N) ℂ ↦
      X i A + (N * z.im)⁻¹ + c * ‖A i i‖) μ := fun i ↦ (hI1 i).add (hI2 i)
  have hgint : Integrable (fun A : Matrix (Fin N) (Fin N) ℂ ↦
      (N * z.im ^ 2)⁻¹ * ∑ i, (X i A + (N * z.im)⁻¹ + c * ‖A i i‖)) μ :=
    (integrable_finsetSum _ fun i _ ↦ hI i).const_mul _
  set K₀ : ℝ := z.im⁻¹ * (2 * η) + η * (1 + 16 * z.im⁻¹ ^ 2) / 2 + ((N : ℝ) * z.im)⁻¹ + η
    with hK₀
  have hterm_le : ∀ i, ∫ A, (X i A + (N * z.im)⁻¹ + c * ‖A i i‖) ∂μ ≤
      K₀ + z.im⁻¹ * (2 / η + 4) * (c ^ 2 * ∑ k : {k // k ≠ i}, e i k) +
        η⁻¹ * (c ^ 2 * e i i) := fun i ↦ by
    rw [integral_add (hI1 i) (hI2 i), integral_add (hXint i) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    have h1 := hX1 i
    have h2 := hdiag i
    rw [hK₀]
    linarith
  have hsplit : ∀ i, ∑ j, e i j = e i i + ∑ k : {k // k ≠ i}, e i k := fun i ↦
    Fintype.sum_eq_add_sum_subtype_ne (e i) i
  have hoff0 : ∀ i, 0 ≤ ∑ k : {k // k ≠ i}, e i k := fun i ↦
    Finset.sum_nonneg fun k _ ↦ he0 i k
  have hLamOff : ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ k : {k // k ≠ i}, e i k ≤ Lam := by
    rw [hLam]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    rw [hsplit i]
    linarith [he0 i i]
  have hLamDiag : ((N : ℝ) ^ 2)⁻¹ * ∑ i, e i i ≤ Lam := by
    rw [hLam]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    rw [hsplit i]
    linarith [hoff0 i]
  have hz2 : 0 < z.im ^ 2 := by positivity
  have hzi : 0 < z.im⁻¹ := inv_pos.2 hz
  calc ∫ A, ‖resolventTransform ((c : ℂ) • A).realSpectralMeasure z -
        resolventTransform (semicircle 0 1) z‖ ∂μ
      ≤ ∫ A, (N * z.im ^ 2)⁻¹ * ∑ i, (X i A + (N * z.im)⁻¹ + c * ‖A i i‖) ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun A ↦ norm_nonneg _) hgint hpt
    _ = (N * z.im ^ 2)⁻¹ * ∑ i, ∫ A, (X i A + (N * z.im)⁻¹ + c * ‖A i i‖) ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hI i]
    _ ≤ (N * z.im ^ 2)⁻¹ * ∑ i : Fin N, (K₀ + z.im⁻¹ * (2 / η + 4) *
          (c ^ 2 * ∑ k : {k // k ≠ i}, e i k) + η⁻¹ * (c ^ 2 * e i i)) := by
        gcongr with i
        exact hterm_le i
    _ = (K₀ + z.im⁻¹ * (2 / η + 4) * (((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ k : {k // k ≠ i}, e i k) +
          η⁻¹ * (((N : ℝ) ^ 2)⁻¹ * ∑ i, e i i)) / z.im ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum, hc2]
        field_simp
    _ ≤ (K₀ + z.im⁻¹ * (2 / η + 4) * Lam + η⁻¹ * Lam) / z.im ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hLamOff
          (by positivity : (0 : ℝ) ≤ z.im⁻¹ * (2 / η + 4))
        have h2 := mul_le_mul_of_nonneg_left hLamDiag (by positivity : (0 : ℝ) ≤ η⁻¹)
        exact div_le_div_of_nonneg_right (by linarith) hz2.le
    _ = _ := by
        rw [hK₀]
        ring


/-- **The bound on `𝔼 |s (z) - m (z)|` for one size, without fourth moments.** For a real
symmetric or complex Hermitian Wigner matrix of size `N ≥ 1`, with `ζ = im z > 0`, and for every
level `η > 0`,

`𝔼 |s (z) - m (z)| ≤
  ((2 η + (2 / η + 4) Λ) / ζ + η (1 + 16 / ζ ^ 2) / 2 + 1 / (N ζ) + η + Λ / η) / ζ ^ 2`,

where `Λ = N⁻² ∑ i j, 𝔼 [|A i j| ^ 2 ; |A i j| ≥ η √N]` is the quantity of the Lindeberg condition
at level `η`. As `N → ∞` under that condition the right side tends to a multiple of `η`, and `η`
is arbitrary.

Only second moments of the entries are used. The entries of each row are truncated at `η √N`
inside the quadratic form of the Schur complement formula
(`integral_norm_schurForm_sub_le`); the matrix itself is not truncated. -/
theorem integral_norm_resolventTransform_sub_le_of_truncation {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    (hN : N ≠ 0) {μ : Measure (Matrix (Fin N) (Fin N) 𝕜)} (hμ : IsWigner μ) {z : ℂ}
    (hz : 0 < z.im) {η : ℝ} (hη : 0 < η) :
    ∫ A, ‖resolventTransform ((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • A).realSpectralMeasure z -
        resolventTransform (semicircle 0 1) z‖ ∂μ ≤
      (z.im⁻¹ * (2 * η + (2 / η + 4) * (((N : ℝ) ^ 2)⁻¹ *
          ∑ i, ∑ j, ∫ A in {A | η * √(N : ℝ) ≤ ‖A i j‖}, ‖A i j‖ ^ 2 ∂μ)) +
        η * (1 + 16 * z.im⁻¹ ^ 2) / 2 + ((N : ℝ) * z.im)⁻¹ + η +
        η⁻¹ * (((N : ℝ) ^ 2)⁻¹ *
          ∑ i, ∑ j, ∫ A in {A | η * √(N : ℝ) ≤ ‖A i j‖}, ‖A i j‖ ^ 2 ∂μ)) / z.im ^ 2 := by
  have hΦ : Measurable fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ A.map RCLike.toComplex :=
    Matrix.measurable_map_toComplex
  have hν := hμ.map_toComplex
  have key := integral_norm_resolventTransform_sub_le_of_truncation_aux hN hν hz hη
  obtain ⟨S, hS, -⟩ := hμ
  obtain ⟨S', hS', -⟩ := hν
  have hm : AEStronglyMeasurable (fun B : Matrix (Fin N) (Fin N) ℂ ↦
      ‖resolventTransform ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • B).realSpectralMeasure z -
        resolventTransform (semicircle 0 1) z‖)
      (μ.map fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ A.map RCLike.toComplex) :=
    ((aestronglyMeasurable_resolventTransform_realSpectralMeasure hS'.isHermitian
      (√(N : ℝ))⁻¹ hz.ne').sub aestronglyMeasurable_const).norm
  have hΛ : ∀ i j : Fin N, ∫ B in {B : Matrix (Fin N) (Fin N) ℂ | η * √(N : ℝ) ≤ ‖B i j‖},
      ‖B i j‖ ^ 2 ∂(μ.map fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ A.map RCLike.toComplex) =
      ∫ A in {A | η * √(N : ℝ) ≤ ‖A i j‖}, ‖A i j‖ ^ 2 ∂μ := fun i j ↦ by
    have hset : MeasurableSet {B : Matrix (Fin N) (Fin N) ℂ | η * √(N : ℝ) ≤ ‖B i j‖} :=
      measurableSet_le measurable_const Matrix.measurable_apply.norm
    rw [setIntegral_map hset (Matrix.measurable_apply.norm.pow_const 2).aestronglyMeasurable
      hΦ.aemeasurable]
    have hpre : (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ A.map RCLike.toComplex) ⁻¹'
        {B : Matrix (Fin N) (Fin N) ℂ | η * √(N : ℝ) ≤ ‖B i j‖} =
        {A | η * √(N : ℝ) ≤ ‖A i j‖} := by
      ext A
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Matrix.map_apply, RCLike.norm_toComplex]
    rw [hpre]
    simp only [Matrix.map_apply, RCLike.norm_toComplex]
  simp_rw [hΛ] at key
  rw [integral_map hΦ.aemeasurable hm] at key
  refine (le_of_eq (integral_congr_ae ?_)).trans key
  filter_upwards [hS.isHermitian] with A hA
  rw [← Matrix.map_toComplex_smul_ofReal,
    (hA.smul_ofReal _).realSpectralMeasure_map_toComplex]

end ProbabilityTheory
