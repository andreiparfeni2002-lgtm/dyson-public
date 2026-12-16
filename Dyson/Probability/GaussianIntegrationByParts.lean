/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Gaussian integration by parts

For a centred Gaussian measure `μ` on a separable Banach space `E`, a continuous bilinear map
`B` and a continuously differentiable `F` whose derivative grows at most polynomially,

`𝔼 [B x (F x)] = 𝔼 [B y (F' x y)]`,

where on the right `x` and `y` are independent with law `μ` and `F' x` is the derivative of `F`
at `x`. For `B x v = L x • v` with `L` linear this reads `𝔼 [L x • F x] = 𝔼 [L y • F' x y]`. In
finite dimension, with `C` the covariance of `μ`, it is the usual formula
`𝔼 [x_i F x] = ∑ j, C i j * 𝔼 [∂_j F x]`, also called Stein's lemma. The form with an independent
copy needs no covariance operator and no coordinates, and the covariance is computed only where
it is used.

## Main statements

* `ProbabilityTheory.IsGaussian.integral_bilin_eq_integral_integral_fderiv`: the formula, for a
  continuously differentiable `F` with `‖F' x‖ ≤ C * (1 + ‖x‖) ^ k`.
* `ProbabilityTheory.IsGaussian.integral_smul_eq_integral_integral_fderiv`: the case
  `B x v = L x • v`, for a linear map `L` with real or complex values.
* `ProbabilityTheory.IsGaussian.integral_bilin_eq_integral_integral_fderiv_of_hasTemperateGrowth`,
  `ProbabilityTheory.IsGaussian.integral_smul_eq_integral_integral_fderiv_of_hasTemperateGrowth`:
  the same for a function of temperate growth, a class which is closed under sums, products and
  composition and contains the continuous linear maps.
* `ProbabilityTheory.IsGaussian.integrable_of_hasTemperateGrowth`: a function of temperate
  growth is integrable for a Gaussian measure.
* `Function.HasTemperateGrowth.fderiv`: the derivative of a function of temperate growth has
  temperate growth.
* `ProbabilityTheory.isGaussian_pi`: a finite product of Gaussian measures is Gaussian.

## Implementation notes

The proof uses that `μ` is centred, that `μ.prod μ` is invariant under rotations
(`ProbabilityTheory.IsGaussian.map_rotation_eq_self`) and that `μ` has moments of every order.
For independent `x`, `y` of law `μ` and every angle `θ`,

`𝔼 [B (-sin θ • x + cos θ • y) (F (cos θ • x + sin θ • y))] = 𝔼 [B y (F x)] = 0`,

and the derivative of the left side in `θ` at `0` is `-𝔼 [B x (F x)] + 𝔼 [B y (F' x y)]`.
No density and no coordinates are used, and `E` may have infinite dimension.
-/

@[expose] public section

open MeasureTheory Filter Topology Real

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E] {μ : Measure E} [IsGaussian μ]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
/-- A function whose derivative grows at most polynomially grows at most polynomially. -/
theorem norm_le_of_norm_fderiv_le_mul_pow {F : E → G} (hF : Differentiable ℝ F) {C : ℝ} {k : ℕ}
    (hC : 0 ≤ C) (hF' : ∀ x, ‖fderiv ℝ F x‖ ≤ C * (1 + ‖x‖) ^ k) (x : E) :
    ‖F x‖ ≤ ‖F 0‖ + C * (1 + ‖x‖) ^ (k + 1) := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Metric.closedBall (0 : E) ‖x‖)
    (C := C * (1 + ‖x‖) ^ k) (fun y _ ↦ hF y) (fun y hy ↦ (hF' y).trans (by
      have hy' : ‖y‖ ≤ ‖x‖ := by simpa using hy
      gcongr)) (convex_closedBall _ _) (by simp : (0 : E) ∈ _) (by simp : x ∈ _)
  rw [sub_zero] at h
  calc ‖F x‖ = ‖F 0 + (F x - F 0)‖ := by rw [add_sub_cancel]
    _ ≤ ‖F 0‖ + ‖F x - F 0‖ := norm_add_le _ _
    _ ≤ ‖F 0‖ + C * (1 + ‖x‖) ^ k * ‖x‖ := by gcongr
    _ ≤ ‖F 0‖ + C * (1 + ‖x‖) ^ (k + 1) := by
        rw [pow_succ, mul_assoc]
        gcongr
        linarith [norm_nonneg x]

/-- **Gaussian integration by parts.** For a centred Gaussian measure `μ` on a separable Banach
space, a continuous bilinear map `B` and a continuously differentiable `F` whose derivative grows
at most polynomially,
`𝔼 [B x (F x)] = 𝔼 [B y (F' x y)]`, with `x` and `y` independent of law `μ`. -/
theorem IsGaussian.integral_bilin_eq_integral_integral_fderiv (hμ : μ[id] = 0)
    (B : E →L[ℝ] G →L[ℝ] H) {F : E → G} (hF : ContDiff ℝ 1 F) {C : ℝ} {k : ℕ}
    (hF' : ∀ x, ‖fderiv ℝ F x‖ ≤ C * (1 + ‖x‖) ^ k) :
    ∫ x, B x (F x) ∂μ = ∫ x, ∫ y, B y (fderiv ℝ F x y) ∂μ ∂μ := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hF' 0)
  have hFd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hFg := norm_le_of_norm_fderiv_le_mul_pow hFd hC0 hF'
  have hFc : Continuous F := hF.continuous
  have hF'c : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  -- the rotated pair
  let u : ℝ → E × E → E := fun θ p ↦ cos θ • p.1 + sin θ • p.2
  let v : ℝ → E × E → E := fun θ p ↦ -sin θ • p.1 + cos θ • p.2
  have huc : ∀ θ, Continuous (u θ) := fun θ ↦
    (continuous_fst.const_smul _).add (continuous_snd.const_smul _)
  have hvc : ∀ θ, Continuous (v θ) := fun θ ↦
    (continuous_fst.const_smul _).add (continuous_snd.const_smul _)
  have hu : ∀ θ p, ‖u θ p‖ ≤ 2 * ‖p‖ := fun θ p ↦ by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_cos_le_one θ, abs_sin_le_one θ, norm_fst_le p, norm_snd_le p,
      norm_nonneg p.1, norm_nonneg p.2, abs_nonneg (cos θ), abs_nonneg (sin θ)]
  have hv : ∀ θ p, ‖v θ p‖ ≤ 2 * ‖p‖ := fun θ p ↦ by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
    nlinarith [abs_cos_le_one θ, abs_sin_le_one θ, norm_fst_le p, norm_snd_le p,
      norm_nonneg p.1, norm_nonneg p.2, abs_nonneg (cos θ), abs_nonneg (sin θ)]
  -- the two kinds of term, and their bound
  let K : ℝ := ‖B‖ * (‖F 0‖ + 2 * C)
  have hT1 : ∀ (a b : E) (p : E × E), ‖a‖ ≤ 2 * ‖p‖ → ‖b‖ ≤ 2 * ‖p‖ →
      ‖B a (F b)‖ ≤ ‖B‖ * (‖F 0‖ + C) * (1 + 2 * ‖p‖) ^ (k + 2) := fun a b p ha hb ↦ by
    have hR1 : 1 ≤ 1 + 2 * ‖p‖ := by linarith [norm_nonneg p]
    have hR0 : 0 ≤ 1 + 2 * ‖p‖ := by linarith
    calc ‖B a (F b)‖ ≤ ‖B a‖ * ‖F b‖ := (B a).le_opNorm _
      _ ≤ (‖B‖ * (1 + 2 * ‖p‖)) * (‖F 0‖ * (1 + 2 * ‖p‖) ^ (k + 1) +
            C * (1 + 2 * ‖p‖) ^ (k + 1)) := by
          refine mul_le_mul ((B.le_opNorm a).trans (by gcongr; linarith)) ?_ (norm_nonneg _)
            (by positivity)
          refine (hFg b).trans (add_le_add ?_ ?_)
          · exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hR1)
          · gcongr
      _ = ‖B‖ * (‖F 0‖ + C) * (1 + 2 * ‖p‖) ^ (k + 2) := by ring
  have hT2 : ∀ (a b : E) (p : E × E), ‖a‖ ≤ 2 * ‖p‖ → ‖b‖ ≤ 2 * ‖p‖ →
      ‖B a (fderiv ℝ F b a)‖ ≤ ‖B‖ * C * (1 + 2 * ‖p‖) ^ (k + 2) := fun a b p ha hb ↦ by
    have hR0 : 0 ≤ 1 + 2 * ‖p‖ := by linarith [norm_nonneg p]
    calc ‖B a (fderiv ℝ F b a)‖ ≤ ‖B a‖ * ‖fderiv ℝ F b a‖ := (B a).le_opNorm _
      _ ≤ (‖B‖ * (1 + 2 * ‖p‖)) * (C * (1 + 2 * ‖p‖) ^ k * (1 + 2 * ‖p‖)) := by
          refine mul_le_mul ((B.le_opNorm a).trans (by gcongr; linarith)) ?_ (norm_nonneg _)
            (by positivity)
          refine ((fderiv ℝ F b).le_opNorm a).trans (mul_le_mul ((hF' b).trans ?_)
            (by linarith) (norm_nonneg _) (by positivity))
          gcongr
      _ = ‖B‖ * C * (1 + 2 * ‖p‖) ^ (k + 2) := by ring
  have hbound : Integrable (fun p : E × E ↦ K * (1 + 2 * ‖p‖) ^ (k + 2)) (μ.prod μ) := by
    have hmem : MemLp (fun p : E × E ↦ 1 + 2 * ‖p‖) ((k + 2 : ℕ) : ENNReal) (μ.prod μ) :=
      (memLp_const 1).add (((IsGaussian.memLp_id (μ.prod μ) _ (by simp)).norm).const_mul 2)
    have h := hmem.integrable_norm_pow (by simp)
    refine (h.const_mul K).congr (ae_of_all _ fun p ↦ ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith [norm_nonneg p])]
  have hK1 : ‖B‖ * (‖F 0‖ + C) ≤ K := by
    have := norm_nonneg B
    simp only [K]
    nlinarith [norm_nonneg (F 0)]
  have hK2 : ‖B‖ * C ≤ K := by
    have := norm_nonneg B
    simp only [K]
    nlinarith [norm_nonneg (F 0)]
  have hint1 : ∀ {a b : E × E → E}, Continuous a → Continuous b → (∀ p, ‖a p‖ ≤ 2 * ‖p‖) →
      (∀ p, ‖b p‖ ≤ 2 * ‖p‖) → Integrable (fun p ↦ B (a p) (F (b p))) (μ.prod μ) :=
    fun ha hb ha' hb' ↦ hbound.mono' ((B.continuous.comp ha).clm_apply
      (hFc.comp hb)).aestronglyMeasurable (ae_of_all _ fun p ↦ (hT1 _ _ p (ha' p) (hb' p)).trans
        (mul_le_mul_of_nonneg_right hK1 (by positivity)))
  have hint2 : ∀ {a b : E × E → E}, Continuous a → Continuous b → (∀ p, ‖a p‖ ≤ 2 * ‖p‖) →
      (∀ p, ‖b p‖ ≤ 2 * ‖p‖) →
      Integrable (fun p ↦ B (a p) (fderiv ℝ F (b p) (a p))) (μ.prod μ) :=
    fun ha hb ha' hb' ↦ hbound.mono' ((B.continuous.comp ha).clm_apply
      ((hF'c.comp hb).clm_apply ha)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ (hT2 _ _ p (ha' p) (hb' p)).trans
        (mul_le_mul_of_nonneg_right hK2 (by positivity)))
  -- the integral of the rotated integrand vanishes for every angle
  have hzero : ∀ θ : ℝ, ∫ p, B (v θ p) (F (u θ p)) ∂(μ.prod μ) = 0 := fun θ ↦ by
    have hL0 : ∀ w : G, ∫ y, B y w ∂μ = 0 := fun w ↦ by
      have h := (B.flip w).integral_comp_comm (IsGaussian.integrable_id (μ := μ))
      have h0 : ∫ y, y ∂μ = 0 := hμ
      simp only [id_eq, ContinuousLinearMap.flip_apply] at h
      rw [h, h0, map_zero, zero_apply]
    have hint0 : Integrable (fun q : E × E ↦ B q.2 (F q.1)) (μ.prod μ) :=
      hint1 continuous_snd continuous_fst
        (fun p ↦ (norm_snd_le p).trans (by linarith [norm_nonneg p]))
        (fun p ↦ (norm_fst_le p).trans (by linarith [norm_nonneg p]))
    have hmap : ∫ p, B (v θ p) (F (u θ p)) ∂(μ.prod μ) =
        ∫ q, B q.2 (F q.1) ∂((μ.prod μ).map (ContinuousLinearMap.rotation θ)) := by
      rw [integral_map (ContinuousLinearMap.rotation θ).continuous.measurable.aemeasurable]
      · rfl
      · exact ((B.continuous.comp continuous_snd).clm_apply
          (hFc.comp continuous_fst)).aestronglyMeasurable
    rw [hmap, IsGaussian.map_rotation_eq_self hμ θ, integral_prod _ hint0]
    dsimp only
    simp_rw [hL0, integral_zero]
  -- differentiate in the angle at `0`
  have hderiv : HasDerivAt (fun θ : ℝ ↦ ∫ p, B (v θ p) (F (u θ p)) ∂(μ.prod μ))
      (∫ p, (B (-u 0 p) (F (u 0 p)) + B (v 0 p) (fderiv ℝ F (u 0 p) (v 0 p))) ∂(μ.prod μ)) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.prod μ)
      (F := fun θ p ↦ B (v θ p) (F (u θ p)))
      (F' := fun θ p ↦ B (-u θ p) (F (u θ p)) + B (v θ p) (fderiv ℝ F (u θ p) (v θ p)))
      (bound := fun p ↦ 2 * (K * (1 + 2 * ‖p‖) ^ (k + 2))) (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall fun θ ↦ (hint1 (hvc θ) (huc θ) (hv θ) (hu θ)).aestronglyMeasurable)
      (hint1 (hvc 0) (huc 0) (hv 0) (hu 0)) ?_ (ae_of_all _ fun p θ _ ↦ ?_)
      (hbound.const_mul 2) (ae_of_all _ fun p θ _ ↦ ?_)).2
    · exact ((hint1 (huc 0).neg (huc 0) (fun p ↦ (norm_neg (u 0 p)).le.trans (hu 0 p)) (hu 0)).add
        (hint2 (hvc 0) (huc 0) (hv 0) (hu 0))).aestronglyMeasurable
    · refine (norm_add_le _ _).trans ?_
      have h1 := (hT1 (-u θ p) (u θ p) p (by rw [norm_neg]; exact hu θ p) (hu θ p)).trans
        (mul_le_mul_of_nonneg_right hK1 (by positivity))
      have h2 := (hT2 (v θ p) (u θ p) p (hv θ p) (hu θ p)).trans
        (mul_le_mul_of_nonneg_right hK2 (by positivity))
      linarith
    · have hu' : HasDerivAt (fun θ ↦ u θ p) (v θ p) θ :=
        ((hasDerivAt_cos θ).smul_const p.1).add ((hasDerivAt_sin θ).smul_const p.2)
      have hv' : HasDerivAt (fun θ ↦ v θ p) (-u θ p) θ := by
        refine (((hasDerivAt_sin θ).neg.smul_const p.1).add
          ((hasDerivAt_cos θ).smul_const p.2)).congr_deriv ?_
        simp only [u, neg_add, neg_smul]
      have h1 : HasDerivAt (fun θ ↦ F (u θ p)) (fderiv ℝ F (u θ p) (v θ p)) θ :=
        (hFd _).hasFDerivAt.comp_hasDerivAt θ hu'
      have h2 : HasDerivAt (fun θ ↦ B (v θ p)) (B (-u θ p)) θ :=
        B.hasFDerivAt.comp_hasDerivAt θ hv'
      exact h2.clm_apply h1
  have hD := (hasDerivAt_const (0 : ℝ) (0 : H)).unique (by simpa only [hzero] using hderiv)
  -- read off the two terms
  have e1 : ∀ p : E × E, B (-u 0 p) (F (u 0 p)) + B (v 0 p) (fderiv ℝ F (u 0 p) (v 0 p)) =
      -(B p.1 (F p.1)) + B p.2 (fderiv ℝ F p.1 p.2) := fun p ↦ by
    simp [u, v]
  have hA : Integrable (fun p : E × E ↦ B p.1 (F p.1)) (μ.prod μ) :=
    hint1 continuous_fst continuous_fst
      (fun p ↦ (norm_fst_le p).trans (by linarith [norm_nonneg p]))
      (fun p ↦ (norm_fst_le p).trans (by linarith [norm_nonneg p]))
  have hB : Integrable (fun p : E × E ↦ B p.2 (fderiv ℝ F p.1 p.2)) (μ.prod μ) :=
    hint2 continuous_snd continuous_fst
      (fun p ↦ (norm_snd_le p).trans (by linarith [norm_nonneg p]))
      (fun p ↦ (norm_fst_le p).trans (by linarith [norm_nonneg p]))
  have hA' : Integrable (fun p : E × E ↦ -(B p.1 (F p.1))) (μ.prod μ) := hA.neg
  simp_rw [e1] at hD
  rw [integral_add hA' hB, integral_neg, integral_prod _ hA, integral_prod _ hB] at hD
  dsimp only at hD
  simp only [integral_const, probReal_univ, one_smul] at hD
  exact (neg_add_eq_zero.mp hD.symm)

/-- **Gaussian integration by parts**, for a continuous linear map `L` with real or complex
values: `𝔼 [L x • F x] = 𝔼 [L y • F' x y]`, with `x` and `y` independent of law `μ`. -/
theorem IsGaussian.integral_smul_eq_integral_integral_fderiv {𝕜 : Type*} [RCLike 𝕜]
    [NormedSpace 𝕜 H] [IsScalarTower ℝ 𝕜 H] (hμ : μ[id] = 0)
    (L : E →L[ℝ] 𝕜) {F : E → H} (hF : ContDiff ℝ 1 F) {C : ℝ} {k : ℕ}
    (hF' : ∀ x, ‖fderiv ℝ F x‖ ≤ C * (1 + ‖x‖) ^ k) :
    ∫ x, L x • F x ∂μ = ∫ x, ∫ y, L y • fderiv ℝ F x y ∂μ ∂μ :=
  IsGaussian.integral_bilin_eq_integral_integral_fderiv hμ
    ((ContinuousLinearMap.lsmul ℝ 𝕜 (E := H)).comp L) hF hF'

/-- **Gaussian integration by parts** for a bilinear map and a function of temperate growth. -/
theorem IsGaussian.integral_bilin_eq_integral_integral_fderiv_of_hasTemperateGrowth
    (hμ : μ[id] = 0) (B : E →L[ℝ] G →L[ℝ] H) {F : E → G} (hF : F.HasTemperateGrowth) :
    ∫ x, B x (F x) ∂μ = ∫ x, ∫ y, B y (fderiv ℝ F x y) ∂μ ∂μ := by
  obtain ⟨k, C, hC⟩ := hF.2 1
  exact IsGaussian.integral_bilin_eq_integral_integral_fderiv hμ B (hF.1.of_le (by simp))
    fun x ↦ by rw [← norm_iteratedFDeriv_one]; exact hC x

/-- **Gaussian integration by parts** for a linear map with real or complex values and a
function of temperate growth. -/
theorem IsGaussian.integral_smul_eq_integral_integral_fderiv_of_hasTemperateGrowth
    {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 H] [IsScalarTower ℝ 𝕜 H]
    (hμ : μ[id] = 0) (L : E →L[ℝ] 𝕜) {F : E → H} (hF : F.HasTemperateGrowth) :
    ∫ x, L x • F x ∂μ = ∫ x, ∫ y, L y • fderiv ℝ F x y ∂μ ∂μ := by
  obtain ⟨k, C, hC⟩ := hF.2 1
  exact IsGaussian.integral_smul_eq_integral_integral_fderiv hμ L (hF.1.of_le (by simp))
    fun x ↦ by rw [← norm_iteratedFDeriv_one]; exact hC x

omit [NormedSpace ℝ H] [CompleteSpace H] in
/-- A function that grows at most polynomially is integrable for a Gaussian measure. -/
theorem IsGaussian.integrable_of_norm_le_mul_pow {F : E → H} (hF : AEStronglyMeasurable F μ)
    {C : ℝ} {k : ℕ} (hF' : ∀ x, ‖F x‖ ≤ C * (1 + ‖x‖) ^ k) : Integrable F μ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Integrable.of_bound hF C (ae_of_all _ fun x ↦ by simpa using hF' x)
  have hmem : MemLp (fun x : E ↦ 1 + ‖x‖) (k : ENNReal) μ :=
    (memLp_const 1).add (IsGaussian.memLp_id μ _ (by simp)).norm
  refine ((hmem.integrable_norm_pow hk.ne').const_mul C).mono' hF (ae_of_all _ fun x ↦ ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (by linarith [norm_nonneg x])]
  exact hF' x

omit [CompleteSpace H] in
/-- A function of temperate growth is integrable for a Gaussian measure. -/
theorem IsGaussian.integrable_of_hasTemperateGrowth {F : E → H} (hF : F.HasTemperateGrowth) :
    Integrable F μ := by
  obtain ⟨k, C, hC⟩ := hF.2 0
  exact IsGaussian.integrable_of_norm_le_mul_pow hF.1.continuous.aestronglyMeasurable
    fun x ↦ by simpa using hC x

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  [CompleteSpace H] in
/-- The derivative of a function of temperate growth has temperate growth. -/
theorem _root_.Function.HasTemperateGrowth.fderiv {F : E → H} (hF : F.HasTemperateGrowth) :
    (fderiv ℝ F).HasTemperateGrowth := by
  refine ⟨hF.1.fderiv_right (by simp), fun m ↦ ?_⟩
  obtain ⟨k, C, hC⟩ := hF.2 (m + 1)
  exact ⟨k, C, fun x ↦ by rw [norm_iteratedFDeriv_fderiv]; exact hC x⟩

/-- A finite product of Gaussian measures is Gaussian. -/
instance isGaussian_pi {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, CompleteSpace (E i)]
    [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)] {ν : ∀ i, Measure (E i)}
    [∀ i, IsGaussian (ν i)] : IsGaussian (Measure.pi ν) := by
  have h := iIndepFun.hasGaussianLaw (P := Measure.pi ν) (X := fun i (x : ∀ i, E i) ↦ x i)
    (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, by
      rw [(measurePreserving_eval ν i).map_eq]
      infer_instance⟩)
    (iIndepFun_pi (X := fun i (x : E i) ↦ x) fun i ↦ aemeasurable_id)
  simpa using h.isGaussian_map

end ProbabilityTheory
