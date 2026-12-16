/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.Ensemble.Hermitian
public import Dyson.GlobalLaw.SelfConsistentEquation
public import Dyson.Probability.BoundedDifferences
public import Dyson.Probability.RandomMeasure
public import Mathlib.Analysis.PSeries

/-!
# Concentration of the Stieltjes transform of a random Hermitian matrix

Let `A` be a random Hermitian matrix of size `N` whose entries on and above the diagonal are
independent. Nothing else is assumed: no moments, no identical distribution, no centring. Then
the Stieltjes transform `s (z)` of the spectral measure of `A`, or of any real multiple of `A`,
is concentrated around its mean:

`𝔼 |s (z) - 𝔼 s (z)| ^ 4 ≤ 256 / (N ^ 2 * (im z) ^ 4)`.

The right side is summable in `N`. With the Borel–Cantelli lemma this turns convergence of the
mean `𝔼 s (z)` into almost sure convergence of `s (z)`, for matrices of different sizes defined
on one probability space in any way.

## Main results

* `ProbabilityTheory.integral_norm_resolventTransform_sub_integral_pow_four_le`: the bound.
* `ProbabilityTheory.measure_le_norm_resolventTransform_sub_integral_le`: the same as a bound
  on the probability of a deviation.

For a sequence of random Hermitian matrices with independent entries, the `N`-th of size `N`,
multiplied by real numbers `c N`, and a probability measure `ν` on the real line: if the mean
Stieltjes transform of the spectral measure converges to that of `ν` at every point of the
upper half plane, then the spectral measure converges weakly to `ν`,

* `ProbabilityTheory.tendstoWeaklyAE_of_tendsto_integral_resolventTransform`: almost surely;
* `ProbabilityTheory.tendstoWeaklyInProbability_of_tendsto_integral_resolventTransform`,
  `ProbabilityTheory.tendsto_measure_le_abs_integral_sub_of_tendsto_integral_resolventTransform`:
  in probability, for matrices on a probability space and for a sequence of laws;
* `ProbabilityTheory.tendstoWeaklyInExpectation_of_tendsto_integral_resolventTransform`,
  `ProbabilityTheory.tendsto_integral_integral_of_tendsto_integral_resolventTransform`:
  in expectation, in the same two settings.

So a global law for such matrices is a statement about the mean Stieltjes transform only. The
semicircle law in `Dyson/GlobalLaw/Semicircle.lean` is obtained this way.

## The proof

`s (z)` is a function of the `N` rows of the part of the matrix on and above the diagonal, which
are independent. Changing one row changes the matrix in one row and one column, and the trace of
the resolvent by at most `2 / |im z|`
(`Matrix.IsHermitian.norm_trace_greenFunction_sub_le_of_forall_apply_eq`), because both
matrices have the same minor. So `s (z)` has bounded differences `2 / (N |im z|)` in `N` blocks,
and the bound is `ProbabilityTheory.integral_sub_integral_pow_four_le_of_forall_abs_sub_le`
applied to its real and imaginary parts.

## References

* Bai, Silverstein, *Spectral analysis of large dimensional random matrices*, Section 2.3.2.
  Step 1 derives `s (z) - 𝔼 s (z) → 0` almost surely from a fourth moment bound of order
  `N⁻²` using martingale differences and Burkholder's inequality (Lemma 2.12).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal BoundedContinuousFunction

namespace ProbabilityTheory

variable {n : Type*} [Fintype n] [LinearOrder n] {𝕜 : Type*} [RCLike 𝕜]

/-- **Concentration of the Stieltjes transform.** For a random Hermitian matrix of size `N` whose
entries on and above the diagonal are independent, with no other assumption, the Stieltjes
transform `s (z)` of the spectral measure satisfies

`𝔼 |s (z) - 𝔼 s (z)| ^ 4 ≤ 256 / (N ^ 2 * (im z) ^ 4)`. -/
theorem integral_norm_resolventTransform_sub_integral_pow_four_le
    {μ : Measure (Matrix n n 𝕜)} (hH : ∀ᵐ A ∂μ, A.IsHermitian)
    (hind : iIndepFun (fun (p : {p : n × n // p.1 ≤ p.2}) (A : Matrix n n 𝕜) ↦ A p.1.1 p.1.2) μ)
    (c : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ∫ A, ‖resolventTransform ((c : 𝕜) • A).realSpectralMeasure z -
        ∫ B, resolventTransform ((c : 𝕜) • B).realSpectralMeasure z ∂μ‖ ^ 4 ∂μ ≤
      256 / ((Fintype.card n : ℝ) ^ 2 * z.im ^ 4) := by
  have hP := hind.isProbabilityMeasure
  -- the entries on and above the diagonal, and their joint law
  let ρ : Matrix n n 𝕜 → ({p : n × n // p.1 ≤ p.2} → 𝕜) := fun A p ↦ A p.1.1 p.1.2
  have hρ : Measurable ρ := measurable_pi_iff.2 fun p ↦ Matrix.measurable_apply
  let ν : {p : n × n // p.1 ≤ p.2} → Measure 𝕜 := fun p ↦
    μ.map fun A : Matrix n n 𝕜 ↦ A p.1.1 p.1.2
  have hν : ∀ p, IsProbabilityMeasure (ν p) := fun p ↦ inferInstance
  have hlaw : μ.map ρ = Measure.pi ν :=
    hind.map_fun_eq_pi_map fun p ↦ Matrix.measurable_apply.aemeasurable
  -- the Stieltjes transform as a function of these entries
  let τ : Matrix n n 𝕜 → ℂ := fun A ↦ (Fintype.card n : ℂ)⁻¹ *
    (((c : ℂ) • A.map RCLike.toComplex).greenFunction z).trace
  have hτm : Measurable τ := measurable_trace_greenFunction_smul_map_toComplex c z
  have hτ : ∀ A : Matrix n n 𝕜, A.IsHermitian →
      resolventTransform ((c : 𝕜) • A).realSpectralMeasure z = τ A := fun A hA ↦
    hA.resolventTransform_realSpectralMeasure_smul_eq c hz
  let Θ : ({p : n × n // p.1 ≤ p.2} → 𝕜) → ℂ := fun g ↦ τ (Matrix.hermitianOfUpper g)
  have hΘm : Measurable Θ := hτm.comp Matrix.measurable_hermitianOfUpper
  have hΘB : ∀ g, ‖Θ g‖ ≤ |z.im|⁻¹ := fun g ↦ by
    have hg := Matrix.isHermitian_hermitianOfUpper g
    change ‖τ (Matrix.hermitianOfUpper g)‖ ≤ _
    rw [← hτ _ hg]
    exact (hg.smul_ofReal c).norm_resolventTransform_realSpectralMeasure_le hz
  set c₀ : ℝ := (Fintype.card n : ℝ)⁻¹ * (2 * |z.im|⁻¹) with hc₀
  have hΘc : ∀ (k : n) (g g' : {p : n × n // p.1 ≤ p.2} → 𝕜),
      (∀ p : {p : n × n // p.1 ≤ p.2}, p.1.1 ≠ k → g p = g' p) → ‖Θ g - Θ g'‖ ≤ c₀ := by
    intro k g g' hgg
    have hH₁ : ((c : ℂ) • (Matrix.hermitianOfUpper g).map RCLike.toComplex).IsHermitian := by
      rw [← Matrix.map_toComplex_smul_ofReal]
      exact ((Matrix.isHermitian_hermitianOfUpper g).smul_ofReal c).map_toComplex
    have hH₂ : ((c : ℂ) • (Matrix.hermitianOfUpper g').map RCLike.toComplex).IsHermitian := by
      rw [← Matrix.map_toComplex_smul_ofReal]
      exact ((Matrix.isHermitian_hermitianOfUpper g').smul_ofReal c).map_toComplex
    have hent : ∀ i j, i ≠ k → j ≠ k →
        Matrix.hermitianOfUpper g i j = Matrix.hermitianOfUpper g' i j := by
      intro i j hi hj
      rcases lt_trichotomy i j with h | rfl | h
      · rw [Matrix.hermitianOfUpper_apply_of_lt _ h, Matrix.hermitianOfUpper_apply_of_lt _ h]
        exact hgg _ hi
      · rw [Matrix.hermitianOfUpper_apply_self, Matrix.hermitianOfUpper_apply_self,
          hgg ⟨(i, i), le_rfl⟩ hi]
      · rw [Matrix.hermitianOfUpper_apply_of_gt _ h, Matrix.hermitianOfUpper_apply_of_gt _ h,
          hgg ⟨(j, i), h.le⟩ hj]
    have h := hH₁.norm_trace_greenFunction_sub_le_of_forall_apply_eq hH₂ hz k
      fun i j hi hj ↦ by
        rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply,
          hent i j hi hj]
    change ‖τ (Matrix.hermitianOfUpper g) - τ (Matrix.hermitianOfUpper g')‖ ≤ c₀
    simp only [τ]
    rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast, hc₀]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  -- the real and imaginary parts have bounded differences
  let b : {p : n × n // p.1 ≤ p.2} → n := fun p ↦ p.1.1
  have hre := integral_sub_integral_pow_four_le_of_forall_abs_sub_le (ν := ν)
    (Φ := fun g ↦ (Θ g).re) (B := |z.im|⁻¹) (c := c₀) b
    (Complex.measurable_re.comp hΘm) (fun g ↦ (Complex.abs_re_le_norm _).trans (hΘB g))
    fun k g g' hgg ↦ by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (hΘc k g g' hgg)
  have him := integral_sub_integral_pow_four_le_of_forall_abs_sub_le (ν := ν)
    (Φ := fun g ↦ (Θ g).im) (B := |z.im|⁻¹) (c := c₀) b
    (Complex.measurable_im.comp hΘm) (fun g ↦ (Complex.abs_im_le_norm _).trans (hΘB g))
    fun k g g' hgg ↦ by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (hΘc k g g' hgg)
  -- back to the matrix
  have hs : ∀ᵐ A ∂μ, resolventTransform ((c : 𝕜) • A).realSpectralMeasure z = Θ (ρ A) := by
    filter_upwards [hH] with A hA
    change _ = τ (Matrix.hermitianOfUpper (ρ A))
    rw [hA.hermitianOfUpper_apply, hτ A hA]
  have hΘint : Integrable Θ (Measure.pi ν) :=
    Integrable.of_bound hΘm.aestronglyMeasurable |z.im|⁻¹ (Eventually.of_forall hΘB)
  set m : ℂ := ∫ g, Θ g ∂Measure.pi ν with hm
  have hmean : ∫ B, resolventTransform ((c : 𝕜) • B).realSpectralMeasure z ∂μ = m := by
    rw [integral_congr_ae hs, hm, ← hlaw, integral_map hρ.aemeasurable hΘm.aestronglyMeasurable]
  have hmre : ∫ g, (Θ g).re ∂Measure.pi ν = m.re := integral_re hΘint
  have hmim : ∫ g, (Θ g).im ∂Measure.pi ν = m.im := integral_im hΘint
  rw [hmre] at hre
  rw [hmim] at him
  have hRint : Integrable (fun g ↦ ((Θ g).re - m.re) ^ 4) (Measure.pi ν) := by
    refine Integrable.of_bound ((Complex.measurable_re.comp hΘm).sub measurable_const
      |>.pow_const 4).aestronglyMeasurable ((|z.im|⁻¹ + |m.re|) ^ 4)
      (Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 4
    linarith [(Complex.abs_re_le_norm _).trans (hΘB g)]
  have hIint : Integrable (fun g ↦ ((Θ g).im - m.im) ^ 4) (Measure.pi ν) := by
    refine Integrable.of_bound ((Complex.measurable_im.comp hΘm).sub measurable_const
      |>.pow_const 4).aestronglyMeasurable ((|z.im|⁻¹ + |m.im|) ^ 4)
      (Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 4
    linarith [(Complex.abs_im_le_norm _).trans (hΘB g)]
  have hR2 : Integrable (fun g ↦ 2 * ((Θ g).re - m.re) ^ 4) (Measure.pi ν) := hRint.const_mul _
  have hI2 : Integrable (fun g ↦ 2 * ((Θ g).im - m.im) ^ 4) (Measure.pi ν) := hIint.const_mul _
  have hsum : Integrable (fun g ↦ 2 * ((Θ g).re - m.re) ^ 4 + 2 * ((Θ g).im - m.im) ^ 4)
      (Measure.pi ν) := hR2.add hI2
  have hpt : ∀ g, ‖Θ g - m‖ ^ 4 ≤ 2 * ((Θ g).re - m.re) ^ 4 + 2 * ((Θ g).im - m.im) ^ 4 := by
    intro g
    have e : ‖Θ g - m‖ ^ 4 = (((Θ g).re - m.re) ^ 2 + ((Θ g).im - m.im) ^ 2) ^ 2 := by
      rw [show ‖Θ g - m‖ ^ 4 = (‖Θ g - m‖ ^ 2) ^ 2 by ring, Complex.sq_norm,
        Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      ring
    rw [e]
    nlinarith [sq_nonneg (((Θ g).re - m.re) ^ 2 - ((Θ g).im - m.im) ^ 2)]
  have hmeasn : AEStronglyMeasurable (fun g ↦ ‖Θ g - m‖ ^ 4) (Measure.pi ν) :=
    ((hΘm.sub measurable_const).norm.pow_const 4).aestronglyMeasurable
  calc ∫ A, ‖resolventTransform ((c : 𝕜) • A).realSpectralMeasure z -
        ∫ B, resolventTransform ((c : 𝕜) • B).realSpectralMeasure z ∂μ‖ ^ 4 ∂μ
      = ∫ A, ‖Θ (ρ A) - m‖ ^ 4 ∂μ := by
        rw [hmean]
        refine integral_congr_ae ?_
        filter_upwards [hs] with A hA
        rw [hA]
    _ = ∫ g, ‖Θ g - m‖ ^ 4 ∂Measure.pi ν := by
        rw [← hlaw, integral_map hρ.aemeasurable (by rw [hlaw]; exact hmeasn)]
    _ ≤ ∫ g, (2 * ((Θ g).re - m.re) ^ 4 + 2 * ((Θ g).im - m.im) ^ 4) ∂Measure.pi ν :=
        integral_mono_of_nonneg (Eventually.of_forall fun g ↦ by positivity) hsum
          (Eventually.of_forall hpt)
    _ = 2 * (∫ g, ((Θ g).re - m.re) ^ 4 ∂Measure.pi ν) +
          2 * ∫ g, ((Θ g).im - m.im) ^ 4 ∂Measure.pi ν := by
        rw [integral_add hR2 hI2, integral_const_mul, integral_const_mul]
    _ ≤ 2 * (4 * (Fintype.card n : ℝ) ^ 2 * c₀ ^ 4) +
          2 * (4 * (Fintype.card n : ℝ) ^ 2 * c₀ ^ 4) := by linarith
    _ = 256 / ((Fintype.card n : ℝ) ^ 2 * z.im ^ 4) := by
        rw [hc₀, mul_pow, mul_pow, inv_pow, inv_pow, Even.pow_abs (by decide)]
        rcases eq_or_ne (Fintype.card n : ℝ) 0 with h0 | h0
        · rw [h0]
          simp
        · have hz4 : z.im ^ 4 ≠ 0 := pow_ne_zero 4 hz
          field_simp
          ring

/-- **Concentration of the Stieltjes transform, as a bound on a probability**: for a random
Hermitian matrix of size `N` with independent entries on and above the diagonal,

`ℙ (|s (z) - 𝔼 s (z)| ≥ t) ≤ 256 / ((im z) ^ 4 * t ^ 4) / N ^ 2`. -/
theorem measure_le_norm_resolventTransform_sub_integral_le
    {μ : Measure (Matrix n n 𝕜)} (hH : ∀ᵐ A ∂μ, A.IsHermitian)
    (hind : iIndepFun (fun (p : {p : n × n // p.1 ≤ p.2}) (A : Matrix n n 𝕜) ↦ A p.1.1 p.1.2) μ)
    (c : ℝ) {z : ℂ} (hz : z.im ≠ 0) {t : ℝ} (ht : 0 < t) :
    μ {A | t ≤ ‖resolventTransform ((c : 𝕜) • A).realSpectralMeasure z -
        ∫ B, resolventTransform ((c : 𝕜) • B).realSpectralMeasure z ∂μ‖} ≤
      ENNReal.ofReal (256 / (z.im ^ 4 * t ^ 4) * (1 / (Fintype.card n : ℝ) ^ 2)) := by
  have hP := hind.isProbabilityMeasure
  set e : ℂ := ∫ B, resolventTransform ((c : 𝕜) • B).realSpectralMeasure z ∂μ with he
  have hconc := integral_norm_resolventTransform_sub_integral_pow_four_le hH hind c hz
  have hsm := aestronglyMeasurable_resolventTransform_realSpectralMeasure hH c hz
  have hgi : Integrable (fun A : Matrix n n 𝕜 ↦
      ‖resolventTransform ((c : 𝕜) • A).realSpectralMeasure z - e‖ ^ 4) μ := by
    refine Integrable.mono' (integrable_const ((|z.im|⁻¹ + ‖e‖) ^ 4))
      ((hsm.sub aestronglyMeasurable_const).norm.pow 4) ?_
    filter_upwards [hH] with A hA
    rw [Real.norm_eq_abs, abs_pow, abs_norm]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 4
    linarith [(hA.smul_ofReal c).norm_resolventTransform_realSpectralMeasure_le hz]
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun A ↦ by positivity) hgi (t ^ 4)
  have ht4 : 0 < t ^ 4 := by positivity
  calc μ {A | t ≤ ‖resolventTransform ((c : 𝕜) • A).realSpectralMeasure z - e‖}
      ≤ μ {A | t ^ 4 ≤ ‖resolventTransform ((c : 𝕜) • A).realSpectralMeasure z - e‖ ^ 4} :=
        measure_mono fun A hA ↦ pow_le_pow_left₀ ht.le hA 4
    _ = ENNReal.ofReal (μ.real {A | t ^ 4 ≤
          ‖resolventTransform ((c : 𝕜) • A).realSpectralMeasure z - e‖ ^ 4}) :=
        (ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal (256 / (z.im ^ 4 * t ^ 4) * (1 / (Fintype.card n : ℝ) ^ 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : μ.real {A | t ^ 4 ≤
            ‖resolventTransform ((c : 𝕜) • A).realSpectralMeasure z - e‖ ^ 4} ≤
            (256 / ((Fintype.card n : ℝ) ^ 2 * z.im ^ 4)) / t ^ 4 := by
          rw [le_div_iff₀' ht4]
          exact hmk.trans hconc
        refine h1.trans (le_of_eq ?_)
        rw [div_div, one_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
        ring

/-! ### From the mean Stieltjes transform to the spectral measure -/

section Sequence

variable {𝕜 : Type*} [RCLike 𝕜] {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜)} {c : ℕ → ℝ}
  {ν : Measure ℝ}

/-- **The spectral measure converges in probability as soon as its mean Stieltjes transform
converges.** -/
theorem tendsto_measure_le_abs_integral_sub_of_tendsto_integral_resolventTransform
    [IsProbabilityMeasure ν] (hH : ∀ N, ∀ᵐ A ∂μ N, A.IsHermitian)
    (hind : ∀ N, iIndepFun (fun (p : {p : Fin N × Fin N // p.1 ≤ p.2})
      (A : Matrix (Fin N) (Fin N) 𝕜) ↦ A p.1.1 p.1.2) (μ N))
    (hmean : ∀ z : ℂ, 0 < z.im → Tendsto (fun N : ℕ ↦ ∫ A, resolventTransform
      ((c N : 𝕜) • A).realSpectralMeasure z ∂μ N) atTop (𝓝 (resolventTransform ν z)))
    (f : ℝ →ᵇ ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ μ N {A | δ ≤ |(∫ x, f x ∂((c N : 𝕜) • A).realSpectralMeasure) -
      ∫ x, f x ∂ν|}) atTop (𝓝 0) := by
  obtain ⟨D, -, hD, hDf⟩ := exists_countable_forall_exists_finset_abs_integral_sub_lt
  obtain ⟨Z, η, hZ, hη, hZη⟩ := hDf ν f δ hδ
  have hzim : ∀ z ∈ Z, z.im ≠ 0 := fun z hz ↦ (hD z (hZ hz)).ne'
  have hsq : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ) ^ 2) atTop (𝓝 0) :=
    (Real.summable_one_div_nat_pow.2 one_lt_two).tendsto_atTop_zero
  have hlim : Tendsto (fun N : ℕ ↦ ∑ z ∈ Z,
      ENNReal.ofReal (256 / (z.im ^ 4 * (η / 2) ^ 4) * (1 / (N : ℝ) ^ 2))) atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∑ z ∈ Z, ENNReal.ofReal (256 / (z.im ^ 4 * (η / 2) ^ 4) * 0) := by
      simp
    rw [h0]
    exact tendsto_finsetSum _ fun z hz ↦ ENNReal.tendsto_ofReal (hsq.const_mul _)
  have hclose : ∀ᶠ N : ℕ in atTop, ∀ z ∈ Z, ‖(∫ A, resolventTransform
      ((c N : 𝕜) • A).realSpectralMeasure z ∂μ N) - resolventTransform ν z‖ < η / 2 := by
    rw [Filter.eventually_all_finset]
    intro z hz
    exact (Metric.tendsto_nhds.1 (hmean z (hD z (hZ hz))) (η / 2) (half_pos hη)).mono
      fun N hN ↦ by rwa [dist_eq_norm] at hN
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N ↦ zero_le) ?_
  filter_upwards [eventually_ne_atTop 0, hclose] with N hN hcl
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
  have hsub : {A : Matrix (Fin N) (Fin N) 𝕜 | δ ≤ |(∫ x, f x
      ∂((c N : 𝕜) • A).realSpectralMeasure) - ∫ x, f x ∂ν|} ⊆
      {A | ¬A.IsHermitian} ∪ ⋃ z ∈ Z, {A | η / 2 ≤ ‖resolventTransform
        ((c N : 𝕜) • A).realSpectralMeasure z -
          ∫ B, resolventTransform ((c N : 𝕜) • B).realSpectralMeasure z ∂μ N‖} := by
    intro A hA
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hAH : A.IsHermitian := not_not.1 h1
    have hprob := (hAH.smul_ofReal (c N)).isProbabilityMeasure_realSpectralMeasure
    have := hZη _ hprob fun z hz ↦ by
      have h3 : ‖resolventTransform ((c N : 𝕜) • A).realSpectralMeasure z -
          ∫ B, resolventTransform ((c N : 𝕜) • B).realSpectralMeasure z ∂μ N‖ < η / 2 := by
        by_contra h4
        exact h2 (Set.mem_biUnion hz (not_lt.1 h4))
      have h5 := hcl z hz
      have h6 := norm_add_le
        (resolventTransform ((c N : 𝕜) • A).realSpectralMeasure z -
          ∫ B, resolventTransform ((c N : 𝕜) • B).realSpectralMeasure z ∂μ N)
        ((∫ B, resolventTransform ((c N : 𝕜) • B).realSpectralMeasure z ∂μ N) -
          resolventTransform ν z)
      rw [sub_add_sub_cancel] at h6
      linarith
    exact absurd hA (not_le.2 this)
  calc μ N {A | δ ≤ |(∫ x, f x ∂((c N : 𝕜) • A).realSpectralMeasure) - ∫ x, f x ∂ν|}
      ≤ μ N ({A | ¬A.IsHermitian} ∪ ⋃ z ∈ Z, {A | η / 2 ≤ ‖resolventTransform
        ((c N : 𝕜) • A).realSpectralMeasure z -
          ∫ B, resolventTransform ((c N : 𝕜) • B).realSpectralMeasure z ∂μ N‖}) :=
        measure_mono hsub
    _ ≤ μ N {A | ¬A.IsHermitian} + μ N (⋃ z ∈ Z, {A | η / 2 ≤ ‖resolventTransform
        ((c N : 𝕜) • A).realSpectralMeasure z -
          ∫ B, resolventTransform ((c N : 𝕜) • B).realSpectralMeasure z ∂μ N‖}) :=
        measure_union_le _ _
    _ ≤ 0 + ∑ z ∈ Z, μ N {A | η / 2 ≤ ‖resolventTransform
        ((c N : 𝕜) • A).realSpectralMeasure z -
          ∫ B, resolventTransform ((c N : 𝕜) • B).realSpectralMeasure z ∂μ N‖} :=
        add_le_add (le_of_eq (ae_iff.1 (hH N))) (measure_biUnion_finset_le _ _)
    _ ≤ ∑ z ∈ Z, ENNReal.ofReal (256 / (z.im ^ 4 * (η / 2) ^ 4) * (1 / (N : ℝ) ^ 2)) := by
        rw [zero_add]
        refine Finset.sum_le_sum fun z hz ↦ ?_
        have := measure_le_norm_resolventTransform_sub_integral_le (hH N) (hind N) (c N)
          (hzim z hz) (half_pos hη)
        rwa [Fintype.card_fin] at this

/-- **The spectral measure converges in expectation as soon as its mean Stieltjes transform
converges.** -/
theorem tendsto_integral_integral_of_tendsto_integral_resolventTransform
    [IsProbabilityMeasure ν] (hH : ∀ N, ∀ᵐ A ∂μ N, A.IsHermitian)
    (hind : ∀ N, iIndepFun (fun (p : {p : Fin N × Fin N // p.1 ≤ p.2})
      (A : Matrix (Fin N) (Fin N) 𝕜) ↦ A p.1.1 p.1.2) (μ N))
    (hmean : ∀ z : ℂ, 0 < z.im → Tendsto (fun N : ℕ ↦ ∫ A, resolventTransform
      ((c N : 𝕜) • A).realSpectralMeasure z ∂μ N) atTop (𝓝 (resolventTransform ν z)))
    (f : ℝ →ᵇ ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ A, (∫ x, f x ∂((c N : 𝕜) • A).realSpectralMeasure) ∂μ N) atTop
      (𝓝 (∫ x, f x ∂ν)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hW := tendsto_measure_le_abs_integral_sub_of_tendsto_integral_resolventTransform hH hind
    hmean f (half_pos hε)
  have h1 : Tendsto (fun N : ℕ ↦ (μ N).real {A | ε / 2 ≤ |(∫ x, f x
      ∂((c N : 𝕜) • A).realSpectralMeasure) - ∫ x, f x ∂ν|}) atTop (𝓝 0) := by
    simp_rw [measureReal_def]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hW
  have h2 := h1.const_mul (‖f‖ + |∫ x, f x ∂ν|)
  rw [mul_zero] at h2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((h2.eventually_lt_const (half_pos hε)).and (eventually_ne_atTop 0))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨h3, h4⟩ := hN₀ N hN
  have hP := (hind N).isProbabilityMeasure
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero h4⟩⟩
  rw [Real.dist_eq]
  have hb := abs_integral_sub_le_add_mul_measureReal
    (aestronglyMeasurable_integral_realSpectralMeasure (hH N) (c N) f.continuous) (C := ‖f‖)
    (by
      filter_upwards [hH N] with A hA
      have := (hA.smul_ofReal (c N)).isProbabilityMeasure_realSpectralMeasure
      rw [← Real.norm_eq_abs]
      exact f.norm_integral_le_norm _) (∫ x, f x ∂ν) (half_pos hε).le
  linarith

end Sequence

section Space

variable {𝕜 : Type*} [RCLike 𝕜] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ∀ N : ℕ, Ω → Matrix (Fin N) (Fin N) 𝕜} {c : ℕ → ℝ} {ν : Measure ℝ}

/-- If the mean Stieltjes transform of random Hermitian matrices with independent entries
converges, the Stieltjes transform converges almost surely. -/
theorem ae_tendsto_resolventTransform_of_tendsto_integral_resolventTransform
    (hX : ∀ N, AEMeasurable (X N) P) (hH : ∀ N, ∀ᵐ A ∂P.map (X N), A.IsHermitian)
    (hind : ∀ N, iIndepFun (fun (p : {p : Fin N × Fin N // p.1 ≤ p.2})
      (A : Matrix (Fin N) (Fin N) 𝕜) ↦ A p.1.1 p.1.2) (P.map (X N))) {z : ℂ} (hz : z.im ≠ 0)
    {m : ℂ} (hmean : Tendsto (fun N : ℕ ↦ ∫ A, resolventTransform
      ((c N : 𝕜) • A).realSpectralMeasure z ∂P.map (X N)) atTop (𝓝 m)) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ resolventTransform
      ((c N : 𝕜) • X N ω).realSpectralMeasure z) atTop (𝓝 m) := by
  set e : ℕ → ℂ := fun N ↦ ∫ A, resolventTransform
    ((c N : 𝕜) • A).realSpectralMeasure z ∂P.map (X N) with he
  have hdev : ∀ (t : ℝ), 0 < t → ∀ N : ℕ,
      P {ω | t ≤ ‖resolventTransform ((c N : 𝕜) • X N ω).realSpectralMeasure z - e N‖} ≤
        ENNReal.ofReal (256 / (z.im ^ 4 * t ^ 4) * (1 / (N : ℝ) ^ 2)) := by
    intro t ht N
    have h := measure_le_norm_resolventTransform_sub_integral_le (hH N) (hind N) (c N) hz ht
    rw [Fintype.card_fin] at h
    exact (Measure.le_map_apply (hX N) {A : Matrix (Fin N) (Fin N) 𝕜 |
      t ≤ ‖resolventTransform ((c N : 𝕜) • A).realSpectralMeasure z - e N‖}).trans h
  have hsumm : ∀ t : ℝ, Summable fun N : ℕ ↦ 256 / (z.im ^ 4 * t ^ 4) * (1 / (N : ℝ) ^ 2) :=
    fun t ↦ (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _
  have hBC : ∀ t : ℝ, 0 < t → ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      ‖resolventTransform ((c N : 𝕜) • X N ω).realSpectralMeasure z - e N‖ < t := by
    intro t ht
    have hfin : ∑' N : ℕ, P {ω | t ≤ ‖resolventTransform
        ((c N : 𝕜) • X N ω).realSpectralMeasure z - e N‖} ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (_root_.tsum_le_tsum (hdev t ht))
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun N ↦ ?_) (hsumm t)]
      · exact ENNReal.ofReal_ne_top
      · have : 0 ≤ z.im ^ 4 * t ^ 4 := by positivity
        positivity
    filter_upwards [ae_eventually_notMem hfin] with ω hω
    exact hω.mono fun N hN ↦ not_le.1 hN
  have hall : ∀ᵐ ω ∂P, ∀ j : ℕ, ∀ᶠ N : ℕ in atTop,
      ‖resolventTransform ((c N : 𝕜) • X N ω).realSpectralMeasure z - e N‖ <
        1 / ((j : ℝ) + 1) :=
    ae_all_iff.2 fun j ↦ hBC _ (by positivity)
  filter_upwards [hall] with ω hω
  have h0 : Tendsto (fun N : ℕ ↦ resolventTransform
      ((c N : 𝕜) • X N ω).realSpectralMeasure z - e N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    filter_upwards [hω j] with N hN
    rw [Real.dist_eq, sub_zero, abs_norm]
    exact hN.trans hj
  have := h0.add hmean
  rw [zero_add] at this
  exact this.congr fun N ↦ sub_add_cancel _ _

/-- **The spectral measure converges almost surely as soon as its mean Stieltjes transform
converges.** -/
theorem tendstoWeaklyAE_of_tendsto_integral_resolventTransform [IsProbabilityMeasure ν]
    (hX : ∀ N, AEMeasurable (X N) P) (hH : ∀ N, ∀ᵐ A ∂P.map (X N), A.IsHermitian)
    (hind : ∀ N, iIndepFun (fun (p : {p : Fin N × Fin N // p.1 ≤ p.2})
      (A : Matrix (Fin N) (Fin N) 𝕜) ↦ A p.1.1 p.1.2) (P.map (X N)))
    (hmean : ∀ z : ℂ, 0 < z.im → Tendsto (fun N : ℕ ↦ ∫ A, resolventTransform
      ((c N : 𝕜) • A).realSpectralMeasure z ∂P.map (X N)) atTop (𝓝 (resolventTransform ν z))) :
    TendstoWeaklyAE P (fun (N : ℕ) ω ↦ ((c N : 𝕜) • X N ω).realSpectralMeasure) atTop ν := by
  refine tendstoWeaklyAE_of_forall_ae_tendsto_resolventTransform ?_ fun z hz ↦
    ae_tendsto_resolventTransform_of_tendsto_integral_resolventTransform hX hH hind hz.ne'
      (hmean z hz)
  filter_upwards [eventually_ne_atTop 0] with N hN
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
  filter_upwards [ae_of_ae_map (hX N) (hH N)] with ω hω
  exact (hω.smul_ofReal _).isProbabilityMeasure_realSpectralMeasure

/-- **The spectral measure converges in probability as soon as its mean Stieltjes transform
converges**, for random matrices on a probability space. -/
theorem tendstoWeaklyInProbability_of_tendsto_integral_resolventTransform
    [IsProbabilityMeasure ν]
    (hX : ∀ N, AEMeasurable (X N) P) (hH : ∀ N, ∀ᵐ A ∂P.map (X N), A.IsHermitian)
    (hind : ∀ N, iIndepFun (fun (p : {p : Fin N × Fin N // p.1 ≤ p.2})
      (A : Matrix (Fin N) (Fin N) 𝕜) ↦ A p.1.1 p.1.2) (P.map (X N)))
    (hmean : ∀ z : ℂ, 0 < z.im → Tendsto (fun N : ℕ ↦ ∫ A, resolventTransform
      ((c N : 𝕜) • A).realSpectralMeasure z ∂P.map (X N)) atTop (𝓝 (resolventTransform ν z))) :
    TendstoWeaklyInProbability P (fun (N : ℕ) ω ↦ ((c N : 𝕜) • X N ω).realSpectralMeasure)
      atTop ν := by
  intro f
  rw [tendstoInMeasure_iff_dist]
  intro δ hδ
  have hW := tendsto_measure_le_abs_integral_sub_of_tendsto_integral_resolventTransform hH hind
    hmean f hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hW (fun N ↦ zero_le)
    fun N ↦ ?_
  simp only [Real.dist_eq]
  exact Measure.le_map_apply (hX N) {A : Matrix (Fin N) (Fin N) 𝕜 | δ ≤ |(∫ x, f x
    ∂((c N : 𝕜) • A).realSpectralMeasure) - ∫ x, f x ∂ν|}

/-- **The spectral measure converges in expectation as soon as its mean Stieltjes transform
converges**, for random matrices on a probability space. -/
theorem tendstoWeaklyInExpectation_of_tendsto_integral_resolventTransform
    [IsProbabilityMeasure ν]
    (hX : ∀ N, AEMeasurable (X N) P) (hH : ∀ N, ∀ᵐ A ∂P.map (X N), A.IsHermitian)
    (hind : ∀ N, iIndepFun (fun (p : {p : Fin N × Fin N // p.1 ≤ p.2})
      (A : Matrix (Fin N) (Fin N) 𝕜) ↦ A p.1.1 p.1.2) (P.map (X N)))
    (hmean : ∀ z : ℂ, 0 < z.im → Tendsto (fun N : ℕ ↦ ∫ A, resolventTransform
      ((c N : 𝕜) • A).realSpectralMeasure z ∂P.map (X N)) atTop (𝓝 (resolventTransform ν z))) :
    TendstoWeaklyInExpectation P (fun (N : ℕ) ω ↦ ((c N : 𝕜) • X N ω).realSpectralMeasure)
      atTop ν := by
  intro f
  refine (tendsto_integral_integral_of_tendsto_integral_resolventTransform hH hind hmean
    f).congr fun N ↦ ?_
  exact integral_map (hX N)
    (aestronglyMeasurable_integral_realSpectralMeasure (hH N) (c N) f.continuous)

end Space

end ProbabilityTheory
