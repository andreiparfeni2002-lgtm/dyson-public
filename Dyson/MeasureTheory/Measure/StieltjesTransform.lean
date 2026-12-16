/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.MeasureTheory.Measure.Empirical
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.ResolventTransform

/-!
# The Stieltjes transform of a measure on the real line

The Stieltjes transform of a finite measure `μ` on `ℝ` is the function

`s z = ∫ x, (x - z)⁻¹ ∂μ`

of a complex number `z` off the real axis. In mathlib it is `MeasureTheory.resolventTransform μ z`
with `μ : Measure ℝ` and `z : ℂ`. This file does not introduce a new definition: it is the theory
of that one, for measures on the real line.

## Main results

* `MeasureTheory.resolventTransform_eq_integral_inv_ofReal_sub`: the defining formula.
* `MeasureTheory.norm_resolventTransform_le`: `‖s z‖ ≤ μ univ / |z.im|`.
* `MeasureTheory.norm_resolventTransform_sub_le`: `s` is Lipschitz away from the real axis.
* `MeasureTheory.im_resolventTransform`: the imaginary part of `s z` is the integral of the
  Poisson kernel, so `s` maps the upper half plane to its closure
  (`MeasureTheory.im_resolventTransform_nonneg`).
* `MeasureTheory.resolventTransform_conj`: `s (conj z) = conj (s z)`.
* `MeasureTheory.tendsto_mul_resolventTransform`: `z * s z → -μ univ` along the imaginary axis.
* `MeasureTheory.resolventTransform_empirical`: the Stieltjes transform of an empirical measure
  is the average of the resolvents of the points.
* `MeasureTheory.tendsto_integral_mul_im_resolventTransform`: the Stieltjes inversion formula,
  `∫ f (x) * im (s (x + i ε)) dx → π * ∫ f dμ` as `ε → 0`, for bounded continuous `f`.
* `MeasureTheory.eq_of_resolventTransform_eq`: a finite measure is determined by its Stieltjes
  transform on the upper half plane.
* `MeasureTheory.exists_countable_forall_exists_finset_abs_integral_sub_lt`: the continuity
  theorem in quantitative form. The integral of a bounded continuous function against a
  probability measure `μ` is close to its integral against `ν` as soon as the Stieltjes
  transforms of `μ` and `ν` are close at finitely many points, taken from a countable set that
  does not depend on the function.
* `MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform`: probability
  measures converge weakly to a given probability measure `μ` if and only if their Stieltjes
  transforms converge to that of `μ` at every point of the upper half plane. The limit is part
  of the statement: that the transforms converge is not enough. Those of `dirac n` tend to `0`,
  and `dirac n` has no weak limit.

## Conventions and junk values

The sign convention is `(x - z)⁻¹`, as in Anderson–Guionnet–Zeitouni, Tao, Bai–Silverstein and
Erdős–Yau. With it, `s` maps the upper half plane to itself, for a finite measure that is not
zero; the transform of the zero measure is `0`.

`resolventTransform μ z` is defined for every `z`. For real `z` the integrand `(x - z)⁻¹` is read
with `0⁻¹ = 0`, and the value is `0` whenever the integrand is not integrable. Results that need a
meaningful value assume `z.im ≠ 0`.

## References

* Anderson, Guionnet, Zeitouni, *An introduction to random matrices*, Theorem 2.4.3 for
  inversion on intervals and Theorem 2.4.4 for convergence of measures via their transforms.
* Bai, Silverstein, *Spectral analysis of large dimensional random matrices*, Appendix B.2.
-/

@[expose] public section

open MeasureTheory Filter Topology Complex
open scoped ComplexConjugate BoundedContinuousFunction Real

/-! ### The resolvent of a real number -/

/-- For `z` off the real axis and `u` real, `u - z` is not zero. -/
theorem Complex.ofReal_sub_ne_zero {z : ℂ} (hz : z.im ≠ 0) (u : ℝ) : (u : ℂ) - z ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at him
  exact hz him

/-- For `z` off the real axis and `u` real, `(u - z)⁻¹` has norm at most `|z.im|⁻¹`. -/
theorem Complex.norm_inv_ofReal_sub_le {z : ℂ} (hz : z.im ≠ 0) (u : ℝ) :
    ‖((u : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ (abs_pos.mpr hz) ?_
  have h := Complex.abs_im_le_norm ((u : ℂ) - z)
  simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using h

/-! ### The Poisson kernel -/

/-- The integral of the Poisson kernel. -/
theorem Real.integral_poissonKernel (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ, ε / ((t - x) ^ 2 + ε ^ 2) = π := by
  have h1 := Measure.integral_comp_div (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) ε
  rw [integral_univ_inv_one_add_sq, abs_of_pos hε, smul_eq_mul] at h1
  have h2 := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun x : ℝ ↦ (1 + (x / ε) ^ 2)⁻¹) t
  have h3 : ∀ x : ℝ, ε / ((t - x) ^ 2 + ε ^ 2) = ε⁻¹ * (1 + ((x - t) / ε) ^ 2)⁻¹ := fun x ↦ by
    have : (t - x) ^ 2 + ε ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  simp_rw [h3, integral_const_mul, h2, h1]
  field_simp

theorem Real.integrable_poissonKernel (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Integrable fun x : ℝ ↦ ε / ((t - x) ^ 2 + ε ^ 2) := by
  by_contra h
  have := integral_undef h
  rw [Real.integral_poissonKernel t hε] at this
  exact Real.pi_ne_zero this

/-- Substitution `x = t + ε u` in an integral against the Poisson kernel. -/
theorem Real.integral_mul_poissonKernel (f : ℝ → ℝ) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ, f x * (ε / ((t - x) ^ 2 + ε ^ 2)) = ∫ u : ℝ, f (t + ε * u) * (1 + u ^ 2)⁻¹ := by
  have h1 := Measure.integral_comp_div (fun u : ℝ ↦ f (t + ε * u) * (ε⁻¹ * (1 + u ^ 2)⁻¹)) ε
  have h2 := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun x : ℝ ↦ f (t + ε * (x / ε)) * (ε⁻¹ * (1 + (x / ε) ^ 2)⁻¹)) t
  have h3 : ∀ x : ℝ, f x * (ε / ((t - x) ^ 2 + ε ^ 2)) =
      f (t + ε * ((x - t) / ε)) * (ε⁻¹ * (1 + ((x - t) / ε) ^ 2)⁻¹) := fun x ↦ by
    have : (t - x) ^ 2 + ε ^ 2 ≠ 0 := by positivity
    have hx : t + ε * ((x - t) / ε) = x := by field_simp; ring
    rw [hx]
    congr 1
    field_simp
    ring
  simp_rw [h3]
  rw [h2, h1, abs_of_pos hε, smul_eq_mul, ← integral_const_mul]
  congr 1
  funext u
  field_simp

/-! ### The kernel `(t - z)⁻²` -/

/-- The modulus of `(t - z)⁻²` is a multiple of the Poisson kernel. -/
theorem Complex.norm_inv_ofReal_sub_sq_eq {z : ℂ} (hz : z.im ≠ 0) (t : ℝ) :
    ‖(((t : ℂ) - z)⁻¹) ^ 2‖ = |z.im|⁻¹ * (|z.im| / ((z.re - t) ^ 2 + |z.im| ^ 2)) := by
  have h0 : 0 < |z.im| := abs_pos.2 hz
  rw [norm_pow, norm_inv, inv_pow, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
    sq_abs]
  have h1 : (t - z.re) * (t - z.re) + -z.im * -z.im ≠ 0 := by
    nlinarith [sq_nonneg (t - z.re), sq_pos_of_ne_zero hz]
  have h2 : (z.re - t) ^ 2 + z.im ^ 2 ≠ 0 := by
    nlinarith [sq_nonneg (z.re - t), sq_pos_of_ne_zero hz]
  field_simp
  ring

/-- `(t - z)⁻²` is integrable on the real line, for `z` off the real axis. -/
theorem Complex.integrable_inv_ofReal_sub_sq {z : ℂ} (hz : z.im ≠ 0) :
    Integrable fun t : ℝ ↦ (((t : ℂ) - z)⁻¹) ^ 2 := by
  have hc : Continuous fun t : ℝ ↦ (((t : ℂ) - z)⁻¹) ^ 2 :=
    ((Complex.continuous_ofReal.sub continuous_const).inv₀
      (Complex.ofReal_sub_ne_zero hz)).pow 2
  refine Integrable.mono' ((Real.integrable_poissonKernel z.re (abs_pos.2 hz)).const_mul
    |z.im|⁻¹) hc.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  exact (Complex.norm_inv_ofReal_sub_sq_eq hz t).le

/-- The integral of `|t - z|⁻²` over the real line is `π / |im z|`. -/
theorem Complex.integral_norm_inv_ofReal_sub_sq {z : ℂ} (hz : z.im ≠ 0) :
    ∫ t : ℝ, ‖(((t : ℂ) - z)⁻¹) ^ 2‖ = Real.pi / |z.im| := by
  simp_rw [Complex.norm_inv_ofReal_sub_sq_eq hz]
  rw [integral_const_mul, Real.integral_poissonKernel z.re (abs_pos.2 hz), inv_mul_eq_div]

/-- `(a - z)⁻¹ = ∫ t in (a, ∞), (t - z)⁻² dt`, for `z` off the real axis. -/
theorem Complex.integral_Ioi_inv_ofReal_sub_sq {z : ℂ} (hz : z.im ≠ 0) (a : ℝ) :
    ∫ t in Set.Ioi a, (((t : ℂ) - z)⁻¹) ^ 2 = ((a : ℂ) - z)⁻¹ := by
  have hne : ∀ t : ℝ, (t : ℂ) - z ≠ 0 := Complex.ofReal_sub_ne_zero hz
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ -((t : ℂ) - z)⁻¹) ((((t : ℂ) - z)⁻¹) ^ 2) t :=
    fun t ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) - z) 1 t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).sub_const z
      have h2 := (h1.inv (hne t)).neg
      convert h2 using 1
      field_simp
  have htend : Tendsto (fun t : ℝ ↦ -((t : ℂ) - z)⁻¹) atTop (𝓝 0) := by
    rw [← neg_zero]
    refine Tendsto.neg (tendsto_inv₀_cobounded.comp ?_)
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun t ↦ ?_) (tendsto_atTop_add_const_right atTop (-‖z‖) tendsto_id)
    have h := norm_sub_norm_le (t : ℂ) z
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    simp only [id]
    linarith [le_abs_self t]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := a)
    (hderiv a).continuousAt.continuousWithinAt (fun t _ ↦ hderiv t)
    (Complex.integrable_inv_ofReal_sub_sq hz).integrableOn htend
  rw [h]
  simp

namespace MeasureTheory

variable {μ ν : Measure ℝ} {z : ℂ}

/-! ### The defining formula -/

/-- The Stieltjes transform of a measure on the real line: `s z = ∫ x, (x - z)⁻¹ ∂μ`. -/
theorem resolventTransform_eq_integral_inv_ofReal_sub (μ : Measure ℝ) (z : ℂ) :
    resolventTransform μ z = ∫ x, ((x : ℂ) - z)⁻¹ ∂μ := by
  simp [resolventTransform_apply, resolvent, Ring.inverse_eq_inv']

/-- Off the real axis, the integrand of the Stieltjes transform is integrable against a finite
measure. -/
theorem integrable_inv_ofReal_sub [IsFiniteMeasure μ] (hz : z.im ≠ 0) :
    Integrable (fun x : ℝ ↦ ((x : ℂ) - z)⁻¹) μ :=
  Integrable.of_bound
    ((Complex.continuous_ofReal.sub continuous_const).inv₀
      fun x ↦ Complex.ofReal_sub_ne_zero hz x).aestronglyMeasurable
    |z.im|⁻¹ (Eventually.of_forall fun x ↦ Complex.norm_inv_ofReal_sub_le hz x)

/-- The Stieltjes transform of an empirical measure is the average of the resolvents of the
points. This holds for every `z`. -/
theorem resolventTransform_empirical {ι : Type*} [Fintype ι] (x : ι → ℝ) (z : ℂ) :
    resolventTransform (Measure.empirical x) z =
      (Fintype.card ι : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - z)⁻¹ := by
  rw [resolventTransform_eq_integral_inv_ofReal_sub, Measure.integral_empirical,
    Complex.real_smul]
  push_cast
  rfl

/-! ### Bounds and symmetry -/

/-- `‖s z‖ ≤ μ univ / |z.im|`. -/
theorem norm_resolventTransform_le (μ : Measure ℝ) [IsFiniteMeasure μ] (hz : z.im ≠ 0) :
    ‖resolventTransform μ z‖ ≤ μ.real Set.univ / |z.im| := by
  rw [resolventTransform_eq_integral_inv_ofReal_sub, div_eq_inv_mul]
  exact norm_integral_le_of_norm_le_const
    (Eventually.of_forall fun x ↦ Complex.norm_inv_ofReal_sub_le hz x)

/-- The Stieltjes transform is Lipschitz away from the real axis:
`‖s z - s w‖ ≤ ‖z - w‖ * μ univ / (|z.im| * |w.im|)`. -/
theorem norm_resolventTransform_sub_le (μ : Measure ℝ) [IsFiniteMeasure μ] {z w : ℂ}
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    ‖resolventTransform μ z - resolventTransform μ w‖ ≤
      ‖z - w‖ * (|z.im|⁻¹ * |w.im|⁻¹) * μ.real Set.univ := by
  rw [resolventTransform_eq_integral_inv_ofReal_sub, resolventTransform_eq_integral_inv_ofReal_sub,
    ← integral_sub (integrable_inv_ofReal_sub hz) (integrable_inv_ofReal_sub hw)]
  refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun t ↦ ?_)
  have hz' := Complex.ofReal_sub_ne_zero hz t
  have hw' := Complex.ofReal_sub_ne_zero hw t
  have h1 : ((t : ℂ) - z)⁻¹ - ((t : ℂ) - w)⁻¹ = (z - w) * (((t : ℂ) - z)⁻¹ * ((t : ℂ) - w)⁻¹) := by
    field_simp
    ring
  rw [h1, norm_mul, norm_mul]
  gcongr
  · exact Complex.norm_inv_ofReal_sub_le hz t
  · exact Complex.norm_inv_ofReal_sub_le hw t

/-- The imaginary part of the Stieltjes transform is the integral of the Poisson kernel. -/
theorem im_resolventTransform (μ : Measure ℝ) [IsFiniteMeasure μ] (hz : z.im ≠ 0) :
    (resolventTransform μ z).im = ∫ x, z.im / ((x - z.re) ^ 2 + z.im ^ 2) ∂μ := by
  rw [resolventTransform_eq_integral_inv_ofReal_sub]
  refine (integral_im (integrable_inv_ofReal_sub hz)).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [RCLike.im_to_complex, Complex.inv_im, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub, neg_neg]
  ring_nf

/-- The real part of the Stieltjes transform. -/
theorem re_resolventTransform (μ : Measure ℝ) [IsFiniteMeasure μ] (hz : z.im ≠ 0) :
    (resolventTransform μ z).re = ∫ x, (x - z.re) / ((x - z.re) ^ 2 + z.im ^ 2) ∂μ := by
  rw [resolventTransform_eq_integral_inv_ofReal_sub]
  refine (integral_re (integrable_inv_ofReal_sub hz)).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [RCLike.re_to_complex, Complex.inv_re, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub]
  ring_nf

/-- The Stieltjes transform maps the upper half plane to its closure. -/
theorem im_resolventTransform_nonneg (μ : Measure ℝ) [IsFiniteMeasure μ] (hz : 0 < z.im) :
    0 ≤ (resolventTransform μ z).im := by
  rw [im_resolventTransform μ hz.ne']
  exact integral_nonneg fun x ↦ by positivity

/-- The Stieltjes transform of a nonzero measure maps the upper half plane to itself. -/
theorem im_resolventTransform_pos [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hz : 0 < z.im) :
    0 < (resolventTransform μ z).im := by
  rw [im_resolventTransform μ hz.ne']
  have hint : Integrable (fun x : ℝ ↦ z.im / ((x - z.re) ^ 2 + z.im ^ 2)) μ := by
    refine ((integrable_inv_ofReal_sub (μ := μ) hz.ne').im).congr
      (Eventually.of_forall fun x ↦ ?_)
    simp only [RCLike.im_to_complex, Complex.inv_im, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub, neg_neg]
    ring_nf
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x ↦ by positivity) hint]
  have hsupp : Function.support (fun x : ℝ ↦ z.im / ((x - z.re) ^ 2 + z.im ^ 2)) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (by positivity : 0 < z.im / ((x - z.re) ^ 2 + z.im ^ 2)).ne'
  rw [hsupp]
  exact Measure.measure_univ_pos.mpr hμ

/-- `s (conj z) = conj (s z)`. -/
theorem resolventTransform_conj (μ : Measure ℝ) (z : ℂ) :
    resolventTransform μ (conj z) = conj (resolventTransform μ z) := by
  simp_rw [resolventTransform_eq_integral_inv_ofReal_sub, ← integral_conj, map_inv₀, map_sub,
    Complex.conj_ofReal]

/-! ### Regularity and behaviour at infinity -/

/-- Off the real axis the Stieltjes transform is differentiable, with derivative
`∫ x, (x - z)⁻¹ ^ 2 ∂μ`. -/
theorem hasDerivAt_resolventTransform_of_im_ne_zero (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hz : z.im ≠ 0) :
    HasDerivAt (resolventTransform μ) (∫ x, ((x : ℂ) - z)⁻¹ ^ 2 ∂μ) z := by
  have h := hasDerivAt_resolventTransform (μ := μ) z (by
    rintro ⟨x, -, rfl⟩
    exact hz (by simp))
  simpa [resolvent, Ring.inverse_eq_inv'] using h

/-- `z * s z → -μ univ` as `z → ∞` along the imaginary axis. -/
theorem tendsto_mul_resolventTransform (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun y : ℝ ↦ (y * I) * resolventTransform μ (y * I)) atTop
      (𝓝 (-(μ.real Set.univ : ℂ))) := by
  have hbound : ∀ {y : ℝ}, 0 < y → ∀ x : ℝ, ‖((x : ℂ) - y * I)⁻¹‖ ≤ y⁻¹ := fun {y} hy x ↦ by
    have him : ((y : ℂ) * I).im = y := by simp
    have h := Complex.norm_inv_ofReal_sub_le (z := (y : ℂ) * I) (by rw [him]; exact hy.ne') x
    rwa [him, abs_of_pos hy] at h
  have hlim : Tendsto (fun y : ℝ ↦ ∫ x : ℝ, (y * I) * ((x : ℂ) - y * I)⁻¹ ∂μ) atTop
      (𝓝 (∫ _ : ℝ, (-1 : ℂ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun y ↦ by
        refine Measurable.aestronglyMeasurable ?_
        fun_prop
    · filter_upwards [eventually_gt_atTop 0] with y hy
      refine Eventually.of_forall fun x ↦ ?_
      calc ‖(y : ℂ) * I * ((x : ℂ) - y * I)⁻¹‖ = y * ‖((x : ℂ) - y * I)⁻¹‖ := by
            rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_of_nonneg hy.le]
        _ ≤ y * y⁻¹ := by gcongr; exact hbound hy x
        _ = 1 := mul_inv_cancel₀ hy.ne'
    · refine Eventually.of_forall fun x ↦ ?_
      have h0 : Tendsto (fun y : ℝ ↦ (x : ℂ) * ((x : ℂ) - y * I)⁻¹) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_
          (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul |x|)
        filter_upwards [eventually_gt_atTop 0] with y hy
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        gcongr
        exact hbound hy x
      have h1 : Tendsto (fun y : ℝ ↦ -1 + (x : ℂ) * ((x : ℂ) - y * I)⁻¹) atTop (𝓝 (-1)) := by
        simpa using h0.const_add (-1)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with y hy
      have hne : (x : ℂ) - y * I ≠ 0 := Complex.ofReal_sub_ne_zero (by simpa using hy.ne') x
      field_simp
      ring
  have hfin : ∫ _ : ℝ, (-1 : ℂ) ∂μ = -(μ.real Set.univ : ℂ) := by
    simp
  rw [← hfin]
  refine hlim.congr fun y ↦ ?_
  rw [resolventTransform_eq_integral_inv_ofReal_sub, integral_const_mul]

/-! ### The Stieltjes transform determines the measure -/

theorem continuous_inv_one_add_sq : Continuous fun u : ℝ ↦ (1 + u ^ 2)⁻¹ := by
  have h : Continuous fun u : ℝ ↦ 1 + u ^ 2 := by fun_prop
  exact h.inv₀ fun u ↦ by positivity

/-- Integrating a bounded continuous function against the imaginary part of the Stieltjes
transform at height `ε` amounts to smoothing the function by the Cauchy kernel of width `ε`. -/
theorem integral_mul_im_resolventTransform (μ : Measure ℝ) [IsFiniteMeasure μ] (f : ℝ →ᵇ ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ, f x * (resolventTransform μ (x + ε * Complex.I)).im =
      ∫ t, (∫ u : ℝ, f (t + ε * u) * (1 + u ^ 2)⁻¹) ∂μ := by
  have him : ∀ x : ℝ, (resolventTransform μ (x + ε * Complex.I)).im =
      ∫ t, ε / ((t - x) ^ 2 + ε ^ 2) ∂μ := fun x ↦ by
    rw [im_resolventTransform μ (by simp [hε.ne'])]
    simp
  have hden : Continuous fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 + ε ^ 2 := by fun_prop
  have hK : Continuous fun p : ℝ × ℝ ↦ f p.2 * (ε / ((p.1 - p.2) ^ 2 + ε ^ 2)) :=
    (f.continuous.comp continuous_snd).mul
      (continuous_const.div hden fun p ↦ by
        have : 0 < (p.1 - p.2) ^ 2 + ε ^ 2 := by positivity
        exact this.ne')
  have hbound : ∀ t x : ℝ, ‖f x * (ε / ((t - x) ^ 2 + ε ^ 2))‖ ≤
      ‖f‖ * (ε / ((t - x) ^ 2 + ε ^ 2)) := fun t x ↦ by
    rw [norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ε / ((t - x) ^ 2 + ε ^ 2))]
    gcongr
    exact f.norm_coe_le_norm x
  have hint : Integrable (Function.uncurry fun t x : ℝ ↦ f x * (ε / ((t - x) ^ 2 + ε ^ 2)))
      (μ.prod volume) := by
    refine (integrable_prod_iff hK.aestronglyMeasurable).2 ⟨Eventually.of_forall fun t ↦ ?_, ?_⟩
    · exact ((Real.integrable_poissonKernel t hε).const_mul ‖f‖).mono'
        (hK.comp (Continuous.prodMk_right t)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ hbound t x)
    · refine Integrable.mono' (integrable_const (‖f‖ * π))
        (hK.norm.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
        (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ norm_nonneg _)]
      calc ∫ x, ‖f x * (ε / ((t - x) ^ 2 + ε ^ 2))‖
          ≤ ∫ x, ‖f‖ * (ε / ((t - x) ^ 2 + ε ^ 2)) :=
            integral_mono_of_nonneg (Eventually.of_forall fun x ↦ norm_nonneg _)
              ((Real.integrable_poissonKernel t hε).const_mul _)
              (Eventually.of_forall fun x ↦ hbound t x)
        _ = ‖f‖ * π := by rw [integral_const_mul, Real.integral_poissonKernel t hε]
  simp_rw [him, ← integral_const_mul]
  rw [← integral_integral_swap hint]
  simp_rw [Real.integral_mul_poissonKernel f _ hε]

/-- **The Stieltjes inversion formula**, in weak form: for bounded continuous `f`,
`∫ f (x) * im (s (x + i ε)) dx → π * ∫ f dμ` as `ε → 0` from above.
Anderson–Guionnet–Zeitouni, Theorem 2.4.3, gives the interval form at continuity points. -/
theorem tendsto_integral_mul_im_resolventTransform (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ →ᵇ ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, f x * (resolventTransform μ (x + ε * Complex.I)).im)
      (𝓝[>] 0) (𝓝 (π * ∫ t, f t ∂μ)) := by
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∫ t, (∫ u : ℝ, f (t + ε * u) * (1 + u ^ 2)⁻¹) ∂μ =
      ∫ x : ℝ, f x * (resolventTransform μ (x + ε * Complex.I)).im :=
    eventually_mem_nhdsWithin.mono fun ε hε ↦ (integral_mul_im_resolventTransform μ f hε).symm
  refine Tendsto.congr' hev ?_
  have hbound : ∀ (ε t u : ℝ), ‖f (t + ε * u) * (1 + u ^ 2)⁻¹‖ ≤ ‖f‖ * (1 + u ^ 2)⁻¹ :=
    fun ε t u ↦ by
      rw [norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + u ^ 2)⁻¹)]
      gcongr
      exact f.norm_coe_le_norm _
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖ * π) ?_ ?_
    (integrable_const _) ?_
  · refine Eventually.of_forall fun ε ↦ ?_
    have hc : Continuous fun p : ℝ × ℝ ↦ f (p.1 + ε * p.2) * (1 + p.2 ^ 2)⁻¹ :=
      (f.continuous.comp (by fun_prop)).mul (continuous_inv_one_add_sq.comp continuous_snd)
    exact (hc.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
  · refine Eventually.of_forall fun ε ↦ Eventually.of_forall fun t ↦ ?_
    calc ‖∫ u, f (t + ε * u) * (1 + u ^ 2)⁻¹‖ ≤ ∫ u, ‖f‖ * (1 + u ^ 2)⁻¹ :=
          norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
            (Eventually.of_forall fun u ↦ hbound ε t u)
      _ = ‖f‖ * π := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
  · refine Eventually.of_forall fun t ↦ ?_
    have hlim : Tendsto (fun ε : ℝ ↦ ∫ u, f (t + ε * u) * (1 + u ^ 2)⁻¹) (𝓝[>] 0)
        (𝓝 (∫ u, f t * (1 + u ^ 2)⁻¹)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖f‖ * (1 + u ^ 2)⁻¹)
        ?_ ?_ (integrable_inv_one_add_sq.const_mul _) ?_
      · refine Eventually.of_forall fun ε ↦ Continuous.aestronglyMeasurable ?_
        exact (f.continuous.comp (by fun_prop)).mul continuous_inv_one_add_sq
      · exact Eventually.of_forall fun ε ↦ Eventually.of_forall fun u ↦ hbound ε t u
      · refine Eventually.of_forall fun u ↦ ?_
        have hc : Tendsto (fun ε : ℝ ↦ t + ε * u) (𝓝[>] 0) (𝓝 t) := by
          have hcont : Continuous fun ε : ℝ ↦ t + ε * u := by fun_prop
          simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        exact ((f.continuous.tendsto t).comp hc).mul_const _
    rwa [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm] at hlim

/-- **A finite measure is determined by its Stieltjes transform** on the upper half plane.
This follows from the Stieltjes inversion formula, Anderson–Guionnet–Zeitouni Theorem 2.4.3. -/
theorem eq_of_resolventTransform_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ z : ℂ, 0 < z.im → resolventTransform μ z = resolventTransform ν z) : μ = ν := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have hμ := tendsto_integral_mul_im_resolventTransform μ f
  have hν := tendsto_integral_mul_im_resolventTransform ν f
  have heq : (fun ε : ℝ ↦ ∫ x : ℝ, f x * (resolventTransform μ (x + ε * Complex.I)).im)
      =ᶠ[𝓝[>] 0] fun ε : ℝ ↦ ∫ x : ℝ, f x * (resolventTransform ν (x + ε * Complex.I)).im :=
    eventually_mem_nhdsWithin.mono fun ε hε ↦ by
      have hε' : (0 : ℝ) < ε := hε
      have hx : ∀ x : ℝ, resolventTransform μ (x + ε * Complex.I) =
          resolventTransform ν (x + ε * Complex.I) := fun x ↦ h _ (by simpa using hε')
      simp_rw [hx]
  exact mul_left_cancel₀ Real.pi_ne_zero (tendsto_nhds_unique (hμ.congr' heq) hν)

/-! ### Convergence of the Stieltjes transform implies weak convergence -/

/-- Smoothing a uniformly continuous bounded function by the Cauchy kernel of a small width
changes it by little, uniformly. -/
theorem exists_forall_abs_integral_mul_inv_one_add_sq_sub_le (g : ℝ →ᵇ ℝ)
    (hg : UniformContinuous g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ℕ, ∀ t : ℝ,
      |(∫ u : ℝ, g (t + ((p : ℝ) + 1)⁻¹ * u) * (1 + u ^ 2)⁻¹) - π * g t| ≤ δ := by
  have hπ := Real.pi_pos
  obtain ⟨ρ, hρ, hρg⟩ := Metric.uniformContinuous_iff.1 hg (δ / (2 * π)) (by positivity)
  -- a bound for the oscillation of `g`
  have hosc : ∀ x y : ℝ, |g x - g y| ≤ δ / (2 * π) + 2 * ‖g‖ * min 1 (|x - y| / ρ) := by
    intro x y
    have hn : 0 ≤ 2 * ‖g‖ * min 1 (|x - y| / ρ) := by positivity
    rcases lt_or_ge |x - y| ρ with h | h
    · have := hρg (by rwa [Real.dist_eq])
      rw [Real.dist_eq] at this
      linarith
    · have h1 : min 1 (|x - y| / ρ) = 1 := min_eq_left ((one_le_div hρ).2 h)
      have h2 : |g x - g y| ≤ ‖g‖ + ‖g‖ :=
        (abs_sub _ _).trans (add_le_add (g.norm_coe_le_norm x) (g.norm_coe_le_norm y))
      rw [h1]
      have : 0 < δ / (2 * π) := by positivity
      linarith
  -- the tail term tends to `0`
  have hK := integrable_inv_one_add_sq
  have hKc := continuous_inv_one_add_sq
  have hK0 : ∀ u : ℝ, 0 ≤ (1 + u ^ 2)⁻¹ := fun u ↦ by positivity
  have hlim : Tendsto (fun p : ℕ ↦ ∫ u : ℝ, min 1 (((p : ℝ) + 1)⁻¹ * |u| / ρ) * (1 + u ^ 2)⁻¹)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _u : ℝ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun u : ℝ ↦ (1 + u ^ 2)⁻¹)
      (fun p ↦ ?_) hK (fun p ↦ Eventually.of_forall fun u ↦ ?_)
      (Eventually.of_forall fun u ↦ ?_)
    · exact (Continuous.mul (by fun_prop) hKc).aestronglyMeasurable
    · rw [norm_mul, Real.norm_of_nonneg (hK0 u), Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (hK0 u) (min_le_left _ _)
    · have h1 : Tendsto (fun p : ℕ ↦ ((p : ℝ) + 1)⁻¹ * |u| / ρ) atTop (𝓝 (0 * |u| / ρ)) :=
        ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
          tendsto_natCast_atTop_atTop)).mul_const _).div_const _
      have h2 := (tendsto_const_nhds (x := (1 : ℝ))).min h1
      have h3 := h2.mul_const ((1 + u ^ 2)⁻¹)
      simpa using h3
  have hev := (hlim.const_mul (2 * ‖g‖)).eventually_lt_const
    (show 2 * ‖g‖ * 0 < δ / 2 by rw [mul_zero]; positivity)
  obtain ⟨p, hp⟩ := hev.exists
  refine ⟨p, fun t ↦ ?_⟩
  set ε : ℝ := ((p : ℝ) + 1)⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  have hgm : ∀ t : ℝ, AEStronglyMeasurable (fun u : ℝ ↦ g (t + ε * u) * (1 + u ^ 2)⁻¹) :=
    fun t ↦ ((g.continuous.comp (by fun_prop)).mul hKc).aestronglyMeasurable
  have hgi : Integrable fun u : ℝ ↦ g (t + ε * u) * (1 + u ^ 2)⁻¹ := by
    refine (hK.const_mul ‖g‖).mono' (hgm t) (Eventually.of_forall fun u ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hK0 u)]
    exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm _) (hK0 u)
  have hmi : Integrable fun u : ℝ ↦ min 1 (ε * |u| / ρ) * (1 + u ^ 2)⁻¹ := by
    refine hK.mono' (Continuous.mul (by fun_prop) hKc).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hK0 u), Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (hK0 u) (min_le_left _ _)
  have hsub : (∫ u : ℝ, g (t + ε * u) * (1 + u ^ 2)⁻¹) - π * g t =
      ∫ u : ℝ, (g (t + ε * u) - g t) * (1 + u ^ 2)⁻¹ := by
    have e1 : (fun u : ℝ ↦ (g (t + ε * u) - g t) * (1 + u ^ 2)⁻¹) =
        fun u : ℝ ↦ g (t + ε * u) * (1 + u ^ 2)⁻¹ - g t * (1 + u ^ 2)⁻¹ := by
      funext u
      ring
    rw [e1, integral_sub hgi (hK.const_mul _), integral_const_mul, integral_univ_inv_one_add_sq,
      mul_comm π]
  rw [hsub]
  have hbd : Integrable fun u : ℝ ↦
      δ / (2 * π) * (1 + u ^ 2)⁻¹ + 2 * ‖g‖ * (min 1 (ε * |u| / ρ) * (1 + u ^ 2)⁻¹) :=
    (hK.const_mul _).add (hmi.const_mul _)
  rw [← Real.norm_eq_abs]
  calc ‖∫ u : ℝ, (g (t + ε * u) - g t) * (1 + u ^ 2)⁻¹‖
      ≤ ∫ u : ℝ, (δ / (2 * π) * (1 + u ^ 2)⁻¹ +
          2 * ‖g‖ * (min 1 (ε * |u| / ρ) * (1 + u ^ 2)⁻¹)) := by
        refine norm_integral_le_of_norm_le hbd (Eventually.of_forall fun u ↦ ?_)
        rw [norm_mul, Real.norm_of_nonneg (hK0 u), Real.norm_eq_abs]
        have h := hosc (t + ε * u) t
        have e2 : |t + ε * u - t| = ε * |u| := by
          rw [add_sub_cancel_left, abs_mul, abs_of_pos hε0]
        rw [e2] at h
        calc |g (t + ε * u) - g t| * (1 + u ^ 2)⁻¹
            ≤ (δ / (2 * π) + 2 * ‖g‖ * min 1 (ε * |u| / ρ)) * (1 + u ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right h (hK0 u)
          _ = _ := by ring
    _ = δ / 2 + 2 * ‖g‖ * ∫ u : ℝ, min 1 (ε * |u| / ρ) * (1 + u ^ 2)⁻¹ := by
        rw [integral_add (hK.const_mul _) (hmi.const_mul _), integral_const_mul,
          integral_const_mul, integral_univ_inv_one_add_sq]
        field_simp
    _ ≤ δ := by linarith

/-- A point of a countable grid in the upper half plane: `k / (m + 1) + i / (p + 1)`. -/
private noncomputable def gridPoint (q : ℤ × ℕ × ℕ) : ℂ :=
  (((q.1 : ℝ) / ((q.2.1 : ℝ) + 1) : ℝ) : ℂ) + ((((q.2.2 : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I

private theorem gridPoint_im (q : ℤ × ℕ × ℕ) : (gridPoint q).im = ((q.2.2 : ℝ) + 1)⁻¹ := by
  rw [gridPoint]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.I_re, mul_one, mul_zero, add_zero, zero_add]

/-- The quantitative continuity theorem for a function that vanishes outside `[-R, R]`. The
integral of `g` against `μ` is compared with the integral of its smoothing by the Cauchy kernel
of a small width `ε`, which is an integral of `g` against the imaginary part of the Stieltjes
transform at height `ε`; that transform is Lipschitz, so it is controlled on `[-R, R]` by its
values on a finite grid. -/
private theorem exists_finset_of_eq_zero_of_lt_abs (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (g : ℝ →ᵇ ℝ) (R : ℕ) (hgR : ∀ x : ℝ, (R : ℝ) < |x| → g x = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Z : Finset (ℤ × ℕ × ℕ)) (η : ℝ), 0 < η ∧ ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
      (∀ q ∈ Z, ‖resolventTransform μ (gridPoint q) - resolventTransform ν (gridPoint q)‖ < η) →
      |∫ x, g x ∂μ - ∫ x, g x ∂ν| < δ := by
  classical
  have hπ := Real.pi_pos
  have hgc : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_Icc (a := -(R : ℝ)) (b := R)) fun x hx ↦ hgR x (by
      by_contra h
      exact hx (Set.mem_Icc.2 (abs_le.1 (not_lt.1 h))))
  have hgu : UniformContinuous g := hgc.uniformContinuous_of_continuous g.continuous
  obtain ⟨p, hp⟩ := exists_forall_abs_integral_mul_inv_one_add_sq_sub_le g hgu
    (δ := π * δ / 4) (by positivity)
  set ε : ℝ := ((p : ℝ) + 1)⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  set B : ℝ := ‖g‖ * (2 * R) + 1 with hB
  have hB0 : 0 < B := by positivity
  set θ : ℝ := π * δ / (8 * B) with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < θ * ε ^ 2 / 2 by positivity)
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨(Finset.Icc (-((R : ℤ) * ((m : ℤ) + 1))) ((R : ℤ) * ((m : ℤ) + 1))).image
    fun k : ℤ ↦ (k, m, p), θ, hθ0, fun μ hμ hclose ↦ ?_⟩
  -- the smoothed function
  set Q : ℝ → ℝ := fun t ↦ ∫ u : ℝ, g (t + ε * u) * (1 + u ^ 2)⁻¹ with hQ
  have hQm : StronglyMeasurable Q := by
    have hF : Continuous fun q : ℝ × ℝ ↦ g (q.1 + ε * q.2) * (1 + q.2 ^ 2)⁻¹ :=
      (g.continuous.comp (by fun_prop)).mul (continuous_inv_one_add_sq.comp continuous_snd)
    exact hF.stronglyMeasurable.integral_prod_right
  have hQb : ∀ t, |Q t - π * g t| ≤ π * δ / 4 := hp
  have hsm : ∀ μ' : Measure ℝ, IsProbabilityMeasure μ' →
      |(∫ t, Q t ∂μ') - π * ∫ t, g t ∂μ'| ≤ π * δ / 4 := by
    intro μ' hμ'
    have hQi : Integrable Q μ' := by
      refine Integrable.of_bound hQm.aestronglyMeasurable (π * ‖g‖ + π * δ / 4)
        (Eventually.of_forall fun t ↦ ?_)
      have h1 := hQb t
      have h2 : |π * g t| ≤ π * ‖g‖ := by
        rw [abs_mul, abs_of_pos hπ]
        exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm t) hπ.le
      rw [Real.norm_eq_abs]
      have h3 : |Q t| ≤ |Q t - π * g t| + |π * g t| := by
        have := abs_add_le (Q t - π * g t) (π * g t)
        rwa [sub_add_cancel] at this
      linarith
    rw [← integral_const_mul, ← integral_sub hQi ((g.integrable μ').const_mul π),
      ← Real.norm_eq_abs]
    have := norm_integral_le_of_norm_le_const (μ := μ') (C := π * δ / 4)
      (f := fun t ↦ Q t - π * g t) (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs]
        exact hQb t)
    rwa [probReal_univ, mul_one] at this
  -- the Stieltjes transform along the line of height `ε`
  have him : ∀ x : ℝ, ((x : ℂ) + (ε : ℂ) * Complex.I).im = ε := fun x ↦ by simp
  have hcont : ∀ μ' : Measure ℝ, IsProbabilityMeasure μ' →
      Continuous fun x : ℝ ↦ resolventTransform μ' ((x : ℂ) + (ε : ℂ) * Complex.I) := by
    intro μ' hμ'
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    have h := (hasDerivAt_resolventTransform_of_im_ne_zero μ'
      (z := (x : ℂ) + (ε : ℂ) * Complex.I) (by rw [him]; exact hε0.ne')).continuousAt
    exact ContinuousAt.comp (g := resolventTransform μ') h (by fun_prop)
  have hint : ∀ μ' : Measure ℝ, IsProbabilityMeasure μ' → Integrable fun x : ℝ ↦
      g x * (resolventTransform μ' ((x : ℂ) + (ε : ℂ) * Complex.I)).im := by
    intro μ' hμ'
    exact (g.continuous.mul
      (Complex.continuous_im.comp (hcont μ' hμ'))).integrable_of_hasCompactSupport hgc.mul_right
  have hid : ∀ μ' : Measure ℝ, IsProbabilityMeasure μ' → ∫ t, Q t ∂μ' =
      ∫ x : ℝ, g x * (resolventTransform μ' ((x : ℂ) + (ε : ℂ) * Complex.I)).im :=
    fun μ' hμ' ↦ (integral_mul_im_resolventTransform μ' g hε0).symm
  -- the two transforms are close on the segment
  have hsup : ∀ x ∈ Set.Icc (-(R : ℝ)) R,
      ‖resolventTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I) -
        resolventTransform ν ((x : ℂ) + (ε : ℂ) * Complex.I)‖ ≤ 2 * θ := by
    intro x hx
    set k : ℤ := ⌊x * ((m : ℝ) + 1)⌋ with hk
    have hk1 : (k : ℝ) ≤ x * ((m : ℝ) + 1) := Int.floor_le _
    have hk2 : x * ((m : ℝ) + 1) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hkmem : k ∈ Finset.Icc (-((R : ℤ) * ((m : ℤ) + 1))) ((R : ℤ) * ((m : ℤ) + 1)) := by
      rw [Finset.mem_Icc]
      constructor
      · rw [hk, Int.le_floor]
        push_cast
        nlinarith [hx.1]
      · have : (k : ℝ) ≤ (((R : ℤ) * ((m : ℤ) + 1) : ℤ) : ℝ) := by
          push_cast
          nlinarith [hx.2]
        exact_mod_cast this
    have hq : gridPoint (k, m, p) = (((k : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) + (ε : ℂ) * Complex.I :=
      rfl
    have hcl := hclose (k, m, p) (Finset.mem_image.2 ⟨k, hkmem, rfl⟩)
    rw [hq] at hcl
    have hdist : |x - (k : ℝ) / ((m : ℝ) + 1)| ≤ 1 / ((m : ℝ) + 1) := by
      have e : x - (k : ℝ) / ((m : ℝ) + 1) = (x * ((m : ℝ) + 1) - k) / ((m : ℝ) + 1) := by
        field_simp
      rw [e, abs_div, abs_of_pos hm0]
      gcongr
      rw [abs_le]
      constructor <;> linarith
    have hlip : ∀ μ' : Measure ℝ, IsProbabilityMeasure μ' →
        ‖resolventTransform μ' ((x : ℂ) + (ε : ℂ) * Complex.I) -
          resolventTransform μ' ((((k : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) + (ε : ℂ) * Complex.I)‖ ≤
          θ / 2 := by
      intro μ' hμ'
      have h := norm_resolventTransform_sub_le μ' (z := (x : ℂ) + (ε : ℂ) * Complex.I)
        (w := (((k : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) + (ε : ℂ) * Complex.I)
        (by rw [him]; exact hε0.ne') (by rw [him]; exact hε0.ne')
      rw [him, him, probReal_univ, mul_one, add_sub_add_right_eq_sub, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0] at h
      refine h.trans ?_
      have h1 : |x - (k : ℝ) / ((m : ℝ) + 1)| * (ε⁻¹ * ε⁻¹) ≤
          1 / ((m : ℝ) + 1) * (ε⁻¹ * ε⁻¹) :=
        mul_le_mul_of_nonneg_right hdist (by positivity)
      have h2 : 1 / ((m : ℝ) + 1) * (ε⁻¹ * ε⁻¹) ≤ θ * ε ^ 2 / 2 * (ε⁻¹ * ε⁻¹) :=
        mul_le_mul_of_nonneg_right hm.le (by positivity)
      have h3 : θ * ε ^ 2 / 2 * (ε⁻¹ * ε⁻¹) = θ / 2 := by
        field_simp
      linarith
    have e : resolventTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I) -
        resolventTransform ν ((x : ℂ) + (ε : ℂ) * Complex.I) =
        (resolventTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I) -
          resolventTransform μ ((((k : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) + (ε : ℂ) * Complex.I)) +
        (resolventTransform μ ((((k : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) + (ε : ℂ) * Complex.I) -
          resolventTransform ν ((((k : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) + (ε : ℂ) * Complex.I)) -
        (resolventTransform ν ((x : ℂ) + (ε : ℂ) * Complex.I) -
          resolventTransform ν ((((k : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) + (ε : ℂ) * Complex.I)) := by
      ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := norm_add_le
      (resolventTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I) -
        resolventTransform μ ((((k : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) + (ε : ℂ) * Complex.I))
      (resolventTransform μ ((((k : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) + (ε : ℂ) * Complex.I) -
        resolventTransform ν ((((k : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) + (ε : ℂ) * Complex.I))
    linarith [hlip μ hμ, hlip ν inferInstance]
  -- the middle term
  have hmid : |(∫ t, Q t ∂μ) - ∫ t, Q t ∂ν| ≤ π * δ / 4 := by
    rw [hid μ hμ, hid ν inferInstance, ← integral_sub (hint μ hμ) (hint ν inferInstance)]
    have hzero : ∀ x : ℝ, x ∉ Set.Icc (-(R : ℝ)) R →
        g x * (resolventTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I)).im -
          g x * (resolventTransform ν ((x : ℂ) + (ε : ℂ) * Complex.I)).im = 0 := by
      intro x hx
      have : g x = 0 := hgR x (by
        by_contra h
        exact hx (Set.mem_Icc.2 (abs_le.1 (not_lt.1 h))))
      rw [this, zero_mul, zero_mul, sub_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← Real.norm_eq_abs]
    have hbound : ∀ x ∈ Set.Icc (-(R : ℝ)) R,
        ‖g x * (resolventTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I)).im -
          g x * (resolventTransform ν ((x : ℂ) + (ε : ℂ) * Complex.I)).im‖ ≤ ‖g‖ * (2 * θ) := by
      intro x hx
      rw [← mul_sub, norm_mul, ← Complex.sub_im]
      exact mul_le_mul (g.norm_coe_le_norm x)
        ((Complex.abs_im_le_norm _).trans (hsup x hx)) (norm_nonneg _) (norm_nonneg _)
    have h := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ))
      (s := Set.Icc (-(R : ℝ)) R) (by simp) hbound
    refine h.trans ?_
    rw [Real.volume_real_Icc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) R])]
    have e : ‖g‖ * (2 * θ) * ((R : ℝ) - -(R : ℝ)) = (‖g‖ * (2 * R)) * (2 * θ) := by ring
    rw [e]
    have h1 : ‖g‖ * (2 * R) * (2 * θ) ≤ B * (2 * θ) :=
      mul_le_mul_of_nonneg_right (by rw [hB]; linarith) (by positivity)
    have h2 : B * (2 * θ) = π * δ / 4 := by
      rw [hθ]
      field_simp
      ring
    linarith
  have h1 := hsm μ hμ
  have h2 := hsm ν inferInstance
  have hdec : π * ((∫ x, g x ∂μ) - ∫ x, g x ∂ν) =
      -((∫ t, Q t ∂μ) - π * ∫ t, g t ∂μ) + ((∫ t, Q t ∂μ) - ∫ t, Q t ∂ν) +
        ((∫ t, Q t ∂ν) - π * ∫ t, g t ∂ν) := by ring
  have h3 : |π * ((∫ x, g x ∂μ) - ∫ x, g x ∂ν)| ≤ 3 * (π * δ / 4) := by
    rw [hdec]
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le (-((∫ t, Q t ∂μ) - π * ∫ t, g t ∂μ)) ((∫ t, Q t ∂μ) - ∫ t, Q t ∂ν)
    rw [abs_neg] at this
    linarith
  rw [abs_mul, abs_of_pos hπ] at h3
  by_contra hcon
  have := mul_le_mul_of_nonneg_left (not_lt.1 hcon) hπ.le
  nlinarith [mul_pos hπ hδ]

/-- **Convergence of Stieltjes transforms implies weak convergence, quantitatively.** There is a
countable set `D` of points of the upper half plane such that, for a probability measure `ν`, a
bounded continuous function `f` and `δ > 0`, the integral of `f` against a probability measure
`μ` is within `δ` of its integral against `ν` as soon as the Stieltjes transforms of `μ` and `ν`
are close enough at finitely many points of `D`. -/
theorem exists_countable_forall_exists_finset_abs_integral_sub_lt :
    ∃ D : Set ℂ, D.Countable ∧ (∀ z ∈ D, 0 < z.im) ∧
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (f : ℝ →ᵇ ℝ) (δ : ℝ), 0 < δ →
        ∃ (Z : Finset ℂ) (η : ℝ), ↑Z ⊆ D ∧ 0 < η ∧ ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
          (∀ z ∈ Z, ‖resolventTransform μ z - resolventTransform ν z‖ < η) →
          |∫ x, f x ∂μ - ∫ x, f x ∂ν| < δ := by
  classical
  refine ⟨Set.range gridPoint, Set.countable_range _, ?_, ?_⟩
  · rintro z ⟨q, rfl⟩
    rw [gridPoint_im]
    positivity
  intro ν hν f δ hδ
  -- cutoff functions
  have hnorm : ∀ (R : ℕ) (x : ℝ), ‖max 0 (min 1 ((R : ℝ) + 1 - |x|))‖ ≤ 1 := fun R x ↦ by
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  let φ : ℕ → ℝ →ᵇ ℝ := fun R ↦ BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ max 0 (min 1 ((R : ℝ) + 1 - |x|))) (by fun_prop) 1 (hnorm R)
  have hφ : ∀ R x, φ R x = max 0 (min 1 ((R : ℝ) + 1 - |x|)) := fun R x ↦ rfl
  have hφ0 : ∀ R x, 0 ≤ φ R x := fun R x ↦ by
    rw [hφ]
    exact le_max_left _ _
  have hφ1 : ∀ R x, φ R x ≤ 1 := fun R x ↦ by
    rw [hφ]
    exact max_le zero_le_one (min_le_left _ _)
  have hφin : ∀ (R : ℕ) (x : ℝ), |x| ≤ R → φ R x = 1 := fun R x hx ↦ by
    rw [hφ, min_eq_left (by linarith), max_eq_right zero_le_one]
  have hφout : ∀ (R : ℕ) (x : ℝ), ((R + 1 : ℕ) : ℝ) < |x| → φ R x = 0 := fun R x hx ↦ by
    push_cast at hx
    rw [hφ, min_eq_right (by linarith), max_eq_left (by linarith)]
  have hlim : Tendsto (fun R : ℕ ↦ ∫ x, φ R x ∂ν) atTop (𝓝 1) := by
    have h1 : (1 : ℝ) = ∫ _x : ℝ, (1 : ℝ) ∂ν := by simp
    rw [h1]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun R ↦ (φ R).continuous.aestronglyMeasurable) (integrable_const _)
      (fun R ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (hφ0 R x)]
      exact hφ1 R x
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈|x|⌉₊] with R hR
      exact (hφin R x ((Nat.le_ceil _).trans (Nat.cast_le.2 hR))).symm
  set δ' : ℝ := δ / (1 + 3 * ‖f‖) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  obtain ⟨R, hR⟩ := ((tendsto_order.1 hlim).1 (1 - δ') (by linarith)).exists
  obtain ⟨Z₁, η₁, hη₁, h₁⟩ := exists_finset_of_eq_zero_of_lt_abs ν (φ R) (R + 1) (hφout R) hδ'0
  obtain ⟨Z₂, η₂, hη₂, h₂⟩ := exists_finset_of_eq_zero_of_lt_abs ν (f * φ R) (R + 1)
    (fun x hx ↦ by rw [mul_apply, hφout R x hx, mul_zero]) hδ'0
  refine ⟨(Z₁ ∪ Z₂).image gridPoint, min η₁ η₂, ?_, lt_min hη₁ hη₂, fun μ hμ hclose ↦ ?_⟩
  · intro z hz
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    exact ⟨q, rfl⟩
  have hc₁ := h₁ μ hμ fun q hq ↦ (hclose _ (Finset.mem_image_of_mem _
    (Finset.mem_union_left _ hq))).trans_le (min_le_left _ _)
  have hc₂ := h₂ μ hμ fun q hq ↦ (hclose _ (Finset.mem_image_of_mem _
    (Finset.mem_union_right _ hq))).trans_le (min_le_right _ _)
  -- the part of `f` away from the origin
  have htail : ∀ μ' : Measure ℝ, IsProbabilityMeasure μ' →
      |(∫ x, f x ∂μ') - ∫ x, (f * φ R) x ∂μ'| ≤ ‖f‖ * (1 - ∫ x, φ R x ∂μ') := by
    intro μ' hμ'
    rw [← integral_sub (f.integrable μ') ((f * φ R).integrable μ'), ← Real.norm_eq_abs]
    have hb : Integrable (fun x ↦ ‖f‖ * (1 - φ R x)) μ' :=
      ((integrable_const _).sub ((φ R).integrable μ')).const_mul _
    refine (norm_integral_le_of_norm_le hb (Eventually.of_forall fun x ↦ ?_)).trans (le_of_eq ?_)
    · rw [mul_apply]
      have e : f x - f x * φ R x = f x * (1 - φ R x) := by ring
      rw [e, norm_mul, Real.norm_of_nonneg (sub_nonneg.2 (hφ1 R x))]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (sub_nonneg.2 (hφ1 R x))
    · rw [integral_const_mul, integral_sub (integrable_const _) ((φ R).integrable μ'),
        integral_const, probReal_univ, one_smul]
  have ht₁ := htail μ hμ
  have ht₂ := htail ν hν
  have hf0 : 0 ≤ ‖f‖ := norm_nonneg _
  have hφμ : 1 - ∫ x, φ R x ∂μ ≤ 2 * δ' := by
    have := (abs_lt.1 hc₁).1
    linarith
  have hφν : 1 - ∫ x, φ R x ∂ν ≤ δ' := by linarith
  have hdec : (∫ x, f x ∂μ) - ∫ x, f x ∂ν =
      ((∫ x, f x ∂μ) - ∫ x, (f * φ R) x ∂μ) + ((∫ x, (f * φ R) x ∂μ) - ∫ x, (f * φ R) x ∂ν) -
        ((∫ x, f x ∂ν) - ∫ x, (f * φ R) x ∂ν) := by ring
  rw [hdec]
  have ha := abs_sub ((∫ x, f x ∂μ) - ∫ x, (f * φ R) x ∂μ +
    ((∫ x, (f * φ R) x ∂μ) - ∫ x, (f * φ R) x ∂ν)) ((∫ x, f x ∂ν) - ∫ x, (f * φ R) x ∂ν)
  have hb := abs_add_le ((∫ x, f x ∂μ) - ∫ x, (f * φ R) x ∂μ)
    ((∫ x, (f * φ R) x ∂μ) - ∫ x, (f * φ R) x ∂ν)
  have hm₁ : ‖f‖ * (1 - ∫ x, φ R x ∂μ) ≤ ‖f‖ * (2 * δ') := mul_le_mul_of_nonneg_left hφμ hf0
  have hm₂ : ‖f‖ * (1 - ∫ x, φ R x ∂ν) ≤ ‖f‖ * δ' := mul_le_mul_of_nonneg_left hφν hf0
  have hfin : δ' * (1 + 3 * ‖f‖) = δ := by
    rw [hδ']
    field_simp
  linarith

/-- **The continuity theorem for the Stieltjes transform**: probability measures on the real line
converge weakly to a probability measure `μ` if and only if their Stieltjes transforms converge to
that of `μ` at every point of the upper half plane.

The limit `μ` is given. Convergence of the transforms to some function gives only vague
convergence to a measure of mass at most `1`: the transforms of `dirac n` tend to `0`.
For sequences see Anderson–Guionnet–Zeitouni, Theorem 2.4.4 (a) and (b). In (b), if the
limit measure has mass one, vague convergence implies weak convergence. -/
theorem ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform {γ : Type*} {F : Filter γ}
    {μs : γ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} :
    Tendsto μs F (𝓝 μ) ↔ ∀ z : ℂ, 0 < z.im →
      Tendsto (fun i ↦ resolventTransform (μs i : Measure ℝ) z) F
        (𝓝 (resolventTransform (μ : Measure ℝ) z)) := by
  constructor
  · intro h z hz
    let g : ℝ →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : ℝ ↦ ((x : ℂ) - z)⁻¹)
      ((Complex.continuous_ofReal.sub continuous_const).inv₀
        fun x ↦ Complex.ofReal_sub_ne_zero hz.ne' x) |z.im|⁻¹
      (fun x ↦ Complex.norm_inv_ofReal_sub_le hz.ne' x)
    have := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 h g
    simp_rw [resolventTransform_eq_integral_inv_ofReal_sub]
    exact this
  · intro h
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨D, -, hD, hDf⟩ := exists_countable_forall_exists_finset_abs_integral_sub_lt
    obtain ⟨Z, η, hZ, hη, hZη⟩ := hDf (μ : Measure ℝ) f δ hδ
    have hev : ∀ᶠ i in F, ∀ z ∈ Z, ‖resolventTransform (μs i : Measure ℝ) z -
        resolventTransform (μ : Measure ℝ) z‖ < η := by
      rw [Filter.eventually_all_finset]
      intro z hz
      exact (Metric.tendsto_nhds.1 (h z (hD z (hZ hz))) η hη).mono fun i hi ↦ by
        rwa [dist_eq_norm] at hi
    filter_upwards [hev] with i hi
    rw [Real.dist_eq]
    exact hZη _ inferInstance hi

/-- For a probability measure on `[0, ∞)` with Stieltjes transform `s`, the function
`z * s z + 1 = ∫ x / (x - z) ∂μ` has nonnegative imaginary part in the upper half plane. -/
theorem im_mul_resolventTransform_add_one_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (z * resolventTransform μ z + 1).im := by
  have hint : Integrable (fun x : ℝ ↦ ((x : ℂ) - z)⁻¹) μ := integrable_inv_ofReal_sub hz.ne'
  have h1 : z * resolventTransform μ z + 1 = ∫ x : ℝ, (z * ((x : ℂ) - z)⁻¹ + 1) ∂μ := by
    rw [integral_add (hint.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul, ← resolventTransform_eq_integral_inv_ofReal_sub]
  have hint' : Integrable (fun x : ℝ ↦ z * ((x : ℂ) - z)⁻¹ + 1) μ :=
    (hint.const_mul _).add (integrable_const _)
  rw [h1, ← RCLike.im_to_complex, ← integral_im hint']
  refine integral_nonneg_of_ae ?_
  have hae : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [measure_eq_zero_iff_ae_notMem] at hμ
    filter_upwards [hμ] with x hx
    simpa using hx
  filter_upwards [hae] with x hx
  have hne : (x : ℂ) - z ≠ 0 := Complex.ofReal_sub_ne_zero hz.ne' x
  have h2 : z * ((x : ℂ) - z)⁻¹ + 1 = (x : ℂ) * ((x : ℂ) - z)⁻¹ := by
    field_simp
    ring
  simp only [Pi.zero_apply, RCLike.im_to_complex]
  rw [h2, Complex.im_ofReal_mul]
  refine mul_nonneg hx ?_
  rw [Complex.inv_im]
  have : 0 < Complex.normSq ((x : ℂ) - z) := Complex.normSq_pos.2 hne
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg]
  positivity

end MeasureTheory
