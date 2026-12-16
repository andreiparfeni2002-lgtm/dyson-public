/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.MeasureTheory.Measure.StieltjesTransform
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Moments.Variance

/-!
# The semicircle distribution

The semicircle distribution with mean `m` and variance `v` is the probability measure on `ℝ` with
density

`(2 π v)⁻¹ * √(4 v - (x - m) ^ 2)`

on the interval `[m - 2 √v, m + 2 √v]`, and `0` outside it. With `m = 0` and `v = 1` it is the
limit of the spectral measures of Wigner matrices divided by `√N`.

## Main definitions

* `ProbabilityTheory.semicirclePDFReal m v`: the density, as a function `ℝ → ℝ`.
* `ProbabilityTheory.semicirclePDF m v`: the density, as a function `ℝ → ℝ≥0∞`.
* `ProbabilityTheory.semicircle m v`: the semicircle distribution, a measure on `ℝ`.

## Main results

* `ProbabilityTheory.isProbabilityMeasure_semicircle`: it is a probability measure.
* `ProbabilityTheory.semicircle_apply_compl_Icc`: it is carried by `[m - 2 √v, m + 2 √v]`.
* `ProbabilityTheory.integral_pow_two_mul_semicircle`: the even moments of the standard semicircle
  distribution are the Catalan numbers. The odd moments vanish
  (`ProbabilityTheory.integral_pow_two_mul_add_one_semicircle`), and the mean is `m`.
* `ProbabilityTheory.resolventTransform_semicircle_sq_add`: its Stieltjes transform `s` solves
  `s z ^ 2 + z * s z + 1 = 0`.
* `ProbabilityTheory.eq_resolventTransform_semicircle`: it is the only solution with positive
  imaginary part, for `z` in the upper half plane.
* `ProbabilityTheory.sub_resolventTransform_semicircle_mul`: the identity behind every stability
  estimate for that equation.

## Conventions and junk values

The parameters are the mean and the variance, as for mathlib's `gaussianReal`; the radius of the
support is `2 √v`. The variance is a nonnegative real number, and for `v = 0` the distribution is
the Dirac mass at `m`.

The density is written with `Real.sqrt`, which is `0` on negative numbers, so
`semicirclePDFReal m v x = 0` outside the support with no case distinction. For `v = 0` the
function `semicirclePDFReal m 0` is identically `0` and is not the density of anything.

## References

* Anderson, Guionnet, Zeitouni, *An introduction to random matrices*, Section 2.1.1 for the
  moments and (2.4.6)–(2.4.7) for the Stieltjes transform.
* Tao, *Topics in random matrix theory*, Section 2.4.
-/

@[expose] public section

open MeasureTheory Real Set
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### The density -/

/-- The density of the semicircle distribution with mean `m` and variance `v`. -/
noncomputable def semicirclePDFReal (m : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  (2 * π * v)⁻¹ * √(4 * v - (x - m) ^ 2)

/-- The density of the semicircle distribution, with values in `ℝ≥0∞`. -/
noncomputable def semicirclePDF (m : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (semicirclePDFReal m v x)

theorem semicirclePDFReal_nonneg (m : ℝ) (v : ℝ≥0) (x : ℝ) : 0 ≤ semicirclePDFReal m v x := by
  unfold semicirclePDFReal
  positivity

@[fun_prop]
theorem continuous_semicirclePDFReal (m : ℝ) (v : ℝ≥0) : Continuous (semicirclePDFReal m v) := by
  unfold semicirclePDFReal
  fun_prop

@[fun_prop]
theorem measurable_semicirclePDF (m : ℝ) (v : ℝ≥0) : Measurable (semicirclePDF m v) :=
  (continuous_semicirclePDFReal m v).measurable.ennreal_ofReal

/-- The density vanishes outside `[m - 2 √v, m + 2 √v]`. -/
theorem semicirclePDFReal_eq_zero (m : ℝ) (v : ℝ≥0) {x : ℝ}
    (hx : x ∉ Icc (m - 2 * √v) (m + 2 * √v)) : semicirclePDFReal m v x = 0 := by
  have hs : (2 * √(v : ℝ)) ^ 2 = 4 * v := by rw [mul_pow, Real.sq_sqrt v.coe_nonneg]; norm_num
  have h0 : 0 ≤ 2 * √(v : ℝ) := by positivity
  rw [semicirclePDFReal, Real.sqrt_eq_zero_of_nonpos, mul_zero]
  simp only [mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx <;> nlinarith

/-- The density in terms of the rescaled variable `(x - m) / (2 √v)`. -/
theorem semicirclePDFReal_eq (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    semicirclePDFReal m v x = (π * √v)⁻¹ * √(1 - ((x - m) / (2 * √v)) ^ 2) := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 hv'
  have h4 : 4 * (v : ℝ) - (x - m) ^ 2 = (2 * √v) ^ 2 * (1 - ((x - m) / (2 * √v)) ^ 2) := by
    field_simp
    nlinarith [Real.sq_sqrt hv'.le]
  rw [semicirclePDFReal, h4, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  generalize √(1 - ((x - m) / (2 * √(v : ℝ))) ^ 2) = X
  have hπ := Real.pi_pos
  calc (2 * π * (v : ℝ))⁻¹ * (2 * √v * X) = (2 * π * √(v : ℝ) ^ 2)⁻¹ * (2 * √v * X) := by
        rw [Real.sq_sqrt hv'.le]
    _ = (π * √v)⁻¹ * X := by field_simp

theorem integrable_sqrt_one_sub_sq : Integrable fun t : ℝ ↦ √(1 - t ^ 2) := by
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht ↦ ?_
  refine Real.sqrt_eq_zero_of_nonpos ?_
  simp only [mem_Icc, not_and_or, not_le] at ht
  rcases ht with ht | ht <;> nlinarith

/-- The area of the unit half disc. -/
theorem integral_sqrt_one_sub_sq_univ : ∫ t : ℝ, √(1 - t ^ 2) = π / 2 := by
  rw [← integral_sqrt_one_sub_sq]
  refine (intervalIntegral.integral_eq_integral_of_support_subset fun t ht ↦ ?_).symm
  have h : 0 < 1 - t ^ 2 := by
    by_contra h
    exact ht (Real.sqrt_eq_zero_of_nonpos (not_lt.1 h))
  constructor <;> nlinarith

theorem hasCompactSupport_semicirclePDFReal (m : ℝ) (v : ℝ≥0) :
    HasCompactSupport (semicirclePDFReal m v) :=
  HasCompactSupport.intro isCompact_Icc fun _ hx ↦ semicirclePDFReal_eq_zero m v hx

theorem integrable_semicirclePDFReal (m : ℝ) (v : ℝ≥0) : Integrable (semicirclePDFReal m v) :=
  (continuous_semicirclePDFReal m v).integrable_of_hasCompactSupport
    (hasCompactSupport_semicirclePDFReal m v)

/-- The density times a continuous function is integrable. -/
theorem integrable_semicirclePDFReal_mul (m : ℝ) (v : ℝ≥0) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable fun x ↦ semicirclePDFReal m v x * g x :=
  ((continuous_semicirclePDFReal m v).mul hg).integrable_of_hasCompactSupport
    (hasCompactSupport_semicirclePDFReal m v).mul_right

/-- The density integrates to `1` when the variance is not zero. -/
theorem integral_semicirclePDFReal_eq_one (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, semicirclePDFReal m v x = 1 := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 hv'
  simp_rw [semicirclePDFReal_eq m hv, integral_const_mul]
  have h1 : ∫ x : ℝ, √(1 - ((x - m) / (2 * √v)) ^ 2) = (2 * √v) * (π / 2) := by
    have := Measure.integral_comp_div (fun y : ℝ ↦ √(1 - (y - m / (2 * √v)) ^ 2)) (2 * √(v : ℝ))
    simp only [smul_eq_mul, abs_of_pos (show 0 < 2 * √(v : ℝ) by positivity)] at this
    rw [integral_sub_right_eq_self (fun y : ℝ ↦ √(1 - y ^ 2)),
      integral_sqrt_one_sub_sq_univ] at this
    rw [← this]
    congr 1
    funext x
    rw [sub_div]
  rw [h1]
  have hπ := Real.pi_pos
  field_simp

theorem lintegral_semicirclePDF_eq_one (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ x, semicirclePDF m v x = 1 := by
  unfold semicirclePDF
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_semicirclePDFReal m v)
    (ae_of_all _ (semicirclePDFReal_nonneg m v)), integral_semicirclePDFReal_eq_one m hv,
    ENNReal.ofReal_one]

/-! ### The measure -/

/-- The **semicircle distribution** with mean `m` and variance `v`. For `v = 0` it is the Dirac
mass at `m`. -/
noncomputable def semicircle (m : ℝ) (v : ℝ≥0) : Measure ℝ :=
  if v = 0 then Measure.dirac m else volume.withDensity (semicirclePDF m v)

theorem semicircle_of_var_ne_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    semicircle m v = volume.withDensity (semicirclePDF m v) := ite_eq_right hv

@[simp]
theorem semicircle_zero_var (m : ℝ) : semicircle m 0 = Measure.dirac m := ite_eq_left rfl

/-- The semicircle distribution with positive variance has no atom. -/
theorem semicircle_apply_singleton (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    semicircle m v {x} = 0 := by
  rw [semicircle_of_var_ne_zero m hv]
  exact withDensity_absolutelyContinuous _ _ Real.volume_singleton

instance isProbabilityMeasure_semicircle (m : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (semicircle m v) := by
  by_cases hv : v = 0
  · rw [hv, semicircle_zero_var]
    infer_instance
  · rw [semicircle_of_var_ne_zero m hv]
    exact ⟨by simp [lintegral_semicirclePDF_eq_one m hv]⟩

/-- The semicircle distribution is carried by the interval `[m - 2 √v, m + 2 √v]`. -/
theorem semicircle_apply_compl_Icc (m : ℝ) (v : ℝ≥0) :
    semicircle m v (Icc (m - 2 * √v) (m + 2 * √v))ᶜ = 0 := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [semicircle_of_var_ne_zero m hv, withDensity_apply _ measurableSet_Icc.compl]
    refine (setLIntegral_congr_fun measurableSet_Icc.compl fun x hx ↦ ?_).trans lintegral_zero
    simp [semicirclePDF, semicirclePDFReal_eq_zero m v hx]

/-- Integrals against the semicircle distribution, in terms of the density. -/
theorem integral_semicircle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) (f : ℝ → E) :
    ∫ x, f x ∂semicircle m v = ∫ x, semicirclePDFReal m v x • f x := by
  rw [semicircle_of_var_ne_zero m hv, integral_withDensity_eq_integral_toReal_smul
    (measurable_semicirclePDF m v) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp [semicirclePDF, ENNReal.toReal_ofReal (semicirclePDFReal_nonneg m v _)]

/-! ### Affine images -/

/-- The density of a translated semicircle distribution. -/
theorem semicirclePDFReal_add (m : ℝ) (v : ℝ≥0) (x y : ℝ) :
    semicirclePDFReal (m + y) v (x + y) = semicirclePDFReal m v x := by
  simp [semicirclePDFReal]

/-- The density of a rescaled semicircle distribution. The variance `w` of the image is a
parameter, with `w = c ^ 2 * v` as a hypothesis. -/
theorem semicirclePDFReal_const_mul (m : ℝ) {v w : ℝ≥0} (hv : v ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (hw : (w : ℝ) = c ^ 2 * v) (x : ℝ) :
    semicirclePDFReal (c * m) w (c * x) = |c|⁻¹ * semicirclePDFReal m v x := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hc' : |c| ≠ 0 := abs_ne_zero.2 hc
  have hπ := Real.pi_pos
  have h1 : 4 * (c ^ 2 * (v : ℝ)) - (c * x - c * m) ^ 2 = c ^ 2 * (4 * v - (x - m) ^ 2) := by ring
  simp only [semicirclePDFReal]
  rw [hw, h1, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← sq_abs c]
  field_simp

/-- The image of a semicircle distribution by a translation is a semicircle distribution. -/
theorem semicircle_map_add_const (m : ℝ) (v : ℝ≥0) (y : ℝ) :
    (semicircle m v).map (· + y) = semicircle (m + y) v := by
  by_cases hv : v = 0
  · subst hv
    rw [semicircle_zero_var, semicircle_zero_var, Measure.map_dirac' (measurable_add_const y)]
  ext s hs
  rw [Measure.map_apply (measurable_add_const y) hs, semicircle_of_var_ne_zero m hv,
    semicircle_of_var_ne_zero _ hv, withDensity_apply _ (measurable_add_const y hs),
    withDensity_apply _ hs, ← lintegral_indicator (measurable_add_const y hs),
    ← lintegral_indicator hs,
    ← lintegral_add_right_eq_self (s.indicator (semicirclePDF (m + y) v)) y]
  congr 1
  funext x
  simp only [Set.indicator, semicirclePDF, semicirclePDFReal_add]
  rfl

/-- The image of a semicircle distribution by a multiplication is a semicircle distribution. -/
theorem semicircle_map_const_mul (m : ℝ) (v : ℝ≥0) (c : ℝ) :
    (semicircle m v).map (c * ·) = semicircle (c * m) (⟨c ^ 2, sq_nonneg c⟩ * v) := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ≥0, w = ⟨c ^ 2, sq_nonneg c⟩ * v := ⟨_, rfl⟩
  have hwcoe : (w : ℝ) = c ^ 2 * v := by
    rw [hw]
    rfl
  rw [← hw]
  by_cases hv : v = 0
  · have hw0 : w = 0 := by
      rw [← NNReal.coe_eq_zero, hwcoe, hv]
      simp
    rw [hv, hw0, semicircle_zero_var, semicircle_zero_var,
      Measure.map_dirac' (measurable_const_mul c)]
  by_cases hc : c = 0
  · have hw0 : w = 0 := by
      rw [← NNReal.coe_eq_zero, hwcoe, hc]
      simp
    rw [hw0, hc, semicircle_zero_var]
    simp
  have hw0 : w ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_eq_zero, hwcoe]
    exact mul_ne_zero (pow_ne_zero 2 hc) (by exact_mod_cast hv)
  ext s hs
  have hmeas : Measurable (s.indicator (semicirclePDF (c * m) w)) :=
    (measurable_semicirclePDF _ _).indicator hs
  have key : ∀ x, ((c * ·) ⁻¹' s).indicator (semicirclePDF m v) x = ENNReal.ofReal |c| *
      s.indicator (semicirclePDF (c * m) w) (c * x) := fun x ↦ by
    by_cases hx : c * x ∈ s
    · rw [Set.indicator_of_mem (by exact hx), Set.indicator_of_mem hx, semicirclePDF,
        semicirclePDF, ← ENNReal.ofReal_mul (abs_nonneg c),
        semicirclePDFReal_const_mul m hv hc hwcoe, ← mul_assoc,
        mul_inv_cancel₀ (abs_ne_zero.2 hc), one_mul]
    · rw [Set.indicator_of_notMem (by exact hx), Set.indicator_of_notMem hx, mul_zero]
  rw [Measure.map_apply (measurable_const_mul c) hs, semicircle_of_var_ne_zero m hv,
    semicircle_of_var_ne_zero _ hw0, withDensity_apply _ (measurable_const_mul c hs),
    withDensity_apply _ hs, ← lintegral_indicator (measurable_const_mul c hs),
    ← lintegral_indicator hs]
  simp_rw [key]
  have h2 : ∫⁻ a, s.indicator (semicirclePDF (c * m) w) (c * a) =
      ENNReal.ofReal |c⁻¹| * ∫⁻ a, s.indicator (semicirclePDF (c * m) w) a := by
    rw [← lintegral_map hmeas (measurable_const_mul c), Real.map_volume_mul_left hc,
      lintegral_smul_measure, smul_eq_mul]
  have h3 : ∫⁻ a, ENNReal.ofReal |c| * s.indicator (semicirclePDF (c * m) w) (c * a) =
      ENNReal.ofReal |c| * ∫⁻ a, s.indicator (semicirclePDF (c * m) w) (c * a) :=
    lintegral_const_mul _ (hmeas.comp (measurable_const_mul c))
  rw [h3, h2, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg c), ← abs_mul, mul_inv_cancel₀ hc,
    abs_one, ENNReal.ofReal_one, one_mul]

/-- Every semicircle distribution is the image of the standard one by an affine map. -/
theorem semicircle_eq_map (m : ℝ) (v : ℝ≥0) :
    semicircle m v = (semicircle 0 1).map fun x ↦ √(v : ℝ) * x + m := by
  have hv : (⟨√(v : ℝ) ^ 2, sq_nonneg _⟩ * 1 : ℝ≥0) = v := by
    refine NNReal.eq ?_
    change √(v : ℝ) ^ 2 * 1 = v
    rw [mul_one, Real.sq_sqrt v.coe_nonneg]
  have h1 := semicircle_map_const_mul 0 1 √(v : ℝ)
  rw [mul_zero, hv] at h1
  have h2 := semicircle_map_add_const 0 v m
  rw [zero_add] at h2
  rw [← h2, ← h1, Measure.map_map (measurable_add_const m) (measurable_const_mul _)]
  rfl

/-- Integrals against a semicircle distribution, in terms of the standard one. -/
theorem integral_semicircle_eq_integral_standard {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m : ℝ) (v : ℝ≥0) {f : ℝ → E} (hf : Continuous f) :
    ∫ x, f x ∂semicircle m v = ∫ x, f (√(v : ℝ) * x + m) ∂semicircle 0 1 := by
  rw [semicircle_eq_map m v, integral_map (by fun_prop) hf.aestronglyMeasurable]

/-! ### Moments -/

/-- The odd moments of a centred semicircle distribution vanish. -/
theorem integral_pow_two_mul_add_one_semicircle (v : ℝ≥0) (k : ℕ) :
    ∫ x, x ^ (2 * k + 1) ∂semicircle 0 v = 0 := by
  by_cases hv : v = 0
  · simp [hv]
  rw [integral_semicircle 0 hv]
  have h := Measure.integral_comp_mul_left
    (fun x : ℝ ↦ semicirclePDFReal 0 v x • x ^ (2 * k + 1)) (-1)
  have hodd : ∀ x : ℝ, semicirclePDFReal 0 v (-1 * x) • (-1 * x) ^ (2 * k + 1) =
      -(semicirclePDFReal 0 v x • x ^ (2 * k + 1)) := fun x ↦ by
    simp [semicirclePDFReal, Odd.neg_pow (n := 2 * k + 1) ⟨k, rfl⟩]
  simp_rw [hodd, integral_neg] at h
  simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul] at h
  linarith

theorem integral_id_semicircle (m : ℝ) (v : ℝ≥0) : ∫ x, x ∂semicircle m v = m := by
  by_cases hv : v = 0
  · simp [hv]
  have hshift : ∀ x, semicirclePDFReal m v x = semicirclePDFReal 0 v (x - m) := fun x ↦ by
    simp [semicirclePDFReal]
  have h0 : ∫ y, semicirclePDFReal 0 v y * y = 0 := by
    simpa [integral_semicircle 0 hv] using integral_pow_two_mul_add_one_semicircle v 0
  rw [integral_semicircle m hv]
  simp_rw [smul_eq_mul, hshift]
  have h := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun y : ℝ ↦ semicirclePDFReal 0 v y * (y + m)) m
  simp only [sub_add_cancel] at h
  rw [h]
  simp_rw [mul_add]
  have hint : Integrable fun y : ℝ ↦ semicirclePDFReal 0 v y * y :=
    integrable_semicirclePDFReal_mul 0 v continuous_id
  rw [integral_add hint ((integrable_semicirclePDFReal 0 v).mul_const m), h0, integral_mul_const,
    integral_semicirclePDFReal_eq_one 0 hv]
  ring

/-! ### The even moments of the standard semicircle distribution -/

/-- The density of the standard semicircle distribution. -/
theorem semicirclePDFReal_zero_one (x : ℝ) :
    semicirclePDFReal 0 1 x = (2 * π)⁻¹ * √(4 - x ^ 2) := by
  simp [semicirclePDFReal]

/-- The density of the standard semicircle distribution vanishes outside `(-2, 2)`. -/
theorem semicirclePDFReal_zero_one_eq_zero {x : ℝ} (hx : x ∉ Ioo (-2 : ℝ) 2) :
    semicirclePDFReal 0 1 x = 0 := by
  rw [semicirclePDFReal_zero_one, Real.sqrt_eq_zero_of_nonpos, mul_zero]
  simp only [mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with hx | hx <;> nlinarith

/-- The derivative of `(4 - x ^ 2) * √(4 - x ^ 2)` inside `(-2, 2)`. -/
theorem hasDerivAt_four_sub_sq_mul_sqrt {x : ℝ} (hx : x ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt (fun x : ℝ ↦ (4 - x ^ 2) * √(4 - x ^ 2)) (-(3 * x * √(4 - x ^ 2))) x := by
  have hpos : 0 < 4 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h1 : HasDerivAt (fun x : ℝ ↦ 4 - x ^ 2) (-(2 * x)) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_sub 4
  have h2 := h1.sqrt hpos.ne'
  have h3 := h1.mul h2
  refine h3.congr_deriv ?_
  have hs : √(4 - x ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq : √(4 - x ^ 2) ^ 2 = 4 - x ^ 2 := Real.sq_sqrt hpos.le
  field_simp
  rw [hsq]
  ring

/-- A continuous function on the real line that vanishes outside `(-2, 2)` and is there the
derivative of a function continuous on `[-2, 2]` with equal values at the endpoints has integral
zero. -/
private theorem integral_eq_zero_of_hasDerivAt_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {H f : ℝ → E} (hH : ContinuousOn H (Icc (-2) 2))
    (hderiv : ∀ x ∈ Ioo (-2 : ℝ) 2, HasDerivAt H (f x) x) (hf : Continuous f)
    (hsupp : ∀ x, x ∉ Ioo (-2 : ℝ) 2 → f x = 0) (hends : H 2 = H (-2)) : ∫ x, f x = 0 := by
  have hsub : Function.support f ⊆ Ioc (-2 : ℝ) 2 := fun x hx ↦ by
    by_contra h
    exact hx (hsupp x fun h' ↦ h ⟨h'.1, h'.2.le⟩)
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsub,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hH hderiv
      (hf.intervalIntegrable _ _), hends, sub_self]

/-- The recurrence between consecutive even moments of the standard semicircle distribution. -/
theorem integral_semicirclePDFReal_mul_recurrence (k : ℕ) :
    ∫ x, semicirclePDFReal 0 1 x * ((k + 2) * x ^ (2 * k + 2) - 2 * (2 * k + 1) * x ^ (2 * k)) =
      0 := by
  have hπ := Real.pi_pos
  refine integral_eq_zero_of_hasDerivAt_Ioo
    (H := fun x : ℝ ↦ -(4 * π)⁻¹ * (x ^ (2 * k + 1) * ((4 - x ^ 2) * √(4 - x ^ 2))))
    (by fun_prop) (fun x hx ↦ ?_) (by fun_prop)
    (fun x hx ↦ by rw [semicirclePDFReal_zero_one_eq_zero hx, zero_mul]) (by norm_num)
  have h := (((hasDerivAt_id x).pow (2 * k + 1)).mul
    (hasDerivAt_four_sub_sq_mul_sqrt hx)).const_mul (-(4 * π)⁻¹)
  refine h.congr_deriv ?_
  rw [semicirclePDFReal_zero_one]
  simp only [Pi.pow_apply, id_eq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, mul_one]
  field_simp
  ring

/-- **The even moments of the standard semicircle distribution are the Catalan numbers.** -/
theorem integral_pow_two_mul_semicircle (k : ℕ) :
    ∫ x, x ^ (2 * k) ∂semicircle 0 1 = catalan k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec := integral_semicirclePDFReal_mul_recurrence k
    have hint : ∀ j : ℕ, Integrable fun x : ℝ ↦ semicirclePDFReal 0 1 x * x ^ j := fun j ↦
      integrable_semicirclePDFReal_mul 0 1 (continuous_pow j)
    have hsplit : ∫ x, semicirclePDFReal 0 1 x *
        ((k + 2) * x ^ (2 * k + 2) - 2 * (2 * k + 1) * x ^ (2 * k)) =
        (k + 2) * (∫ x, semicirclePDFReal 0 1 x * x ^ (2 * k + 2)) -
          2 * (2 * k + 1) * (∫ x, semicirclePDFReal 0 1 x * x ^ (2 * k)) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub]
      · congr 1
        funext x
        ring
      · exact (hint _).const_mul _
      · exact (hint _).const_mul _
    rw [hsplit] at hrec
    rw [integral_semicircle 0 one_ne_zero] at ih ⊢
    simp only [smul_eq_mul] at ih ⊢
    rw [ih] at hrec
    have hnat : (k + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
      have h1 := succ_mul_catalan_eq_centralBinom (k + 1)
      have h2 := succ_mul_catalan_eq_centralBinom k
      have h3 := Nat.succ_mul_centralBinom_succ k
      have h4 : (k + 1) * ((k + 2) * catalan (k + 1)) =
          (k + 1) * (2 * (2 * k + 1) * catalan k) := by
        calc (k + 1) * ((k + 2) * catalan (k + 1)) = (k + 1) * (k + 1).centralBinom := by
              rw [← h1]
          _ = 2 * (2 * k + 1) * k.centralBinom := h3
          _ = (k + 1) * (2 * (2 * k + 1) * catalan k) := by rw [← h2]; ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) h4
    have hcast : ((k : ℝ) + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
      exact_mod_cast hnat
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [show 2 * (k + 1) = 2 * k + 2 by ring]
    apply mul_left_cancel₀ hk.ne'
    linarith

/-- The variance of the semicircle distribution with parameters `m` and `v` is `v`. -/
theorem variance_id_semicircle (m : ℝ) (v : ℝ≥0) : Var[id; semicircle m v] = v := by
  rw [variance_eq_integral measurable_id.aemeasurable]
  simp only [id_eq, integral_id_semicircle]
  rw [integral_semicircle_eq_integral_standard m v (f := fun x ↦ (x - m) ^ 2) (by fun_prop)]
  have h := integral_pow_two_mul_semicircle 1
  simp only [mul_one, catalan_one, Nat.cast_one] at h
  have hfun : (fun x : ℝ ↦ (√(v : ℝ) * x + m - m) ^ 2) = fun x ↦ (v : ℝ) * x ^ 2 := by
    funext x
    rw [add_sub_cancel_right, mul_pow, Real.sq_sqrt v.coe_nonneg]
  rw [hfun, integral_const_mul, h, mul_one]

/-! ### The Stieltjes transform -/

/-- A first order differential equation for the Stieltjes transform `s` of the standard
semicircle distribution: `(z ^ 2 - 4) * s' (z) = z * s (z) + 2`. -/
theorem integral_inv_sq_semicircle {z : ℂ} (hz : z.im ≠ 0) :
    (z ^ 2 - 4) * ∫ x, ((x : ℂ) - z)⁻¹ ^ 2 ∂semicircle 0 1 =
      z * resolventTransform (semicircle 0 1) z + 2 := by
  have hπ := Real.pi_pos
  have hne : ∀ x : ℝ, (x : ℂ) - z ≠ 0 := Complex.ofReal_sub_ne_zero hz
  have hcont : Continuous fun x : ℝ ↦ ((x : ℂ) - z)⁻¹ :=
    (Complex.continuous_ofReal.sub continuous_const).inv₀ hne
  have hbound : ∀ x : ℝ, ‖((x : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := Complex.norm_inv_ofReal_sub_le hz
  have hint1 : Integrable (fun x : ℝ ↦ ((x : ℂ) - z)⁻¹) (semicircle 0 1) :=
    integrable_inv_ofReal_sub hz
  have hint2 : Integrable (fun x : ℝ ↦ ((x : ℂ) - z)⁻¹ ^ 2) (semicircle 0 1) :=
    Integrable.of_bound (hcont.pow 2).aestronglyMeasurable (|z.im|⁻¹ ^ 2)
      (ae_of_all _ fun x ↦ by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2)
  have key : ∫ x : ℝ, semicirclePDFReal 0 1 x •
      ((z ^ 2 - 4) * ((x : ℂ) - z)⁻¹ ^ 2 - z * ((x : ℂ) - z)⁻¹ - 2) = 0 := by
    refine integral_eq_zero_of_hasDerivAt_Ioo
      (H := fun x : ℝ ↦ (((2 * π)⁻¹ * ((4 - x ^ 2) * √(4 - x ^ 2)) : ℝ) : ℂ) * ((x : ℂ) - z)⁻¹)
      ?_ (fun x hx ↦ ?_) ?_
      (fun x hx ↦ by rw [semicirclePDFReal_zero_one_eq_zero hx, zero_smul]) (by norm_num)
    · have h1 : Continuous fun x : ℝ ↦ (((2 * π)⁻¹ * ((4 - x ^ 2) * √(4 - x ^ 2)) : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (by fun_prop)
      exact (h1.mul hcont).continuousOn
    · have hW := ((hasDerivAt_four_sub_sq_mul_sqrt hx).const_mul (2 * π)⁻¹).ofReal_comp
      have hx1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) - z) 1 x := by
        simpa using (hasDerivAt_id x).ofReal_comp.sub_const z
      have h := hW.mul (hx1.inv (hne x))
      refine h.congr_deriv ?_
      simp only [Pi.inv_apply]
      rw [semicirclePDFReal_zero_one, Complex.real_smul]
      have hne' := hne x
      push_cast
      field_simp
      ring
    · exact (continuous_semicirclePDFReal 0 1).smul
        (((continuous_const.mul (hcont.pow 2)).sub (continuous_const.mul hcont)).sub
          continuous_const)
  have hA : Integrable (fun x : ℝ ↦ (z ^ 2 - 4) * ((x : ℂ) - z)⁻¹ ^ 2) (semicircle 0 1) :=
    hint2.const_mul _
  have hB : Integrable (fun x : ℝ ↦ z * ((x : ℂ) - z)⁻¹) (semicircle 0 1) := hint1.const_mul _
  have hAB : Integrable
      (fun x : ℝ ↦ (z ^ 2 - 4) * ((x : ℂ) - z)⁻¹ ^ 2 - z * ((x : ℂ) - z)⁻¹) (semicircle 0 1) :=
    hA.sub hB
  rw [← integral_semicircle 0 one_ne_zero, integral_sub hAB (integrable_const _),
    integral_sub hA hB, integral_const_mul, integral_const_mul,
    integral_const, ← resolventTransform_eq_integral_inv_ofReal_sub] at key
  simp only [probReal_univ, one_smul] at key
  linear_combination key

/-- **The Stieltjes transform of the standard semicircle distribution solves
`s ^ 2 + z * s + 1 = 0`.** -/
theorem resolventTransform_semicircle_sq_add {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform (semicircle 0 1) z ^ 2 + z * resolventTransform (semicircle 0 1) z + 1 =
      0 := by
  -- it is enough to prove it in the upper half plane
  suffices hU : ∀ w : ℂ, 0 < w.im → resolventTransform (semicircle 0 1) w ^ 2 +
      w * resolventTransform (semicircle 0 1) w + 1 = 0 by
    rcases lt_or_gt_of_ne hz with h | h
    · have h1 := hU (starRingEnd ℂ z) (by simpa using h)
      rw [resolventTransform_conj] at h1
      have h2 := congrArg (starRingEnd ℂ) h1
      simpa using h2
    · exact hU z h
  intro z hz
  set s : ℂ → ℂ := resolventTransform (semicircle 0 1) with hs
  have hden : ∀ w : ℂ, 0 < w.im → w ^ 2 - 4 ≠ 0 := by
    intro w hw h0
    have h1 : (w - 2) * (w + 2) = 0 := by linear_combination h0
    rcases mul_eq_zero.1 h1 with h2 | h2
    · have h3 : w.im = 0 := by simpa using congrArg Complex.im h2
      exact hw.ne' h3
    · have h3 : w.im = 0 := by simpa using congrArg Complex.im h2
      exact hw.ne' h3
  -- the function `(s ^ 2 + z * s + 1) / (z ^ 2 - 4)` has derivative zero
  have hderiv : ∀ w : ℂ, 0 < w.im →
      HasDerivAt (fun w : ℂ ↦ (s w ^ 2 + w * s w + 1) / (w ^ 2 - 4)) 0 w := by
    intro w hw
    have hsd := hasDerivAt_resolventTransform_of_im_ne_zero (semicircle 0 1) hw.ne'
    have hode := integral_inv_sq_semicircle hw.ne'
    rw [← hs] at hsd hode
    have hg := ((hsd.pow 2).add ((hasDerivAt_id w).mul hsd)).add_const 1
    have hd : HasDerivAt (fun w : ℂ ↦ w ^ 2 - 4) (2 * w) w := by
      simpa using ((hasDerivAt_id w).pow 2).sub_const 4
    refine (hg.div hd (hden w hw)).congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one, one_mul]
    linear_combination (2 * s w + w) * hode
  -- so it is constant on the upper half plane
  have hconst : ∀ y : ℝ, 1 ≤ y → (s z ^ 2 + z * s z + 1) / (z ^ 2 - 4) =
      (s (y * Complex.I) ^ 2 + (y * Complex.I) * s (y * Complex.I) + 1) /
        ((y * Complex.I) ^ 2 - 4) := by
    intro y hy
    have hyU : (0 : ℝ) < ((y : ℂ) * Complex.I).im := by simp; linarith
    exact (isOpen_lt continuous_const Complex.continuous_im).is_const_of_deriv_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected
      (fun w hw ↦ (hderiv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hderiv w hw).deriv) hz hyU
  -- and it tends to zero along the imaginary axis
  have hsmall : ∀ y : ℝ, 1 ≤ y → ‖(s z ^ 2 + z * s z + 1) / (z ^ 2 - 4)‖ ≤ 3 / (y ^ 2 + 4) := by
    intro y hy
    have hy0 : (0 : ℝ) < y := by linarith
    rw [hconst y hy, norm_div]
    have hsy : ‖s (y * Complex.I)‖ ≤ 1 / y := by
      have h := norm_resolventTransform_le (semicircle 0 1) (z := (y : ℂ) * Complex.I)
        (by simpa using hy0.ne')
      simpa [abs_of_pos hy0] using h
    have hy1 : 1 / y ≤ 1 := by rw [div_le_one hy0]; exact hy
    have hsy0 := norm_nonneg (s (y * Complex.I))
    have hnum : ‖s (y * Complex.I) ^ 2 + (y * Complex.I) * s (y * Complex.I) + 1‖ ≤ 3 := by
      have h1 : ‖s (y * Complex.I) ^ 2‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ hsy0 (hsy.trans hy1)
      have h2 : ‖(y * Complex.I) * s (y * Complex.I)‖ ≤ 1 := by
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hy0.le]
        calc y * ‖s (y * Complex.I)‖ ≤ y * (1 / y) := by gcongr
          _ = 1 := by field_simp
      calc ‖s (y * Complex.I) ^ 2 + (y * Complex.I) * s (y * Complex.I) + 1‖
          ≤ ‖s (y * Complex.I) ^ 2‖ + ‖(y * Complex.I) * s (y * Complex.I)‖ + ‖(1 : ℂ)‖ :=
            norm_add₃_le
        _ ≤ 1 + 1 + 1 := by gcongr; simp
        _ = 3 := by norm_num
    have hdeny : ((y : ℂ) * Complex.I) ^ 2 - 4 = -((y ^ 2 + 4 : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq]
      push_cast
      ring
    rw [hdeny, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
  have hlim : Filter.Tendsto (fun y : ℝ ↦ 3 / (y ^ 2 + 4)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ _ (Filter.tendsto_pow_atTop (by norm_num)))
  have hzero : ‖(s z ^ 2 + z * s z + 1) / (z ^ 2 - 4)‖ ≤ 0 :=
    ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, hsmall⟩)
  have h0 := norm_le_zero_iff.1 hzero
  rcases div_eq_zero_iff.1 h0 with h | h
  · exact h
  · exact absurd h (hden z hz)

/-- The identity behind every stability estimate for the equation `s ^ 2 + z * s + 1 = 0`: with
`m` the Stieltjes transform of the standard semicircle distribution at `z`, any complex number `s`
satisfies `(s - m) * (s + z + m) = s ^ 2 + z * s + 1`. So an approximate solution is close to `m`
or to the other root `-z - m`. -/
theorem sub_resolventTransform_semicircle_mul {z : ℂ} (hz : z.im ≠ 0) (s : ℂ) :
    (s - resolventTransform (semicircle 0 1) z) * (s + z + resolventTransform (semicircle 0 1) z) =
      s ^ 2 + z * s + 1 := by
  linear_combination -resolventTransform_semicircle_sq_add hz

/-- In the upper half plane, the Stieltjes transform of the standard semicircle distribution is
the only solution of `s ^ 2 + z * s + 1 = 0` with positive imaginary part. -/
theorem eq_resolventTransform_semicircle {z s : ℂ} (hz : 0 < z.im) (hs : 0 < s.im)
    (h : s ^ 2 + z * s + 1 = 0) : s = resolventTransform (semicircle 0 1) z := by
  have hm := sub_resolventTransform_semicircle_mul hz.ne' s
  rw [h] at hm
  rcases mul_eq_zero.1 hm with h1 | h1
  · exact sub_eq_zero.1 h1
  · exfalso
    have him := im_resolventTransform_nonneg (semicircle 0 1) hz
    have h2 := congrArg Complex.im h1
    simp only [Complex.add_im, Complex.zero_im] at h2
    linarith

/-- The Stieltjes transform of the standard semicircle distribution is nowhere equal to `-1 / z`,
the Stieltjes transform of the Dirac mass at `0`: the number `s = -1 / z` gives
`s ^ 2 + z * s + 1 = 1 / z ^ 2`, which is not `0`. -/
theorem resolventTransform_semicircle_ne_neg_inv {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform (semicircle 0 1) z ≠ -z⁻¹ := by
  intro h
  have hz0 : z ≠ 0 := fun h0 ↦ hz (by simp [h0])
  have h1 := resolventTransform_semicircle_sq_add hz
  rw [h] at h1
  have h2 : (z⁻¹) ^ 2 = 0 := by
    have : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
    linear_combination h1 + this
  exact inv_ne_zero hz0 (pow_eq_zero_iff (by norm_num) |>.1 h2)

/-- **Stability of the equation `s ^ 2 + z * s + 1 = 0`** at a fixed distance from the real
axis: a number `s` in the closed upper half plane is at distance at most
`‖s ^ 2 + z * s + 1‖ / im z` from the Stieltjes transform of the semicircle distribution. The
other root of the equation is in the lower half plane, at distance at least `im z` from `s`.
This is the deterministic estimate in the proof of Lemma 4.7 in Bourgade's chapter draft. -/
theorem norm_sub_resolventTransform_semicircle_le {z s : ℂ} (hz : 0 < z.im) (hs : 0 ≤ s.im) :
    ‖s - resolventTransform (semicircle 0 1) z‖ ≤ ‖s ^ 2 + z * s + 1‖ / z.im := by
  set m := resolventTransform (semicircle 0 1) z with hm
  have hmim : 0 ≤ m.im := (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz).le
  have hid : (s - m) * (s + z + m) = s ^ 2 + z * s + 1 := by
    have h := resolventTransform_semicircle_sq_add hz.ne'
    rw [← hm] at h
    linear_combination -h
  have hden : z.im ≤ ‖s + z + m‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.add_im, Complex.add_im, abs_of_nonneg (by linarith)]
    linarith
  rw [le_div_iff₀ hz, ← hid, norm_mul]
  exact mul_le_mul_of_nonneg_left hden (norm_nonneg _)

/-- The density of the standard semicircle distribution is at most `1 / π`. -/
theorem semicirclePDFReal_zero_one_le (x : ℝ) : semicirclePDFReal 0 1 x ≤ π⁻¹ := by
  have hπ := Real.pi_pos
  have h2 : √(4 * ((1 : ℝ≥0) : ℝ) - (x - 0) ^ 2) ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by simp; nlinarith [sq_nonneg x])
  calc semicirclePDFReal 0 1 x
      = (2 * π * ((1 : ℝ≥0) : ℝ))⁻¹ * √(4 * ((1 : ℝ≥0) : ℝ) - (x - 0) ^ 2) := rfl
    _ ≤ (2 * π * ((1 : ℝ≥0) : ℝ))⁻¹ * 2 := by gcongr
    _ = π⁻¹ := by simp

/-- In the upper half plane, the imaginary part of the Stieltjes transform of the standard
semicircle distribution is at most `1`. -/
theorem im_resolventTransform_semicircle_le_one {z : ℂ} (hz : 0 < z.im) :
    (resolventTransform (semicircle 0 1) z).im ≤ 1 := by
  have hπ := Real.pi_pos
  have hK : ∀ x : ℝ, 0 ≤ z.im / ((z.re - x) ^ 2 + z.im ^ 2) := fun x ↦ by positivity
  rw [im_resolventTransform _ hz.ne', integral_semicircle 0 one_ne_zero]
  calc ∫ x, semicirclePDFReal 0 1 x • (z.im / ((x - z.re) ^ 2 + z.im ^ 2))
      ≤ ∫ x, π⁻¹ * (z.im / ((z.re - x) ^ 2 + z.im ^ 2)) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ ?_)
          ((Real.integrable_poissonKernel z.re hz).const_mul _)
          (Filter.Eventually.of_forall fun x ↦ ?_)
        · exact smul_nonneg (semicirclePDFReal_nonneg 0 1 x) (by positivity)
        · change semicirclePDFReal 0 1 x * (z.im / ((x - z.re) ^ 2 + z.im ^ 2)) ≤
            π⁻¹ * (z.im / ((z.re - x) ^ 2 + z.im ^ 2))
          rw [show (x - z.re) ^ 2 = (z.re - x) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right (semicirclePDFReal_zero_one_le x) (hK x)
    _ = 1 := by
        rw [integral_const_mul, Real.integral_poissonKernel z.re hz]
        field_simp

/-- The Stieltjes transform of a general semicircle distribution, from the standard one. -/
theorem resolventTransform_semicircle (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (z : ℂ) :
    resolventTransform (semicircle m v) z =
      (√(v : ℝ) : ℂ)⁻¹ * resolventTransform (semicircle 0 1) ((z - m) / (√(v : ℝ) : ℂ)) := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hs : (√(v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hv').ne'
  rw [resolventTransform_eq_integral_inv_ofReal_sub, resolventTransform_eq_integral_inv_ofReal_sub,
    semicircle_eq_map m v, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  congr 1
  funext x
  rw [← mul_inv]
  congr 1
  push_cast
  field_simp
  ring

/-- The Stieltjes transform `s` of the semicircle distribution with mean `m` and variance `v`
solves `v * s ^ 2 + (z - m) * s + 1 = 0`. -/
theorem resolventTransform_semicircle_mul_sq_add (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {z : ℂ}
    (hz : z.im ≠ 0) :
    ((v : ℝ) : ℂ) * resolventTransform (semicircle m v) z ^ 2 +
      (z - m) * resolventTransform (semicircle m v) z + 1 = 0 := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hs : (0 : ℝ) < √(v : ℝ) := Real.sqrt_pos.2 hv'
  have hr : (√(v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hr2 : ((v : ℝ) : ℂ) = (√(v : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hv'.le]
  have him : ((z - m) / (√(v : ℝ) : ℂ)).im ≠ 0 := by
    rw [Complex.div_ofReal_im]
    simpa using div_ne_zero hz hs.ne'
  have h := resolventTransform_semicircle_sq_add him
  rw [resolventTransform_semicircle m hv z, hr2]
  rw [← h]
  field_simp

end ProbabilityTheory
