/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.Probability.Distributions.Semicircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The Marchenko–Pastur distribution

The Marchenko–Pastur distribution with ratio `y > 0` is the limit of the spectral measures of
sample covariance matrices `N⁻¹ X Xᴴ`, where `X` has `p` rows and `N` columns of independent
centred entries of variance `1`, `p / N → y`, and the entries satisfy a further condition: one
law for all the entries of all the sizes, a Lindeberg condition, or, as in the theorems proved
in `Dyson/GlobalLaw/MarchenkoPastur.lean`, fourth moments bounded uniformly in the size.
Independence and variance `1` are not enough, even with identically distributed entries in each
matrix: for entries equal to `±N` with probability `1 / (2 N ^ 2)` each and to `0` otherwise,
the square matrix of size `N` has one nonzero entry on average and the expected spectral measure
tends to `dirac 0`. The law of the entries depends on `N` there. The distribution has density

`(2 π y x)⁻¹ * √((b - x) * (x - a))`, with `a = (1 - √y) ^ 2` and `b = (1 + √y) ^ 2`,

on `[a, b]`, and for `y > 1` an atom of mass `1 - 1 / y` at `0`.

## Main definitions

* `ProbabilityTheory.marchenkoPasturPDFReal y`: the density of the absolutely continuous part.
* `ProbabilityTheory.marchenkoPastur y`: the Marchenko–Pastur distribution with ratio `y`.

## Main results

* `ProbabilityTheory.isProbabilityMeasure_marchenkoPastur`: it is a probability measure, for
  `y > 0`.
* `ProbabilityTheory.marchenkoPastur_apply_compl`: it is carried by `{0} ∪ [a, b]`.
* `ProbabilityTheory.integral_id_marchenkoPastur`, `ProbabilityTheory.integral_sq_marchenkoPastur`:
  its mean is `1` and its second moment is `1 + y`.
* `ProbabilityTheory.resolventTransform_marchenkoPastur_sq_add`: its Stieltjes transform `s`
  solves `y * z * s ^ 2 + (z + y - 1) * s + 1 = 0`.
* `ProbabilityTheory.mul_resolventTransform_marchenkoPastur`: `z * s z = S z - 1`, with `S` the
  Stieltjes transform of the semicircle distribution with mean `1 + y` and variance `y`.
* `ProbabilityTheory.norm_sub_resolventTransform_marchenkoPastur_le`: stability of the equation,
  `|s - s_MP (z)| ≤ |y z s ^ 2 + (z + y - 1) s + 1| / im z` when `im (z s + 1) ≥ 0`.
* `ProbabilityTheory.norm_resolventTransform_marchenkoPastur_sub_le`: the Stieltjes transform is
  Lipschitz in the ratio `y`.

Everything in this file is proved.

## The relation with the semicircle distribution

The density of the Marchenko–Pastur distribution, multiplied by `x`, is the density of the
semicircle distribution with mean `1 + y` and variance `y`
(`ProbabilityTheory.marchenkoPasturPDFReal_mul_self`). Every result of this file is deduced from
the corresponding one for that semicircle distribution:

* the mean and the second moment are its total mass and its mean;
* the mass of the density is the value at `0` of its Stieltjes transform `S`. It is computed as
  the limit of `re (S (i ε))` as `ε → 0`, by monotone convergence on one side and, on the other,
  from the quadratic equation that `S (i ε)` solves;
* the equation for the Stieltjes transform follows from `z * s z = S z - 1`.

## Conventions and junk values

The entries of the data matrix have variance `1`; a general variance `σ ^ 2` is a scaling.

The ratio `y` is a real number and the distribution is meaningful for `y > 0`. The definition
does not ask for this: for `y ≤ 0` the formula still defines a measure. For `y = 0` the density
vanishes and, since `1 / 0 = 0` in Lean, the atom has mass `1`: the measure is `dirac 0`
(`marchenkoPastur_zero`), which is not the limit `dirac 1` of the distributions with `y > 0`.

The density is written with `Real.sqrt`, which is `0` on negative numbers, so it vanishes outside
`[a, b]` with no case distinction. The mass of the atom is `ENNReal.ofReal (1 - 1 / y)`, which is
`0` for `0 < y ≤ 1`.

## References

* Bai, Silverstein, *Spectral analysis of large dimensional random matrices*, (3.1.1) for
  the density and Lemma 3.11, (3.3.1), for the Stieltjes transform. Here `σ² = 1`.
-/

@[expose] public section

open MeasureTheory Real Filter Topology
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-- The density of the absolutely continuous part of the Marchenko–Pastur distribution with
ratio `y`. -/
noncomputable def marchenkoPasturPDFReal (y x : ℝ) : ℝ :=
  (2 * π * y * x)⁻¹ * √(((1 + √y) ^ 2 - x) * (x - (1 - √y) ^ 2))

/-- The **Marchenko–Pastur distribution** with ratio `y`: the density `marchenkoPasturPDFReal y`,
plus an atom of mass `1 - 1 / y` at `0` when `y > 1`.

It is meant for `y > 0`. For `y = 0` the definition gives `dirac 0`, because `1 / 0 = 0` in Lean;
this is a junk value and not the limit of the distribution as `y → 0`, which is `dirac 1`. -/
noncomputable def marchenkoPastur (y : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (marchenkoPasturPDFReal y x)) +
    ENNReal.ofReal (1 - 1 / y) • Measure.dirac 0

/-- The density vanishes outside `[(1 - √y) ^ 2, (1 + √y) ^ 2]`. -/
theorem marchenkoPasturPDFReal_eq_zero {y x : ℝ}
    (hx : x ∉ Set.Icc ((1 - √y) ^ 2) ((1 + √y) ^ 2)) : marchenkoPasturPDFReal y x = 0 := by
  have hab : (1 - √y) ^ 2 ≤ (1 + √y) ^ 2 := by nlinarith [Real.sqrt_nonneg y]
  rw [marchenkoPasturPDFReal, Real.sqrt_eq_zero_of_nonpos, mul_zero]
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx <;> nlinarith

/-! ### The density and the semicircle distribution -/

/-- The semicircle density with mean `1 + y` and variance `y` vanishes on the nonpositive half
line. -/
theorem semicirclePDFReal_one_add_eq_zero {y : ℝ} (hy : 0 ≤ y) {x : ℝ} (hx : x ≤ 0) :
    semicirclePDFReal (1 + y) y.toNNReal x = 0 := by
  rw [semicirclePDFReal, Real.coe_toNNReal y hy, Real.sqrt_eq_zero_of_nonpos, mul_zero]
  nlinarith [sq_nonneg (1 - y), mul_nonneg hy (neg_nonneg.2 hx), sq_nonneg x]

/-- The Marchenko–Pastur density is the semicircle density with mean `1 + y` and variance `y`,
divided by `x`. -/
theorem marchenkoPasturPDFReal_eq_inv_mul {y : ℝ} (hy : 0 ≤ y) (x : ℝ) :
    marchenkoPasturPDFReal y x = x⁻¹ * semicirclePDFReal (1 + y) y.toNNReal x := by
  have hid : ((1 + √y) ^ 2 - x) * (x - (1 - √y) ^ 2) = 4 * y - (x - (1 + y)) ^ 2 := by
    have hs : √y ^ 2 = y := Real.sq_sqrt hy
    linear_combination (2 * x + 2 - (√y ^ 2 + y)) * hs
  rw [marchenkoPasturPDFReal, semicirclePDFReal, Real.coe_toNNReal y hy, hid, mul_inv]
  ring

/-- The Marchenko–Pastur density times `x` is the semicircle density with mean `1 + y` and
variance `y`. -/
theorem marchenkoPasturPDFReal_mul_self {y : ℝ} (hy : 0 ≤ y) (x : ℝ) :
    marchenkoPasturPDFReal y x * x = semicirclePDFReal (1 + y) y.toNNReal x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [mul_zero, semicirclePDFReal_one_add_eq_zero hy le_rfl]
  · rw [marchenkoPasturPDFReal_eq_inv_mul hy, mul_comm, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]

/-- The Marchenko–Pastur density is nonnegative. -/
theorem marchenkoPasturPDFReal_nonneg {y : ℝ} (hy : 0 ≤ y) (x : ℝ) :
    0 ≤ marchenkoPasturPDFReal y x := by
  rcases le_or_gt 0 x with hx | hx
  · unfold marchenkoPasturPDFReal
    have := Real.pi_pos
    positivity
  · rw [marchenkoPasturPDFReal_eq_zero]
    intro h
    have := h.1
    nlinarith [sq_nonneg (1 - √y)]

@[fun_prop]
theorem measurable_marchenkoPasturPDFReal (y : ℝ) : Measurable (marchenkoPasturPDFReal y) := by
  unfold marchenkoPasturPDFReal
  fun_prop

/-! ### Support and moments -/

/-- For `y = 0` the definition gives the Dirac mass at `0`. This is a convention of the formula
(`1 / 0 = 0`), and not the limit of the distributions with `y > 0`, which is the Dirac mass at
`1`. -/
theorem marchenkoPastur_zero : marchenkoPastur 0 = Measure.dirac 0 := by
  have h : (fun x : ℝ ↦ ENNReal.ofReal (marchenkoPasturPDFReal 0 x)) = 0 := by
    funext x
    simp [marchenkoPasturPDFReal]
  rw [marchenkoPastur, h, withDensity_zero, zero_add]
  simp

/-- The Marchenko–Pastur distribution is carried by `{0} ∪ [(1 - √y) ^ 2, (1 + √y) ^ 2]`. -/
theorem marchenkoPastur_apply_compl (y : ℝ) :
    marchenkoPastur y ({0} ∪ Set.Icc ((1 - √y) ^ 2) ((1 + √y) ^ 2))ᶜ = 0 := by
  have hmeas : MeasurableSet ({0} ∪ Set.Icc ((1 - √y) ^ 2) ((1 + √y) ^ 2) : Set ℝ)ᶜ :=
    ((measurableSet_singleton 0).union measurableSet_Icc).compl
  have h0 : (0 : ℝ) ∉ ({0} ∪ Set.Icc ((1 - √y) ^ 2) ((1 + √y) ^ 2) : Set ℝ)ᶜ := by simp
  rw [marchenkoPastur, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    withDensity_apply _ hmeas, Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem h0,
    smul_zero, add_zero]
  refine (setLIntegral_congr_fun hmeas fun x hx ↦ ?_).trans lintegral_zero
  rw [marchenkoPasturPDFReal_eq_zero fun h ↦ hx (Or.inr h), ENNReal.ofReal_zero]

/-- Integrals of `x • g x` against the Marchenko–Pastur distribution are integrals of `g`
against the semicircle distribution with mean `1 + y` and variance `y`. -/
theorem integral_smul_marchenkoPastur {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {y : ℝ} (hy : 0 < y) {g : ℝ → E} (hg : Continuous g) :
    ∫ x, x • g x ∂marchenkoPastur y = ∫ x, g x ∂semicircle (1 + y) y.toNNReal := by
  have hv : y.toNNReal ≠ 0 := by simpa using hy
  have hdens : Measurable fun x ↦ ENNReal.ofReal (marchenkoPasturPDFReal y x) :=
    (measurable_marchenkoPasturPDFReal y).ennreal_ofReal
  have hsmul : ∀ x : ℝ, (ENNReal.ofReal (marchenkoPasturPDFReal y x)).toReal • x • g x =
      semicirclePDFReal (1 + y) y.toNNReal x • g x := fun x ↦ by
    rw [ENNReal.toReal_ofReal (marchenkoPasturPDFReal_nonneg hy.le x), smul_smul,
      marchenkoPasturPDFReal_mul_self hy.le]
  have hint1 : Integrable (fun x : ℝ ↦ x • g x)
      (volume.withDensity fun x ↦ ENNReal.ofReal (marchenkoPasturPDFReal y x)) := by
    rw [integrable_withDensity_iff_integrable_smul' hdens
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [hsmul]
    exact ((continuous_semicirclePDFReal _ _).smul hg).integrable_of_hasCompactSupport
      (hasCompactSupport_semicirclePDFReal _ _).smul_right
  have hint2 : Integrable (fun x : ℝ ↦ x • g x)
      (ENNReal.ofReal (1 - 1 / y) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [marchenkoPastur, integral_add_measure hint1 hint2, integral_smul_measure, integral_dirac,
    zero_smul, smul_zero, add_zero, integral_withDensity_eq_integral_toReal_smul hdens
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), integral_semicircle _ hv]
  simp_rw [hsmul]

/-- The mean of the Marchenko–Pastur distribution is `1`. -/
theorem integral_id_marchenkoPastur {y : ℝ} (hy : 0 < y) : ∫ x, x ∂marchenkoPastur y = 1 := by
  have h := integral_smul_marchenkoPastur hy (g := fun _ : ℝ ↦ (1 : ℝ)) continuous_const
  simpa using h

/-- The second moment of the Marchenko–Pastur distribution is `1 + y`. -/
theorem integral_sq_marchenkoPastur {y : ℝ} (hy : 0 < y) :
    ∫ x, x ^ 2 ∂marchenkoPastur y = 1 + y := by
  have h := integral_smul_marchenkoPastur hy (g := fun x : ℝ ↦ x) continuous_id
  rw [integral_id_semicircle] at h
  rw [← h]
  congr 1
  funext x
  rw [smul_eq_mul, sq]

/-! ### Total mass -/

/-- The algebra behind the mass of the Marchenko–Pastur density: the real part `R` of a solution
`R + i T` of `y * s ^ 2 + (i ε - (1 + y)) * s + 1 = 0` with `R ≥ 0` and `T > 0` is close to the
smaller root of `y * s ^ 2 - (1 + y) * s + 1`. -/
private theorem sq_le_of_marchenkoPastur_equation {y ε R T : ℝ} (hy : 0 < y) (hε : 0 < ε)
    (hR : 0 ≤ R) (hT : 0 < T) (hre : y * (R ^ 2 - T ^ 2) - ε * T - (1 + y) * R + 1 = 0)
    (him : 2 * y * R * T + ε * R - (1 + y) * T = 0) :
    0 ≤ 1 + y - 2 * y * R ∧ (1 - y) ^ 2 ≤ (1 + y - 2 * y * R) ^ 2 ∧
      (1 + y - 2 * y * R) ^ 2 ≤ (1 - y) ^ 2 + (1 + y) * ε := by
  set D := 1 + y - 2 * y * R with hDdef
  have hTD : T * D = ε * R := by rw [hDdef]; linear_combination -him
  have hD : 0 ≤ D := by
    by_contra h
    have h1 : T * D < 0 := mul_neg_of_pos_of_neg hT (not_le.1 h)
    have h2 := mul_nonneg hε.le hR
    linarith
  have hδ : D ^ 2 - (1 - y) ^ 2 = 4 * y * (y * T ^ 2 + ε * T) := by
    rw [hDdef]
    linear_combination (4 * y) * hre
  have hδ0 : 0 ≤ D ^ 2 - (1 - y) ^ 2 := by
    rw [hδ]
    positivity
  have hprod : (D ^ 2 - (1 - y) ^ 2) * D ^ 2 = ε ^ 2 * ((1 + y) ^ 2 - D ^ 2) := by
    have h1 : (D ^ 2 - (1 - y) ^ 2) * D ^ 2 = 4 * y * ε ^ 2 * R * (y * R + D) := by
      rw [hδ]
      linear_combination (4 * y * (y * (T * D + ε * R) + ε * D)) * hTD
    rw [h1, hDdef]
    ring
  have hsq : (D ^ 2 - (1 - y) ^ 2) ^ 2 ≤ ((1 + y) * ε) ^ 2 := by
    have h1 : 0 ≤ (D ^ 2 - (1 - y) ^ 2) * (1 - y) ^ 2 := mul_nonneg hδ0 (sq_nonneg _)
    have h2 : 0 ≤ ε ^ 2 * D ^ 2 := by positivity
    nlinarith
  refine ⟨hD, by linarith, ?_⟩
  have h3 := (pow_le_pow_iff_left₀ hδ0 (by positivity) two_ne_zero).1 hsq
  linarith

/-- **The mass of the absolutely continuous part of the Marchenko–Pastur distribution** is
`1` for `y ≤ 1` and `1 / y` for `y ≥ 1`. -/
theorem lintegral_marchenkoPasturPDFReal {y : ℝ} (hy : 0 < y) :
    ∫⁻ x, ENNReal.ofReal (marchenkoPasturPDFReal y x) =
      ENNReal.ofReal ((1 + y - |1 - y|) / (2 * y)) := by
  have hv : y.toNNReal ≠ 0 := by simpa using hy
  have hvy : ((y.toNNReal : ℝ≥0) : ℝ) = y := Real.coe_toNNReal y hy.le
  -- spectral parameters `i ε n` with `ε n → 0`
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℕ → ℝ, ε = fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := ⟨_, rfl⟩
  have hε : ∀ n, 0 < ε n := fun n ↦ by
    rw [hεdef]
    positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    rw [hεdef]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hεanti : ∀ n m, n ≤ m → ε m ≤ ε n := fun n m hnm ↦ by
    rw [hεdef]
    exact inv_anti₀ (by positivity) (by exact_mod_cast add_le_add_left hnm 1)
  have hzim : ∀ n, ((ε n : ℂ) * Complex.I).im ≠ 0 := fun n ↦ by simpa using (hε n).ne'
  let S : ℕ → ℂ := fun n ↦ resolventTransform (semicircle (1 + y) y.toNNReal) (ε n * Complex.I)
  have hcontdiv : ∀ n, Continuous fun x : ℝ ↦ x / (x ^ 2 + ε n ^ 2) := fun n ↦
    continuous_id.div ((continuous_id.pow 2).add continuous_const) fun x ↦
      (add_pos_of_nonneg_of_pos (sq_nonneg x) (pow_pos (hε n) 2)).ne'
  have hR : ∀ n, (S n).re =
      ∫ x, semicirclePDFReal (1 + y) y.toNNReal x * (x / (x ^ 2 + ε n ^ 2)) := by
    intro n
    change (resolventTransform (semicircle (1 + y) y.toNNReal) (ε n * Complex.I)).re = _
    rw [re_resolventTransform _ (hzim n), integral_semicircle _ hv]
    simp [smul_eq_mul]
  have hnonneg : ∀ n x,
      0 ≤ semicirclePDFReal (1 + y) y.toNNReal x * (x / (x ^ 2 + ε n ^ 2)) := by
    intro n x
    rcases le_or_gt x 0 with hx | hx
    · rw [semicirclePDFReal_one_add_eq_zero hy.le hx, zero_mul]
    · exact mul_nonneg (semicirclePDFReal_nonneg _ _ _) (by positivity)
  have hRnonneg : ∀ n, 0 ≤ (S n).re := fun n ↦ by
    rw [hR]
    exact integral_nonneg (hnonneg n)
  have hTpos : ∀ n, 0 < (S n).im := fun n ↦
    im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) (by simpa using hε n)
  -- the quadratic equation, and its consequence for the real part
  have halg : ∀ n, 0 ≤ 1 + y - 2 * y * (S n).re ∧
      (1 - y) ^ 2 ≤ (1 + y - 2 * y * (S n).re) ^ 2 ∧
      (1 + y - 2 * y * (S n).re) ^ 2 ≤ (1 - y) ^ 2 + (1 + y) * ε n := fun n ↦ by
    have h : (y : ℂ) * S n ^ 2 + ((ε n : ℂ) * Complex.I - ((1 + y : ℝ) : ℂ)) * S n + 1 = 0 := by
      have h := resolventTransform_semicircle_mul_sq_add (1 + y) hv (hzim n)
      rwa [hvy] at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.zero_re,
      Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im, mul_zero, mul_one,
      zero_mul, sub_zero, zero_sub, add_zero] at hre him
    exact sq_le_of_marchenkoPastur_equation hy (hε n) (hRnonneg n) (hTpos n)
      (by linear_combination hre) (by linear_combination him)
  -- so the real part converges
  have hDsq : Tendsto (fun n ↦ (1 + y - 2 * y * (S n).re) ^ 2) atTop (𝓝 ((1 - y) ^ 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ (halg n).2.1) (fun n ↦ (halg n).2.2)
    simpa using (tendsto_const_nhds (x := (1 - y) ^ 2)).add (hεlim.const_mul (1 + y))
  have hD : Tendsto (fun n ↦ 1 + y - 2 * y * (S n).re) atTop (𝓝 |1 - y|) := by
    have h := (Real.continuous_sqrt.tendsto _).comp hDsq
    rw [Real.sqrt_sq_eq_abs] at h
    refine h.congr fun n ↦ ?_
    exact Real.sqrt_sq (halg n).1
  have hRlim : Tendsto (fun n ↦ (S n).re) atTop (𝓝 ((1 + y - |1 - y|) / (2 * y))) := by
    have h := ((tendsto_const_nhds (x := 1 + y)).sub hD).div_const (2 * y)
    refine h.congr fun n ↦ ?_
    field_simp
    ring
  -- monotone convergence
  have hmeas : ∀ n, Measurable fun x ↦
      ENNReal.ofReal (semicirclePDFReal (1 + y) y.toNNReal x * (x / (x ^ 2 + ε n ^ 2))) :=
    fun n ↦ ((continuous_semicirclePDFReal _ _).mul (hcontdiv n)).measurable.ennreal_ofReal
  have hlint : ∀ n, ∫⁻ x,
      ENNReal.ofReal (semicirclePDFReal (1 + y) y.toNNReal x * (x / (x ^ 2 + ε n ^ 2))) =
      ENNReal.ofReal (S n).re := fun n ↦ by
    rw [hR n, ofReal_integral_eq_lintegral_ofReal
      (integrable_semicirclePDFReal_mul _ _ (hcontdiv n)) (ae_of_all _ (hnonneg n))]
  have hmono : ∀ x, Monotone fun n ↦
      ENNReal.ofReal (semicirclePDFReal (1 + y) y.toNNReal x * (x / (x ^ 2 + ε n ^ 2))) := by
    intro x n m hnm
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_or_gt x 0 with hx | hx
    · rw [semicirclePDFReal_one_add_eq_zero hy.le hx, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (semicirclePDFReal_nonneg _ _ _)
      have hle : ε m ≤ ε n := hεanti n m hnm
      have h1 := hε m
      have h2 := hε n
      gcongr
  have hlimpt : ∀ x, Tendsto (fun n ↦
      ENNReal.ofReal (semicirclePDFReal (1 + y) y.toNNReal x * (x / (x ^ 2 + ε n ^ 2)))) atTop
      (𝓝 (ENNReal.ofReal (marchenkoPasturPDFReal y x))) := by
    intro x
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    rw [marchenkoPasturPDFReal_eq_inv_mul hy.le, mul_comm x⁻¹]
    refine Tendsto.const_mul _ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have h : Tendsto (fun n ↦ x / (x ^ 2 + ε n ^ 2)) atTop (𝓝 (x / (x ^ 2 + 0 ^ 2))) :=
        Tendsto.div tendsto_const_nhds (tendsto_const_nhds.add (hεlim.pow 2)) (by positivity)
      have hx' : x / (x ^ 2 + 0 ^ 2) = x⁻¹ := by
        field_simp
        ring
      rwa [hx'] at h
  have hmct := lintegral_tendsto_of_tendsto_of_monotone (μ := (volume : Measure ℝ))
    (fun n ↦ (hmeas n).aemeasurable)
    (ae_of_all _ hmono) (ae_of_all _ hlimpt)
  simp_rw [hlint] at hmct
  exact tendsto_nhds_unique hmct ((ENNReal.continuous_ofReal.tendsto _).comp hRlim)

/-- **The Marchenko–Pastur distribution is a probability measure**, for `y > 0`. -/
theorem isProbabilityMeasure_marchenkoPastur {y : ℝ} (hy : 0 < y) :
    IsProbabilityMeasure (marchenkoPastur y) := by
  refine ⟨?_⟩
  rw [marchenkoPastur, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_marchenkoPasturPDFReal hy, measure_univ, smul_eq_mul, mul_one]
  rcases le_or_gt y 1 with h | h
  · have h1 : 1 - 1 / y ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hy]
      linarith
    have h2 : (1 + y - |1 - y|) / (2 * y) = 1 := by
      rw [abs_of_nonneg (by linarith)]
      field_simp
      ring
    rw [ENNReal.ofReal_of_nonpos h1, add_zero, h2, ENNReal.ofReal_one]
  · have h1 : 0 ≤ 1 - 1 / y := by
      rw [sub_nonneg, div_le_iff₀ hy]
      linarith
    have h2 : (1 + y - |1 - y|) / (2 * y) + (1 - 1 / y) = 1 := by
      rw [abs_of_neg (by linarith)]
      field_simp
      ring
    have h3 : 0 ≤ (1 + y - |1 - y|) / (2 * y) := by
      rw [abs_of_neg (by linarith)]
      exact div_nonneg (by linarith) (by positivity)
    rw [← ENNReal.ofReal_add h3 h1, h2, ENNReal.ofReal_one]

/-! ### The Stieltjes transform -/

/-- The Stieltjes transform `s` of the Marchenko–Pastur distribution in terms of the Stieltjes
transform `S` of the semicircle distribution with mean `1 + y` and variance `y`:
`z * s z = S z - 1`. -/
theorem mul_resolventTransform_marchenkoPastur {y : ℝ} (hy : 0 < y) {z : ℂ} (hz : z.im ≠ 0) :
    z * resolventTransform (marchenkoPastur y) z =
      resolventTransform (semicircle (1 + y) y.toNNReal) z - 1 := by
  have := isProbabilityMeasure_marchenkoPastur hy
  have hne : ∀ x : ℝ, (x : ℂ) - z ≠ 0 := Complex.ofReal_sub_ne_zero hz
  have hcont : Continuous fun x : ℝ ↦ ((x : ℂ) - z)⁻¹ :=
    (Complex.continuous_ofReal.sub continuous_const).inv₀ hne
  have hint : Integrable (fun x : ℝ ↦ ((x : ℂ) - z)⁻¹) (marchenkoPastur y) :=
    integrable_inv_ofReal_sub hz
  have hpt : ∀ x : ℝ, x • ((x : ℂ) - z)⁻¹ = 1 + z * ((x : ℂ) - z)⁻¹ := fun x ↦ by
    have := hne x
    rw [Complex.real_smul]
    field_simp
    ring
  have h1 := integral_smul_marchenkoPastur hy hcont
  simp_rw [hpt] at h1
  rw [integral_add (integrable_const _) (hint.const_mul _), integral_const, integral_const_mul,
    probReal_univ, one_smul, ← resolventTransform_eq_integral_inv_ofReal_sub,
    ← resolventTransform_eq_integral_inv_ofReal_sub] at h1
  linear_combination h1

/-- **The Stieltjes transform of the Marchenko–Pastur distribution solves
`y * z * s ^ 2 + (z + y - 1) * s + 1 = 0`.** Compare Bai–Silverstein, (3.3.1), with `σ² = 1`. -/
theorem resolventTransform_marchenkoPastur_sq_add {y : ℝ} (hy : 0 < y) {z : ℂ}
    (hz : z.im ≠ 0) :
    y * z * resolventTransform (marchenkoPastur y) z ^ 2 +
      (z + y - 1) * resolventTransform (marchenkoPastur y) z + 1 = 0 := by
  have hv : y.toNNReal ≠ 0 := by simpa using hy
  have hvy : ((y.toNNReal : ℝ≥0) : ℝ) = y := Real.coe_toNNReal y hy.le
  have hz0 : z ≠ 0 := fun h ↦ hz (by rw [h, Complex.zero_im])
  have hS := mul_resolventTransform_marchenkoPastur hy hz
  have hquad := resolventTransform_semicircle_mul_sq_add (1 + y) hv hz
  rw [hvy, eq_add_of_sub_eq hS.symm] at hquad
  have h : z * (y * z * resolventTransform (marchenkoPastur y) z ^ 2 +
      (z + y - 1) * resolventTransform (marchenkoPastur y) z + 1) = 0 := by
    push_cast at hquad
    linear_combination hquad
  exact (mul_eq_zero.1 h).resolve_left hz0

/-- The Marchenko–Pastur distribution is carried by `[0, ∞)`. -/
theorem marchenkoPastur_Iio_zero (y : ℝ) : marchenkoPastur y (Set.Iio 0) = 0 := by
  refine measure_mono_null (fun x hx ↦ ?_) (marchenkoPastur_apply_compl y)
  simp only [Set.mem_Iio] at hx
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc, not_or, not_and]
  exact ⟨hx.ne, fun h ↦ absurd (hx.trans_le ((sq_nonneg _).trans h)) (lt_irrefl _)⟩

/-- **Stability of the Marchenko–Pastur equation**: a complex number `s` with
`im (z * s + 1) ≥ 0` is as close to the Stieltjes transform of the Marchenko–Pastur distribution
at `z` as it is to solving the equation `y z s ^ 2 + (z + y - 1) s + 1 = 0`:

`|s - s_MP (z)| ≤ |y z s ^ 2 + (z + y - 1) s + 1| / im z`.

With `m = s_MP (z)`, the polynomial is `(s - m) (y (z s + 1) + y (z m + 1) + z - y - 1)`, and
the second factor has imaginary part at least `im z`, since `im (z m + 1) ≥ 0` for the Stieltjes
transform of a measure on `[0, ∞)`. The hypothesis on `s` holds for the Stieltjes transform of
any probability measure on `[0, ∞)` (`im_mul_resolventTransform_add_one_nonneg`). -/
theorem norm_sub_resolventTransform_marchenkoPastur_le {y : ℝ} (hy : 0 < y) {z s : ℂ}
    (hz : 0 < z.im) (hs : 0 ≤ (z * s + 1).im) :
    ‖s - resolventTransform (marchenkoPastur y) z‖ ≤
      ‖y * z * s ^ 2 + (z + y - 1) * s + 1‖ / z.im := by
  have := isProbabilityMeasure_marchenkoPastur hy
  set m := resolventTransform (marchenkoPastur y) z with hm
  have hmim : 0 ≤ (z * m + 1).im :=
    im_mul_resolventTransform_add_one_nonneg (marchenkoPastur_Iio_zero y) hz
  have hid : (s - m) * (y * (z * s + 1) + y * (z * m + 1) + (z - y - 1)) =
      y * z * s ^ 2 + (z + y - 1) * s + 1 := by
    have h := resolventTransform_marchenkoPastur_sq_add hy hz.ne'
    rw [← hm] at h
    linear_combination -h
  have hden : z.im ≤ ‖(y : ℂ) * (z * s + 1) + y * (z * m + 1) + (z - y - 1)‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    have e : ((y : ℂ) * (z * s + 1) + y * (z * m + 1) + (z - y - 1)).im =
        y * (z * s + 1).im + y * (z * m + 1).im + z.im := by
      simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im,
        Complex.one_im, sub_zero]
    rw [e]
    have h1 : 0 ≤ y * (z * s + 1).im := mul_nonneg hy.le hs
    have h2 : 0 ≤ y * (z * m + 1).im := mul_nonneg hy.le hmim
    rw [abs_of_nonneg (by linarith)]
    linarith
  rw [le_div_iff₀ hz, ← hid, norm_mul]
  exact mul_le_mul_of_nonneg_left hden (norm_nonneg _)

/-- The Stieltjes transform of the Marchenko–Pastur distribution is Lipschitz in the ratio:
`|s_{y'} (z) - s_y (z)| ≤ |y' - y| (|z| / (im z) ^ 2 + 1 / im z) / im z`. -/
theorem norm_resolventTransform_marchenkoPastur_sub_le {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y')
    {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform (marchenkoPastur y') z - resolventTransform (marchenkoPastur y) z‖ ≤
      |y' - y| * (‖z‖ / z.im ^ 2 + 1 / z.im) / z.im := by
  have := isProbabilityMeasure_marchenkoPastur hy'
  set s := resolventTransform (marchenkoPastur y') z with hs
  have hsim : 0 ≤ (z * s + 1).im :=
    im_mul_resolventTransform_add_one_nonneg (marchenkoPastur_Iio_zero y') hz
  have hsn : ‖s‖ ≤ 1 / z.im := by
    have h := norm_resolventTransform_le (marchenkoPastur y') hz.ne'
    rwa [probReal_univ, abs_of_pos hz] at h
  have h0 := resolventTransform_marchenkoPastur_sq_add hy' hz.ne'
  rw [← hs] at h0
  have hP : (y : ℂ) * z * s ^ 2 + (z + y - 1) * s + 1 = ((y : ℂ) - y') * (z * s ^ 2 + s) := by
    linear_combination h0
  refine (norm_sub_resolventTransform_marchenkoPastur_le hy hz hsim).trans ?_
  rw [hP, norm_mul]
  gcongr
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  · calc ‖z * s ^ 2 + s‖ ≤ ‖z‖ * ‖s‖ ^ 2 + ‖s‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_pow]
      _ ≤ ‖z‖ * (1 / z.im) ^ 2 + 1 / z.im := by gcongr
      _ = ‖z‖ / z.im ^ 2 + 1 / z.im := by ring

end ProbabilityTheory
