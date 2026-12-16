/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.MeasureTheory.Measure.Quantile
public import Dyson.Probability.Distributions.Semicircle
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The quantiles of the standard semicircle distribution

The classical location of the `j`-th smallest eigenvalue of a Wigner matrix of size `N` divided
by `√N` is the quantile of the standard semicircle distribution at `j / N`. This file contains
the facts about these quantiles that the examples of the library need: the distribution function
is strictly increasing on `[-2, 2]`, the quantile function is nondecreasing on `(0, 1]` with
values in `[-2, 2]`, the median is `0` and the quantile at `1` is the right edge `2`.

## Main results

* `ProbabilityTheory.semicircle_Iic_lt`: the distribution function of the standard semicircle
  distribution is strictly increasing across every interval that meets `(-2, 2)`.
* `ProbabilityTheory.semicircle_Iic_zero`: it gives mass `1 / 2` to the negative half line.
* `ProbabilityTheory.quantile_semicircle_half`: its median is `0`.
* `ProbabilityTheory.quantile_semicircle_one`: its quantile at `1` is `2`.
* `ProbabilityTheory.quantile_semicircle_mono`: its quantile function is nondecreasing on
  `(0, 1]`.
* `ProbabilityTheory.quantile_semicircle_le_iff`: for `0 < t ≤ 1`, the quantile at `t` is at
  most `x` exactly when `(-∞, x]` has mass at least `t`.
* `ProbabilityTheory.quantile_semicircle_mem_Icc`: the quantiles at the levels in `(0, 1]` are in
  `[-2, 2]`.
* `ProbabilityTheory.abs_quantile_semicircle_le`: the quantiles at the levels in `[1 / 8, 7 / 8]`
  are in `[-17 / 10, 17 / 10]`, where the density is at least `1 / 8`
  (`ProbabilityTheory.one_div_eight_le_semicirclePDFReal_zero_one`). This is a quantitative form
  of "the classical locations of the bulk stay away from the edges".

## Conventions and junk values

The quantile function is `MeasureTheory.Measure.quantile`, an infimum. The levels of this file
are in `(0, 1]`. At a level `t ≤ 0` every half line has mass at least `t`, and at a level
`t > 1` none has: in both cases the infimum is the default value `0` of `sInf` in `ℝ`, and
nothing is stated here about it.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### The distribution function -/

/-- The standard semicircle distribution gives positive mass to every interval `(a, b]` that
meets `(-2, 2)`: its density is positive there. -/
theorem semicircle_Ioc_pos {a b : ℝ} (hab : a < b) (ha : a < 2) (hb : -2 < b) :
    0 < semicircle 0 1 (Ioc a b) := by
  rw [semicircle_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioc,
    setLIntegral_pos_iff (measurable_semicirclePDF 0 1)]
  have hsub : Ioo (max a (-2)) (min b 2) ⊆ Function.support (semicirclePDF 0 1) ∩ Ioc a b := by
    intro x hx
    have hx1 : a < x := (le_max_left _ _).trans_lt hx.1
    have hx2 : -2 < x := (le_max_right _ _).trans_lt hx.1
    have hx3 : x < b := hx.2.trans_le (min_le_left _ _)
    have hx4 : x < 2 := hx.2.trans_le (min_le_right _ _)
    refine ⟨?_, hx1, hx3.le⟩
    rw [Function.mem_support, semicirclePDF, Ne, ENNReal.ofReal_eq_zero, not_le,
      semicirclePDFReal_zero_one]
    have : 0 < √(4 - x ^ 2) := Real.sqrt_pos.2 (by nlinarith)
    positivity
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, ENNReal.ofReal_pos, sub_pos]
  exact max_lt (lt_min hab ha) (lt_min hb (by norm_num))

/-- The distribution function of the standard semicircle distribution is strictly increasing
across every interval `(a, b]` that meets `(-2, 2)`. -/
theorem semicircle_Iic_lt {a b : ℝ} (hab : a < b) (ha : a < 2) (hb : -2 < b) :
    semicircle 0 1 (Iic a) < semicircle 0 1 (Iic b) := by
  have hd : Disjoint (Iic a) (Ioc a b) :=
    disjoint_left.2 fun x (hx : x ≤ a) hx' ↦ absurd hx (not_le.2 hx'.1)
  have h : semicircle 0 1 (Iic a) + semicircle 0 1 (Ioc a b) = semicircle 0 1 (Iic b) := by
    rw [← measure_union hd measurableSet_Ioc, Iic_union_Ioc_eq_Iic hab.le]
  rw [← h]
  exact ENNReal.lt_add_right (measure_ne_top _ _) (semicircle_Ioc_pos hab ha hb).ne'

/-- The standard semicircle distribution gives no mass to the half lines to the left of its
support. -/
theorem semicircle_Iic_eq_zero {x : ℝ} (hx : x < -2) : semicircle 0 1 (Iic x) = 0 := by
  have h := semicircle_apply_compl_Icc 0 1
  simp only [NNReal.coe_one, Real.sqrt_one, mul_one, zero_sub, zero_add] at h
  refine measure_mono_null (fun y hy ↦ ?_) h
  exact fun hy' ↦ absurd (hy'.1.trans hy) (not_le.2 hx)

/-- The standard semicircle distribution gives mass `1` to the half line up to the right edge
of its support. -/
theorem semicircle_Iic_two : semicircle 0 1 (Iic 2) = 1 := by
  have h := semicircle_apply_compl_Icc 0 1
  simp only [NNReal.coe_one, Real.sqrt_one, mul_one, zero_sub, zero_add] at h
  refine le_antisymm prob_le_one ?_
  rw [← (prob_compl_eq_zero_iff measurableSet_Icc).1 h]
  exact measure_mono Icc_subset_Iic_self

/-- The standard semicircle distribution gives mass `1 / 2` to the negative half line: it is
symmetric and has no atom at `0`. -/
theorem semicircle_Iic_zero : semicircle 0 1 (Iic 0) = 2⁻¹ := by
  have hsymm : (semicircle 0 1).map (-1 * ·) = semicircle 0 1 := by
    rw [semicircle_map_const_mul, mul_zero]
    congr 1
    refine NNReal.eq ?_
    change ((-1 : ℝ)) ^ 2 * 1 = 1
    norm_num
  have h1 : semicircle 0 1 (Iic 0) = semicircle 0 1 (Ici 0) := by
    conv_lhs => rw [← hsymm]
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
    congr 1
    ext x
    simp
  have h2 : semicircle 0 1 (Ici 0) = semicircle 0 1 (Ioi 0) := by
    refine le_antisymm ?_ (measure_mono Ioi_subset_Ici_self)
    calc semicircle 0 1 (Ici 0) = semicircle 0 1 ({0} ∪ Ioi 0) := by
          rw [union_comm, Ioi_union_left]
      _ ≤ semicircle 0 1 {0} + semicircle 0 1 (Ioi 0) := measure_union_le _ _
      _ = semicircle 0 1 (Ioi 0) := by
          rw [semicircle_apply_singleton 0 one_ne_zero, zero_add]
  have h3 : semicircle 0 1 (Iic 0) + semicircle 0 1 (Ioi 0) = 1 := by
    rw [← compl_Iic, measure_add_measure_compl measurableSet_Iic, measure_univ]
  rw [← h2, ← h1, ← two_mul] at h3
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])

/-- The standard semicircle distribution gives mass at most `(b - a) / π` to the interval
`(a, b]`: its density is at most `1 / π`. -/
theorem semicircle_Ioc_le (a b : ℝ) :
    semicircle 0 1 (Ioc a b) ≤ ENNReal.ofReal ((b - a) / Real.pi) := by
  rw [semicircle_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioc]
  calc ∫⁻ x in Ioc a b, semicirclePDF 0 1 x
      ≤ ∫⁻ _ in Ioc a b, ENNReal.ofReal Real.pi⁻¹ :=
        setLIntegral_mono measurable_const fun x _ ↦
          ENNReal.ofReal_le_ofReal (semicirclePDFReal_zero_one_le x)
    _ = ENNReal.ofReal ((b - a) / Real.pi) := by
        rw [setLIntegral_const, Real.volume_Ioc,
          ← ENNReal.ofReal_mul (inv_nonneg.2 Real.pi_pos.le)]
        congr 1
        ring

/-! ### The quantile function -/

/-- **The median of the standard semicircle distribution is `0`.** For a matrix of even size
`N > 0`, this is the classical location of the `N / 2`-th smallest eigenvalue, which has the
index `N / 2 - 1` in `Fin N`: the classical location of the index `k` is the quantile at
`(k + 1) / N`. -/
theorem quantile_semicircle_half : (semicircle 0 1).quantile (1 / 2) = 0 := by
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have ht' : ENNReal.ofReal (1 / 2) < semicircle 0 1 univ := by
    rw [measure_univ, ENNReal.ofReal_lt_one]
    norm_num
  have hhalf : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]
    simp
  refine le_antisymm ?_ ?_
  · rw [Measure.quantile_le_iff _ ht ht', semicircle_Iic_zero, hhalf]
  · by_contra hcon
    rw [not_le] at hcon
    have h1 := Measure.le_measure_Iic_quantile (semicircle 0 1) ht ht'
    have h2 := semicircle_Iic_lt hcon (by linarith) (by norm_num)
    rw [semicircle_Iic_zero, ← hhalf] at h2
    exact absurd h1 (not_le.2 h2)

/-- **The quantile of the standard semicircle distribution at `1` is the right edge `2`.** This
is the classical location of the largest eigenvalue. -/
theorem quantile_semicircle_one : (semicircle 0 1).quantile 1 = 2 := by
  have hmem : (2 : ℝ) ∈ {x : ℝ | ENNReal.ofReal 1 ≤ semicircle 0 1 (Iic x)} := by
    simp [semicircle_Iic_two]
  have hlb : ∀ x ∈ {x : ℝ | ENNReal.ofReal 1 ≤ semicircle 0 1 (Iic x)}, (2 : ℝ) ≤ x := by
    intro x hx
    by_contra hcon
    rw [not_le] at hcon
    have h := semicircle_Iic_lt hcon hcon (by norm_num)
    rw [semicircle_Iic_two] at h
    have hx' : ENNReal.ofReal 1 ≤ semicircle 0 1 (Iic x) := hx
    rw [ENNReal.ofReal_one] at hx'
    exact absurd hx' (not_le.2 h)
  exact le_antisymm (csInf_le ⟨2, hlb⟩ hmem) (le_csInf ⟨2, hmem⟩ hlb)

/-- The quantile function of the standard semicircle distribution is nondecreasing on
`(0, 1]`. The level `1` is included: the support is bounded, so the half lines of full mass
exist. -/
theorem quantile_semicircle_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 1) :
    (semicircle 0 1).quantile s ≤ (semicircle 0 1).quantile t := by
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hs' : ENNReal.ofReal s < semicircle 0 1 univ := by
    rw [measure_univ, ENNReal.ofReal_lt_one]
    linarith
  refine le_csInf ⟨2, ?_⟩ fun x hx ↦ ?_
  · rw [mem_ofPred_eq, semicircle_Iic_two]
    exact ENNReal.ofReal_le_one.2 ht
  · exact (Measure.quantile_le_iff _ hs hs').2 ((ENNReal.ofReal_le_ofReal hst).trans hx)

/-- For the standard semicircle distribution and a level `0 < t ≤ 1`, the quantile at `t` is at
most `x` exactly when `(-∞, x]` has mass at least `t`. For a general finite measure this holds
below the total mass (`Measure.quantile_le_iff`); here the level `1` is included. -/
theorem quantile_semicircle_le_iff {t x : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (semicircle 0 1).quantile t ≤ x ↔ t ≤ (semicircle 0 1).real (Iic x) := by
  rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  rcases ht1.lt_or_eq with h | rfl
  · exact Measure.quantile_le_iff _ ht (by rw [measure_univ, ENNReal.ofReal_lt_one]; exact h)
  · rw [quantile_semicircle_one, ENNReal.ofReal_one]
    constructor
    · intro hx
      rw [← semicircle_Iic_two]
      exact measure_mono (Iic_subset_Iic.2 hx)
    · intro hx
      by_contra hcon
      rw [not_le] at hcon
      have h := semicircle_Iic_lt hcon hcon (by norm_num)
      rw [semicircle_Iic_two] at h
      exact absurd hx (not_le.2 h)

/-- The quantiles of the standard semicircle distribution at the levels in `(0, 1]` are in the
support `[-2, 2]`. -/
theorem quantile_semicircle_mem_Icc {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (semicircle 0 1).quantile t ∈ Icc (-2 : ℝ) 2 := by
  refine ⟨?_, (quantile_semicircle_mono ht ht1 le_rfl).trans quantile_semicircle_one.le⟩
  refine le_csInf ⟨2, ?_⟩ fun x hx ↦ ?_
  · rw [mem_ofPred_eq, semicircle_Iic_two]
    exact ENNReal.ofReal_le_one.2 ht1
  · by_contra hcon
    rw [not_le] at hcon
    have hx' : ENNReal.ofReal t ≤ semicircle 0 1 (Iic x) := hx
    rw [semicircle_Iic_eq_zero hcon, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hx'
    linarith

/-- An interior quantile stays at distance at least `π * a` from either edge when both
tails have mass at least `a`. This uses only the upper bound on the density. -/
theorem abs_quantile_semicircle_le_of_margin {a t : ℝ} (ha : 0 < a)
    (ht : a ≤ t) (ht' : t ≤ 1 - a) :
    |(semicircle 0 1).quantile t| ≤ 2 - Real.pi * a := by
  let q := (semicircle 0 1).quantile t
  have hq := quantile_semicircle_mem_Icc (ha.trans_le ht) (by linarith)
  have he : (semicircle 0 1).real (Iic q) = t :=
    Measure.real_Iic_quantile (semicircle_apply_singleton 0 one_ne_zero)
      (ha.trans_le ht) (by linarith)
  have hleft : (semicircle 0 1).real (Iic (-2)) = 0 := by
    have h := semicircle_apply_compl_Icc 0 1
    simp only [NNReal.coe_one, Real.sqrt_one, mul_one, zero_sub, zero_add] at h
    have hs : Iio (-2 : ℝ) ⊆ (Icc (-2 : ℝ) 2)ᶜ :=
      fun _ hx hx' ↦ not_le_of_gt hx hx'.1
    rw [measureReal_def, ← measure_congr (Iio_ae_eq_Iic' (semicircle_apply_singleton 0
      one_ne_zero (-2))), measure_mono_null hs h, ENNReal.toReal_zero]
  have hright : (semicircle 0 1).real (Iic 2) = 1 := by
    rw [measureReal_def, semicircle_Iic_two, ENNReal.toReal_one]
  have bound (x y : ℝ) (hxy : x ≤ y) :
      ((semicircle 0 1).real (Iic y) - (semicircle 0 1).real (Iic x)) * Real.pi ≤ y - x := by
    have hu := measureReal_union_le (μ := semicircle 0 1) (Iic x) (Ioc x y)
    rw [Iic_union_Ioc_eq_Iic hxy] at hu
    have hb : (semicircle 0 1).real (Ioc x y) ≤ (y - x) / Real.pi := by
      have hn := sub_nonneg.mpr hxy
      rw [measureReal_def, ← ENNReal.toReal_ofReal (show 0 ≤ (y - x) / Real.pi by positivity)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (semicircle_Ioc_le x y)
    rw [← le_div_iff₀ Real.pi_pos]
    linarith
  have hl := bound (-2) q hq.1
  have hr := bound q 2 hq.2
  rw [hleft, he] at hl
  rw [hright, he] at hr
  change |q| ≤ _
  rw [abs_le]
  constructor <;> nlinarith [Real.pi_pos]

/-- The standard semicircle density has a positive lower bound at all quantiles in a
fixed bulk interval. -/
theorem exists_pos_le_semicirclePDFReal_quantile {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, a ≤ t → t ≤ 1 - a →
      c ≤ semicirclePDFReal 0 1 ((semicircle 0 1).quantile t) := by
  have h0 : 0 < 2 - Real.pi * a := by nlinarith [Real.pi_lt_four]
  have h1 : 2 - Real.pi * a < 2 := sub_lt_self _ (by positivity)
  refine ⟨(2 * Real.pi)⁻¹ * √(4 - (2 - Real.pi * a) ^ 2), ?_, ?_⟩
  · have : 0 < 4 - (2 - Real.pi * a) ^ 2 := by nlinarith
    positivity
  · intro t ht ht'
    rw [semicirclePDFReal_zero_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.sqrt_le_sqrt
    exact sub_le_sub_left (sq_le_sq.mpr ((abs_quantile_semicircle_le_of_margin ha ht ht').trans
      (le_abs_self _))) _

/-- The quantiles of the standard semicircle distribution at the levels between `1 / 8` and
`7 / 8` are in `[-17 / 10, 17 / 10]`, at a distance from the edges `±2`. The classical locations
of the eigenvalues of index between `N / 8` and `7 N / 8 - 1` are there. -/
theorem abs_quantile_semicircle_le {t : ℝ} (ht : 1 / 8 ≤ t) (ht' : t ≤ 7 / 8) :
    |(semicircle 0 1).quantile t| ≤ 17 / 10 := by
  refine (abs_quantile_semicircle_le_of_margin (a := 1 / 8) (by norm_num) ht
    (by linarith)).trans ?_
  linarith [Real.pi_gt_three]

/-- On `[-17 / 10, 17 / 10]` the density of the standard semicircle distribution is at least
`1 / 8`. -/
theorem one_div_eight_le_semicirclePDFReal_zero_one {x : ℝ} (hx : |x| ≤ 17 / 10) :
    1 / 8 ≤ semicirclePDFReal 0 1 x := by
  rw [semicirclePDFReal_zero_one]
  have h1 : (1 : ℝ) ≤ √(4 - x ^ 2) := by
    rw [Real.one_le_sqrt]
    nlinarith [abs_le.1 hx, sq_abs x, abs_nonneg x]
  have h2 : (1 / 8 : ℝ) ≤ (2 * Real.pi)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.pi_lt_four])
  calc (1 / 8 : ℝ) ≤ (2 * Real.pi)⁻¹ * 1 := by rwa [mul_one]
    _ ≤ (2 * Real.pi)⁻¹ * √(4 - x ^ 2) := by gcongr

end ProbabilityTheory
