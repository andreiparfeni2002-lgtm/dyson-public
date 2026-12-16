/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.Ensemble.Beta
public import Dyson.MeasureTheory.Integral.Coordinate
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The weight of a β-ensemble as a function of one particle

This file studies `betaEnsembleWeight V β N x` as a function of the position of a single particle,
the others being held fixed. This is what integration by parts against the weight needs, and so
what the loop equations rest on.

## Main results

* `ProbabilityTheory.betaEnsembleWeight_insertNth`: adding a particle at `a` to a configuration
  `y` multiplies the weight of `y` by `∏ j, |y j - a| ^ β * exp (-(β * N / 2) * V a)`. The
  remaining factor does not depend on `a`.
* `ProbabilityTheory.hasDerivAt_betaEnsembleWeight_update`: the derivative of the weight in the
  position of particle `i`, at a point where particle `i` meets no other particle, is the weight
  times `β * ∑ j ≠ i, (x i - x j)⁻¹ - β * N / 2 * V' (x i)`.
* `ProbabilityTheory.integrable_betaEnsembleWeight_mul_inv_sub_smul`: for `β > 0` the weight
  divided by `x i - x j` is locally integrable, although for `β < 1` it is unbounded near
  `x i = x j`.

## Conventions

A configuration with one particle singled out is written `i.insertNth a y`, with `a` the position
of particle `i` and `y : Fin n → ℝ` the positions of the others in their original order. Moving
particle `i` of a configuration `x` to `u` is `Function.update x i u`.
-/

@[expose] public section

open MeasureTheory Finset

namespace ProbabilityTheory

variable {n N : ℕ}

/-! ### Adding a particle -/

/-- The weight of a configuration with a particle added in front. -/
theorem betaEnsembleWeight_cons (V : ℝ → ℝ) (β : ℝ) (a : ℝ) (y : Fin n → ℝ) :
    betaEnsembleWeight V β (n + 1) (Fin.cons a y) =
      (∏ j, |y j - a| ^ β) * Real.exp (-(β * (n + 1 : ℕ) / 2) * V a) *
        ((∏ k, ∏ l ∈ Ioi k, |y l - y k| ^ β) *
          Real.exp (-(β * (n + 1 : ℕ) / 2) * ∑ k, V (y k))) := by
  rw [betaEnsembleWeight, Fin.prod_univ_succ, Fin.prod_Ioi_zero, Fin.sum_univ_succ]
  simp only [Fin.prod_Ioi_succ, Fin.cons_zero, Fin.cons_succ, mul_add, Real.exp_add]
  ring

/-- The weight of a configuration with a particle added in position `i`: the interaction of the
new particle with the others and its potential, times a factor that does not depend on where the
new particle is. -/
theorem betaEnsembleWeight_insertNth (V : ℝ → ℝ) (β : ℝ) (i : Fin (n + 1)) (a : ℝ)
    (y : Fin n → ℝ) :
    betaEnsembleWeight V β (n + 1) (i.insertNth a y) =
      (∏ j, |y j - a| ^ β) * Real.exp (-(β * (n + 1 : ℕ) / 2) * V a) *
        ((∏ k, ∏ l ∈ Ioi k, |y l - y k| ^ β) *
          Real.exp (-(β * (n + 1 : ℕ) / 2) * ∑ k, V (y k))) := by
  rw [← betaEnsembleWeight_cons, ← Fin.insertNth_comp_cycleRange_symm i a y,
    betaEnsembleWeight_comp_perm]

/-! ### The derivative in one particle -/

/-- The derivative of `u ↦ |a - u| ^ β` away from `a`, written so that no division by a power of
`|a - t|` appears. -/
theorem _root_.Real.hasDerivAt_abs_sub_rpow (a β : ℝ) {t : ℝ} (ht : a ≠ t) :
    HasDerivAt (fun u ↦ |a - u| ^ β) (|a - t| ^ β * (β * (t - a)⁻¹)) t := by
  have hv : a - t ≠ 0 := sub_ne_zero.mpr ht
  have h1 : HasDerivAt (fun u ↦ a - u) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub a
  have h2 := ((hasDerivAt_abs hv).comp t h1).rpow_const (p := β) (Or.inl (abs_ne_zero.mpr hv))
  refine h2.congr_deriv ?_
  simp only [Function.comp_apply]
  rw [Real.rpow_sub_one (abs_ne_zero.mpr hv)]
  have hta : t - a ≠ 0 := sub_ne_zero.mpr ht.symm
  rcases lt_or_gt_of_ne hv with h | h
  · rw [abs_of_neg h, sign_neg h]
    have : -(a - t) ≠ 0 := neg_ne_zero.mpr hv
    simp only [SignType.coe_neg, SignType.coe_one]
    field_simp
    ring
  · rw [abs_of_pos h, sign_pos h]
    simp only [SignType.coe_one]
    field_simp
    ring

/-- The derivative of the weight in the position of an added particle, at a point where it meets
none of the others. -/
theorem hasDerivAt_betaEnsembleWeight_insertNth {V : ℝ → ℝ} (β : ℝ) (i : Fin (n + 1))
    (y : Fin n → ℝ) {t : ℝ} (hV : DifferentiableAt ℝ V t) (ht : ∀ j, y j ≠ t) :
    HasDerivAt (fun u ↦ betaEnsembleWeight V β (n + 1) (i.insertNth u y))
      (betaEnsembleWeight V β (n + 1) (i.insertNth t y) *
        (β * ∑ j, (t - y j)⁻¹ - β * (n + 1 : ℕ) / 2 * deriv V t)) t := by
  simp_rw [betaEnsembleWeight_insertNth]
  have hP : HasDerivAt (fun u ↦ ∏ j, |y j - u| ^ β)
      ((∏ j, |y j - t| ^ β) * (β * ∑ j, (t - y j)⁻¹)) t := by
    have h := HasDerivAt.fun_finsetProd (u := univ)
      fun j _ ↦ Real.hasDerivAt_abs_sub_rpow (y j) β (ht j)
    refine h.congr_deriv ?_
    rw [mul_sum, mul_sum]
    refine (sum_congr rfl fun j hj ↦ ?_).symm
    rw [smul_eq_mul, ← prod_erase_mul univ (fun j ↦ |y j - t| ^ β) hj]
    ring
  have hE : HasDerivAt (fun u ↦ Real.exp (-(β * (n + 1 : ℕ) / 2) * V u))
      (Real.exp (-(β * (n + 1 : ℕ) / 2) * V t) * (-(β * (n + 1 : ℕ) / 2) * deriv V t)) t :=
    (hV.hasDerivAt.const_mul _).exp
  refine ((hP.mul hE).mul_const _).congr_deriv ?_
  ring

/-- **The derivative of the weight in the position of one particle.** Where particle `i` meets
no other particle, the weight is differentiable in the position of particle `i`, with logarithmic
derivative `β * ∑ j ≠ i, (x i - x j)⁻¹ - β * N / 2 * V' (x i)`.

This holds for every real `β`. The other particles need not be distinct: if two of them coincide
and `β ≠ 0`, both sides vanish. -/
theorem hasDerivAt_betaEnsembleWeight_update {V : ℝ → ℝ} (β : ℝ) (x : Fin N → ℝ) (i : Fin N)
    {t : ℝ} (hV : DifferentiableAt ℝ V t) (ht : ∀ j, j ≠ i → x j ≠ t) :
    HasDerivAt (fun u ↦ betaEnsembleWeight V β N (Function.update x i u))
      (betaEnsembleWeight V β N (Function.update x i t) *
        (β * ∑ j ∈ univ.erase i, (t - x j)⁻¹ - β * N / 2 * deriv V t)) t := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  simp_rw [← Fin.insertNth_removeNth i _ x]
  refine (hasDerivAt_betaEnsembleWeight_insertNth β i (i.removeNth x) hV
    fun j ↦ ht _ (Fin.succAbove_ne i j)).congr_deriv ?_
  congr 3
  exact (add_left_cancel ((add_sum_erase univ (fun j ↦ (t - x j)⁻¹) (mem_univ i)).trans
    (Fin.sum_univ_succAbove (fun j ↦ (t - x j)⁻¹) i))).symm

/-! ### Integrability near a collision -/

/-- For `β > 0`, the weight divided by the distance between two particles is locally integrable:
multiplied by a continuous function with compact support, it is integrable.

For `β < 1` the quotient is unbounded near `x i = x j`, and it need not be integrable over the
whole space even when the weight is. -/
theorem integrable_betaEnsembleWeight_mul_inv_sub_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : ℝ → ℝ} (hV : Continuous V) {β : ℝ} (hβ : 0 < β) (i j : Fin N)
    {ψ : (Fin N → ℝ) → E} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Integrable fun x : Fin N → ℝ ↦ (betaEnsembleWeight V β N x * (x i - x j)⁻¹) • ψ x := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
  -- The weight is `|x j - x i| ^ β` times a continuous function `G`.
  let G : (Fin (n + 1) → ℝ) → ℝ := fun x ↦
    (∏ k ∈ univ.erase j', |x (i.succAbove k) - x i| ^ β) *
      Real.exp (-(β * (n + 1 : ℕ) / 2) * V (x i)) *
      ((∏ k, ∏ l ∈ Ioi k, |x (i.succAbove l) - x (i.succAbove k)| ^ β) *
        Real.exp (-(β * (n + 1 : ℕ) / 2) * ∑ k, V (x (i.succAbove k))))
  have hGc : Continuous G := by
    have hpow : ∀ a b : Fin (n + 1), Continuous fun x : Fin (n + 1) → ℝ ↦ |x a - x b| ^ β :=
      fun a b ↦ ((continuous_apply a).sub (continuous_apply b)).abs.rpow_const
        fun _ ↦ Or.inr hβ.le
    have hsum : Continuous fun x : Fin (n + 1) → ℝ ↦ ∑ k, V (x (i.succAbove k)) :=
      continuous_finsetSum _ fun k _ ↦ hV.comp (continuous_apply (i.succAbove k))
    have hprod1 : Continuous fun x : Fin (n + 1) → ℝ ↦
        ∏ k ∈ univ.erase j', |x (i.succAbove k) - x i| ^ β :=
      continuous_finsetProd _ fun k _ ↦ hpow _ _
    have hprod2 : Continuous fun x : Fin (n + 1) → ℝ ↦
        ∏ k, ∏ l ∈ Ioi k, |x (i.succAbove l) - x (i.succAbove k)| ^ β :=
      continuous_finsetProd _ fun k _ ↦ continuous_finsetProd _ fun l _ ↦ hpow _ _
    exact (hprod1.mul (Real.continuous_exp.comp
      (continuous_const.mul (hV.comp (continuous_apply i))))).mul
      (hprod2.mul (Real.continuous_exp.comp (continuous_const.mul hsum)))
  have hG0 : ∀ x, 0 ≤ G x := fun x ↦ by positivity
  have hw : ∀ x : Fin (n + 1) → ℝ,
      betaEnsembleWeight V β (n + 1) x = |x (i.succAbove j') - x i| ^ β * G x := fun x ↦ by
    conv_lhs => rw [← Fin.insertNth_self_removeNth i x]
    rw [betaEnsembleWeight_insertNth, ← mul_prod_erase univ _ (mem_univ j')]
    simp only [G, Fin.removeNth]
    ring
  have hbound : ∀ x : Fin (n + 1) → ℝ,
      |betaEnsembleWeight V β (n + 1) x * (x i - x (i.succAbove j'))⁻¹| ≤
        G x * |x i - x (i.succAbove j')| ^ (β - 1) := fun x ↦ by
    have hR : 0 ≤ G x * |x i - x (i.succAbove j')| ^ (β - 1) :=
      mul_nonneg (hG0 x) (Real.rpow_nonneg (abs_nonneg _) _)
    rcases eq_or_ne (x i) (x (i.succAbove j')) with h | h
    · simpa [h] using hR
    · have hd : |x i - x (i.succAbove j')| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr h)
      rw [hw, abs_mul, abs_mul, abs_of_nonneg (hG0 x),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_inv,
        abs_sub_comm (x (i.succAbove j')) (x i), Real.rpow_sub_one hd]
      apply le_of_eq
      field_simp
  obtain ⟨C, hC⟩ := hψc.isCompact.exists_bound_of_continuousOn hGc.continuousOn
  obtain ⟨D, hD⟩ := hψ.bounded_above_of_compact_support hψc
  have hmeas : AEStronglyMeasurable (fun x : Fin (n + 1) → ℝ ↦
      (betaEnsembleWeight V β (n + 1) x * (x i - x (i.succAbove j'))⁻¹) • ψ x) volume :=
    (((continuous_betaEnsembleWeight hV hβ.le (n + 1)).measurable.mul
      (by fun_prop)).aestronglyMeasurable).smul hψ.aestronglyMeasurable
  refine Integrable.mono' (g := (tsupport ψ).indicator
    fun x ↦ C * D * |x i - x (i.succAbove j')| ^ (β - 1)) ?_ hmeas (ae_of_all _ fun x ↦ ?_)
  · exact IntegrableOn.integrable_indicator
      (((locallyIntegrable_abs_sub_rpow i (i.succAbove j')
        (by linarith : -1 < β - 1)).integrableOn_isCompact hψc.isCompact).const_mul (C * D))
      hψc.isCompact.measurableSet
  · by_cases hx : x ∈ tsupport ψ
    · rw [Set.indicator_of_mem hx, norm_smul, Real.norm_eq_abs]
      have h1 := hbound x
      have h2 : G x ≤ C := (Real.norm_of_nonneg (hG0 x)).symm.le.trans (hC x hx)
      have h3 : 0 ≤ |x i - x (i.succAbove j')| ^ (β - 1) := Real.rpow_nonneg (abs_nonneg _) _
      have h4 := hD x
      have h5 : 0 ≤ D := (norm_nonneg _).trans h4
      calc |betaEnsembleWeight V β (n + 1) x * (x i - x (i.succAbove j'))⁻¹| * ‖ψ x‖
          ≤ (G x * |x i - x (i.succAbove j')| ^ (β - 1)) * D :=
            mul_le_mul h1 h4 (norm_nonneg _) (mul_nonneg (hG0 x) h3)
        _ ≤ (C * |x i - x (i.succAbove j')| ^ (β - 1)) * D := by gcongr
        _ = C * D * |x i - x (i.succAbove j')| ^ (β - 1) := by ring
    · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, smul_zero, norm_zero]

end ProbabilityTheory
