/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integration in one coordinate of `Fin N → ℝ`

Two facts about Lebesgue measure on `Fin N → ℝ`, both obtained by integrating first in a single
coordinate.

## Main results

* `MeasureTheory.integral_eq_zero_of_hasDerivAt_update`: the integral of a partial derivative of
  a continuous function with compact support is zero. The derivative may fail to exist on a
  countable subset of each line parallel to the coordinate axis, which is what a function with
  singularities on the diagonals `x i = x j` needs.
* `MeasureTheory.locallyIntegrable_abs_sub_rpow`: `|x i - x j| ^ r` is locally integrable for
  `r > -1`.

The first is stated for functions with values in a real normed space. If the space is not
complete, mathlib's integral is `0` by convention and the statement holds for that reason; it
has content for a Banach space.

## Why not mathlib's integration by parts

`integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable` needs a derivative at every
point of the support. For `0 < β ≤ 1` the weight of a β-ensemble is continuous but has no
derivative where two particles meet.
-/

@[expose] public section

open Filter Set Topology Metric
open scoped ENNReal

namespace MeasureTheory

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The integral of a partial derivative -/

/-- On the real line: if `h` is continuous and vanishes outside a bounded set, and has derivative
`h'` outside a countable set, with `h'` integrable, then the integral of `h'` is zero. -/
theorem integral_eq_zero_of_hasDerivAt_off_countable {h h' : ℝ → E} (hc : Continuous h)
    {R : ℝ} (hR : ∀ t, R < |t| → h t = 0) (h'i : Integrable h') {s : Set ℝ} (hs : s.Countable)
    (hd : ∀ t ∉ s, HasDerivAt h (h' t) t) : ∫ t, h' t = 0 := by
  by_cases hE : CompleteSpace E
  swap
  · exact integral_of_not_completeSpace hE
  have key : ∀ᶠ n : ℕ in atTop, ∫ t in (-(n : ℝ))..n, h' t = 0 := by
    filter_upwards [eventually_gt_atTop ⌈R⌉₊] with n hn
    have hRn : R < n := (Nat.le_ceil R).trans_lt (by exact_mod_cast hn)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [integral_eq_of_hasDerivAt_off_countable_of_le h h' (by linarith) hs hc.continuousOn
      (fun t ht ↦ hd t ht.2) h'i.intervalIntegrable,
      hR n (by rwa [abs_of_nonneg hn0]), hR (-n) (by rwa [abs_neg, abs_of_nonneg hn0]), sub_zero]
  have lim := intervalIntegral_tendsto_integral h'i
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  exact tendsto_nhds_unique lim (tendsto_const_nhds.congr' (key.mono fun n hn ↦ hn.symm))

/-- **The integral of a partial derivative vanishes.** Let `F` be continuous with compact support
on `Fin N → ℝ`. Suppose that on every line parallel to the `i`-th axis, outside a countable set,
`F` has derivative `F'` in the `i`-th coordinate, and that `F'` is integrable. Then the integral
of `F'` is zero. -/
theorem integral_eq_zero_of_hasDerivAt_update (i : Fin N) {F F' : (Fin N → ℝ) → E}
    (hF : Continuous F) (hFc : HasCompactSupport F) (hF' : Integrable F')
    (hderiv : ∀ x : Fin N → ℝ, ∃ s : Set ℝ, s.Countable ∧ ∀ t ∉ s,
      HasDerivAt (fun u ↦ F (Function.update x i u)) (F' (Function.update x i t)) t) :
    ∫ x, F' x = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, C < ‖x‖ → F x = 0 := by
    obtain ⟨C, hC⟩ := hFc.isCompact.isBounded.exists_norm_le
    exact ⟨C, fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ (hC x hmem).not_gt hx⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm e
  have hG : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ F' (e.symm p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hF'
  rw [← hmp.integral_comp' F', Measure.volume_eq_prod, integral_prod_symm _ hG]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hG.prod_left_ae] with y hy
  have hsymm : ∀ u : ℝ, e.symm (u, y) = i.insertNth u y := fun u ↦ rfl
  simp only [hsymm, Pi.zero_apply] at hy ⊢
  obtain ⟨s, hs, hd⟩ := hderiv (i.insertNth 0 y)
  simp only [Fin.update_insertNth] at hd
  refine integral_eq_zero_of_hasDerivAt_off_countable (h := fun u ↦ F (i.insertNth u y))
    (R := C) ?_ (fun t ht ↦ hC _ (ht.trans_le ?_)) hy hs hd
  · have hu : ∀ x₀ : Fin (n + 1) → ℝ, Continuous fun u : ℝ ↦ Function.update x₀ i u :=
      fun x₀ ↦ continuous_const.update i continuous_id
    have hu' := hu (i.insertNth 0 y)
    simp only [Fin.update_insertNth] at hu'
    exact hF.comp hu'
  · have hle := norm_le_pi_norm (i.insertNth t y : Fin (n + 1) → ℝ) i
    simpa [Real.norm_eq_abs] using hle

/-! ### Local integrability of a power of the distance between two coordinates -/

/-- On the real line, `|v| ^ r` is locally integrable when `r > -1`. -/
theorem locallyIntegrable_abs_rpow {r : ℝ} (hr : -1 < r) :
    LocallyIntegrable fun v : ℝ ↦ |v| ^ r := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := -r) (by simp) (by simp; linarith)
    (ae_of_all _ fun v ↦ ?_) (by fun_prop : Measurable fun v : ℝ ↦ |v| ^ r).aestronglyMeasurable
  simp [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg v) r)]

/-- The function `|x i - x j| ^ r` is locally integrable on `Fin N → ℝ` when `r > -1`. -/
theorem locallyIntegrable_abs_sub_rpow (i j : Fin N) {r : ℝ} (hr : -1 < r) :
    LocallyIntegrable fun x : Fin N → ℝ ↦ |x i - x j| ^ r := by
  rcases eq_or_ne i j with rfl | hij
  · simpa using locallyIntegrable_const (μ := (volume : Measure (Fin N → ℝ))) ((0 : ℝ) ^ r)
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
  have hmeas : Measurable fun x : Fin (n + 1) → ℝ ↦ |x i - x (i.succAbove j')| ^ r := by
    fun_prop
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  -- the comparison function, in the coordinates `(x i, the other coordinates)`
  set ψ : ℝ → ℝ≥0∞ := (Icc (-(2 * M)) (2 * M)).indicator fun v ↦ ‖|v| ^ r‖ₑ with hψ
  have hψm : Measurable ψ := (by fun_prop : Measurable fun v : ℝ ↦ ‖|v| ^ r‖ₑ).indicator
    measurableSet_Icc
  set H : ℝ × (Fin n → ℝ) → ℝ≥0∞ :=
    fun p ↦ ψ (p.1 - p.2 j') * (closedBall (0 : Fin n → ℝ) M).indicator 1 p.2 with hH
  have hHm : Measurable H := by
    refine (hψm.comp (by fun_prop)).mul ?_
    exact (measurable_one.indicator measurableSet_closedBall).comp measurable_snd
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hle : ∀ x ∈ K, ‖|x i - x (i.succAbove j')| ^ r‖ₑ ≤ H (e x) := by
    intro x hx
    have hx' := hM x hx
    have h1 : |x i| ≤ M := (norm_le_pi_norm x i).trans hx'
    have h2 : |x (i.succAbove j')| ≤ M := (norm_le_pi_norm x _).trans hx'
    have hmem : x i - x (i.succAbove j') ∈ Icc (-(2 * M)) (2 * M) := by
      rw [abs_le] at h1 h2
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hball : (fun k ↦ x (i.succAbove k)) ∈ closedBall (0 : Fin n → ℝ) M := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg ((norm_nonneg x).trans hx')]
      exact fun k ↦ (norm_le_pi_norm x _).trans hx'
    have he : e x = (x i, fun k ↦ x (i.succAbove k)) := rfl
    rw [hH, he]
    simp only [hψ, indicator_of_mem hmem, indicator_of_mem hball, Pi.one_apply, mul_one, le_refl]
  have hK' : ∫⁻ v, ψ v < ∞ := by
    rw [hψ, lintegral_indicator measurableSet_Icc]
    exact ((locallyIntegrable_abs_rpow hr).integrableOn_isCompact isCompact_Icc).2
  calc ∫⁻ x in K, ‖|x i - x (i.succAbove j')| ^ r‖ₑ
      ≤ ∫⁻ x in K, H (e x) := setLIntegral_mono (hHm.comp e.measurable) hle
    _ ≤ ∫⁻ x, H (e x) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ p, H p ∂(volume.prod volume) := hmp.lintegral_comp hHm
    _ = ∫⁻ y, ∫⁻ u, H (u, y) := lintegral_prod_symm' H hHm
    _ = ∫⁻ y, (∫⁻ v, ψ v) * (closedBall (0 : Fin n → ℝ) M).indicator 1 y := by
        refine lintegral_congr fun y ↦ ?_
        simp only [hH]
        have hm : Measurable fun u : ℝ ↦ ψ (u - y j') := hψm.comp (measurable_id.sub_const _)
        rw [lintegral_mul_const _ hm, lintegral_sub_right_eq_self ψ (y j')]
    _ = (∫⁻ v, ψ v) * volume (closedBall (0 : Fin n → ℝ) M) := by
        rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_closedBall),
          lintegral_indicator_one measurableSet_closedBall]
    _ < ∞ := ENNReal.mul_lt_top hK' measure_closedBall_lt_top

end MeasureTheory
