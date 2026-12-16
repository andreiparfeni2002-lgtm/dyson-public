/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Compactness.Compact

/-!
# β-ensembles

The β-ensemble with potential `V` at inverse temperature `β` is the probability measure on
configurations `x : Fin N → ℝ` of `N` real particles with density proportional to

`∏ i < j, |x j - x i| ^ β * exp (-(β * N / 2) * ∑ i, V (x i))`.

For `β = 1, 2, 4` and `V x = x ^ 2 / 2` it is the law of the eigenvalues of the Gaussian
orthogonal, unitary and symplectic ensembles. That identification is a separate theorem: nothing in
this file mentions matrices.

## Conventions

* The potential enters as `exp (-(β * N / 2) * ∑ i, V (x i))`. This is the normalization of
  Bourgade, Mody and Pain, *Optimal local law and central limit theorem for β-ensembles*, (1.1).
  Guionnet, *The uses of Dyson–Schwinger equations*, Chapter 4, uses `exp (-β * N * ∑ i, V (x i))`,
  so her potential is half of ours.
* Bourgade, Mody and Pain order the particles. Here the measure on `Fin N → ℝ` is invariant
  under relabelling. Sorting the particles gives the ordered law.
* With `V x = x ^ 2 / 2`, the particles are of order one and the empirical measure converges to
  the semicircle law on `[-2, 2]`.

## Main definitions

* `ProbabilityTheory.betaEnsembleWeight`: the unnormalized density.
* `ProbabilityTheory.betaEnsemblePartition`: the partition function, in `ℝ≥0∞`.
* `ProbabilityTheory.betaEnsemble`: the β-ensemble, as a measure on `Fin N → ℝ`.
* `ProbabilityTheory.IsConfiningPotential`: a class of potentials for which the β-ensemble is a
  probability measure for every `N` and every `β > 0`.
* `ProbabilityTheory.gaussianBetaEnsemble`: the β-ensemble with potential `x ^ 2 / 2`.

## Junk values

`betaEnsemble V β N` is the zero measure when the partition function is `0` or `∞`. Results
that need a probability measure assume that the weight is integrable, or that the potential is
confining.
-/

@[expose] public section

open MeasureTheory Finset Filter
open scoped ENNReal

namespace ProbabilityTheory

variable {N : ℕ}

/-- The unnormalized density of the β-ensemble with potential `V` at inverse temperature `β`,
`∏ i < j, |x j - x i| ^ β * exp (-(β * N / 2) * ∑ i, V (x i))`.
For the same weight on ordered particles see Bourgade–Mody–Pain, (1.1). -/
noncomputable def betaEnsembleWeight (V : ℝ → ℝ) (β : ℝ) (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  (∏ i, ∏ j ∈ Ioi i, |x j - x i| ^ β) * Real.exp (-(β * N / 2) * ∑ i, V (x i))

/-- The partition function of the β-ensemble: the integral of `betaEnsembleWeight` over
`Fin N → ℝ`. It takes values in `ℝ≥0∞`, and for a measurable potential it is `∞` when the weight
is not integrable. -/
noncomputable def betaEnsemblePartition (V : ℝ → ℝ) (β : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (betaEnsembleWeight V β N x)

/-- The β-ensemble with potential `V` at inverse temperature `β`: the measure on configurations
`x : Fin N → ℝ` with density `betaEnsembleWeight V β N` with respect to Lebesgue measure,
normalized by `betaEnsemblePartition V β N`.

It is the zero measure when the partition function is `0` or `∞`. -/
noncomputable def betaEnsemble (V : ℝ → ℝ) (β : ℝ) (N : ℕ) : Measure (Fin N → ℝ) :=
  (betaEnsemblePartition V β N)⁻¹ •
    (volume : Measure (Fin N → ℝ)).withDensity
      fun x ↦ ENNReal.ofReal (betaEnsembleWeight V β N x)

/-- A potential is *confining* if it is continuous and grows faster than every multiple of
`log |x|` at infinity. Every polynomial of positive even degree with positive leading
coefficient is confining, and so is `|x|`.

Under this assumption the β-ensemble is a probability measure for every `N` and every `β > 0`.
The growth condition does not depend on `β` or on `N`.

No differentiability is asked: normalization does not need it. The loop equations differentiate
the potential and take `ContDiff ℝ 1 V` as a separate hypothesis. -/
structure IsConfiningPotential (V : ℝ → ℝ) : Prop where
  /-- A confining potential is continuous. -/
  continuous : Continuous V
  /-- A confining potential grows faster than every multiple of `log |x|`. -/
  tendsto_div_log : Tendsto (fun x ↦ V x / Real.log |x|) (cocompact ℝ) atTop

/-! ### The weight -/

/-- The weight of the β-ensemble is nonnegative. -/
theorem betaEnsembleWeight_nonneg (V : ℝ → ℝ) (β : ℝ) (x : Fin N → ℝ) :
    0 ≤ betaEnsembleWeight V β N x :=
  mul_nonneg
    (prod_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (Real.exp_pos _).le

/-- The weight of the β-ensemble is positive at configurations of distinct particles. -/
theorem betaEnsembleWeight_pos (V : ℝ → ℝ) (β : ℝ) {x : Fin N → ℝ} (hx : Function.Injective x) :
    0 < betaEnsembleWeight V β N x :=
  mul_pos
    (prod_pos fun _ _ ↦ prod_pos fun _ hj ↦
      Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hx.ne (mem_Ioi.mp hj).ne'))) β)
    (Real.exp_pos _)

/-- For `β ≠ 0` the weight of the β-ensemble vanishes where two particles coincide. -/
theorem betaEnsembleWeight_eq_zero_of_not_injective (V : ℝ → ℝ) {β : ℝ} (hβ : β ≠ 0)
    {x : Fin N → ℝ} (hx : ¬Function.Injective x) : betaEnsembleWeight V β N x = 0 := by
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, x a = x b ∧ a ≠ b := by
    simpa [Function.Injective] using hx
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  refine mul_eq_zero_of_left (prod_eq_zero (mem_univ a) (prod_eq_zero (mem_Ioi.mpr hlt) ?_)) _
  rw [hab, sub_self, abs_zero, Real.zero_rpow hβ]

/-- The weight of the β-ensemble is continuous when the potential is and `β ≥ 0`. -/
theorem continuous_betaEnsembleWeight {V : ℝ → ℝ} (hV : Continuous V) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) : Continuous (betaEnsembleWeight V β N) := by
  change Continuous fun x : Fin N → ℝ ↦
    (∏ i, ∏ j ∈ Ioi i, |x j - x i| ^ β) * Real.exp (-(β * N / 2) * ∑ i, V (x i))
  refine Continuous.mul ?_ ?_
  · exact continuous_finsetProd _ fun i _ ↦ continuous_finsetProd _ fun j _ ↦
      ((continuous_apply j).sub (continuous_apply i)).abs.rpow_const fun _ ↦ Or.inr hβ
  · exact Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun i _ ↦ hV.comp (continuous_apply i)))

/-- The interaction term of the weight is a power of the absolute value of the Vandermonde
product `∏ i < j, (x j - x i)`. -/
theorem _root_.Fin.prod_prod_Ioi_abs_sub_rpow (β : ℝ) (x : Fin N → ℝ) :
    ∏ i, ∏ j ∈ Ioi i, |x j - x i| ^ β = |∏ i, ∏ j ∈ Ioi i, (x j - x i)| ^ β :=
  calc ∏ i, ∏ j ∈ Ioi i, |x j - x i| ^ β
      = ∏ i, (∏ j ∈ Ioi i, |x j - x i|) ^ β :=
        prod_congr rfl fun i _ ↦ Real.finsetProd_rpow _ _ (fun j _ ↦ abs_nonneg _) β
    _ = (∏ i, ∏ j ∈ Ioi i, |x j - x i|) ^ β :=
        Real.finsetProd_rpow _ _ (fun i _ ↦ prod_nonneg fun j _ ↦ abs_nonneg _) β
    _ = |∏ i, ∏ j ∈ Ioi i, (x j - x i)| ^ β := by simp_rw [abs_prod]

/-- The weight of the β-ensemble does not depend on the labelling of the particles. -/
theorem betaEnsembleWeight_comp_perm (V : ℝ → ℝ) (β : ℝ) (σ : Equiv.Perm (Fin N))
    (x : Fin N → ℝ) :
    betaEnsembleWeight V β N (x ∘ σ) = betaEnsembleWeight V β N x := by
  have hsum : ∑ i, V ((x ∘ σ) i) = ∑ i, V (x i) := Equiv.sum_comp σ fun i ↦ V (x i)
  have hprod : |∏ i, ∏ j ∈ Ioi i, ((x ∘ σ) j - (x ∘ σ) i)| = |∏ i, ∏ j ∈ Ioi i, (x j - x i)| := by
    have h := σ.prod_Ioi_comp_eq_sign_mul_prod (f := fun i j ↦ x j - x i)
      fun i j ↦ (neg_sub (x i) (x j)).symm
    simp only [Function.comp_apply]
    rw [h, abs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  unfold betaEnsembleWeight
  rw [Fin.prod_prod_Ioi_abs_sub_rpow β (x ∘ σ), Fin.prod_prod_Ioi_abs_sub_rpow β x, hsum, hprod]

/-! ### Integrability of the weight -/

/-- In the product over pairs `i < j` of `a i * a j`, every index occurs `N - 1` times. -/
theorem _root_.Fin.prod_prod_Ioi_mul {M : Type*} [CommMonoid M] (a : Fin N → M) :
    ∏ i, ∏ j ∈ Ioi i, (a i * a j) = ∏ i, a i ^ (N - 1) :=
  calc ∏ i, ∏ j ∈ Ioi i, (a i * a j)
      = (∏ i, ∏ j ∈ Ioi i, a i) * ∏ i, ∏ j ∈ Ioi i, a j := by
        simp_rw [prod_mul_distrib]
    _ = (∏ i, ∏ j ∈ Ioi i, a i) * ∏ j, ∏ i ∈ Iio j, a j := by
        congr 1
        exact prod_comm' (by simp)
    _ = ∏ i, a i ^ (N - 1) := by
        simp_rw [prod_const, ← prod_mul_distrib, ← pow_add, Fin.card_Ioi, Fin.card_Iio]
        refine prod_congr rfl fun i _ ↦ ?_
        have := i.isLt
        congr 1
        omega

/-- The weight of the β-ensemble is bounded by a product of functions of one particle each. -/
theorem betaEnsembleWeight_le_prod (V : ℝ → ℝ) {β : ℝ} (hβ : 0 ≤ β) (x : Fin N → ℝ) :
    betaEnsembleWeight V β N x ≤
      ∏ i, ((1 + |x i|) ^ (β * (N - 1 : ℕ)) * Real.exp (-(β * N / 2) * V (x i))) := by
  have hint : ∏ i, ∏ j ∈ Ioi i, |x j - x i| ^ β ≤ ∏ i, (1 + |x i|) ^ (β * (N - 1 : ℕ)) :=
    calc ∏ i, ∏ j ∈ Ioi i, |x j - x i| ^ β
        ≤ ∏ i, ∏ j ∈ Ioi i, ((1 + |x i|) ^ β * (1 + |x j|) ^ β) := by
          refine prod_le_prod₀ (fun i _ ↦ prod_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            fun i _ ↦ prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) fun j _ ↦ ?_
          have hi : 0 ≤ 1 + |x i| := by positivity
          have hj : 0 ≤ 1 + |x j| := by positivity
          rw [← Real.mul_rpow hi hj]
          refine Real.rpow_le_rpow (abs_nonneg _) ?_ hβ
          have h1 := neg_abs_le (x j)
          have h2 := le_abs_self (x j)
          have h3 := neg_abs_le (x i)
          have h4 := le_abs_self (x i)
          have h5 := mul_nonneg (abs_nonneg (x i)) (abs_nonneg (x j))
          exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      _ = ∏ i, ((1 + |x i|) ^ β) ^ (N - 1) := Fin.prod_prod_Ioi_mul _
      _ = ∏ i, (1 + |x i|) ^ (β * (N - 1 : ℕ)) :=
          prod_congr rfl fun i _ ↦
            (Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ 1 + |x i|) β (N - 1)).symm
  unfold betaEnsembleWeight
  rw [prod_mul_distrib, mul_sum, Real.exp_sum]
  exact mul_le_mul_of_nonneg_right hint (prod_nonneg fun i _ ↦ (Real.exp_pos _).le)

/-- If `V` is continuous and grows faster than every multiple of `log |t|`, then
`(1 + |t|) ^ a * exp (-c * V t)` is integrable on `ℝ` for every `a ≥ 0` and `c > 0`. -/
theorem _root_.MeasureTheory.integrable_one_add_abs_rpow_mul_exp_neg {V : ℝ → ℝ}
    (hV : Continuous V) (hV' : Tendsto (fun t ↦ V t / Real.log |t|) (cocompact ℝ) atTop)
    {a : ℝ} (ha : 0 ≤ a) {c : ℝ} (hc : 0 < c) :
    Integrable fun t : ℝ ↦ (1 + |t|) ^ a * Real.exp (-c * V t) := by
  have hcont : Continuous fun t : ℝ ↦ (1 + |t|) ^ a * Real.exp (-c * V t) :=
    ((continuous_const.add continuous_abs).rpow_const fun _ ↦ Or.inr ha).mul
      (Real.continuous_exp.comp (continuous_const.mul hV))
  -- Outside a compact set the function is at most `(1 + t ^ 2)⁻¹`.
  have hev : ∀ᶠ t in cocompact ℝ,
      (1 + |t|) ^ a * Real.exp (-c * V t) ≤ (1 + t ^ 2)⁻¹ := by
    filter_upwards [hV'.eventually_ge_atTop ((2 * a + 3) / c),
      (tendsto_norm_cocompact_atTop (E := ℝ)).eventually_ge_atTop 2] with t ht1 ht2
    rw [Real.norm_eq_abs] at ht2
    have hL : 0 < Real.log |t| := Real.log_pos (by linarith)
    have hVL : (2 * a + 3) * Real.log |t| ≤ V t * c := (div_le_div_iff₀ hc hL).mp ht1
    have hsq : 2 * |t| ≤ |t| * |t| := mul_le_mul_of_nonneg_right ht2 (abs_nonneg t)
    have hpos1 : (0 : ℝ) < 1 + |t| := by positivity
    have hpos2 : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have hl1 : Real.log (1 + |t|) ≤ 2 * Real.log |t| := by
      have h := Real.log_le_log hpos1 (by nlinarith : 1 + |t| ≤ |t| ^ 2)
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hl2 : Real.log (1 + t ^ 2) ≤ 3 * Real.log |t| := by
      have h3 : 1 + t ^ 2 ≤ |t| ^ 3 := by
        rw [← sq_abs t]
        nlinarith [mul_le_mul_of_nonneg_right ht2 (sq_nonneg |t|)]
      have h := Real.log_le_log hpos2 h3
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hl3 : Real.log (1 + |t|) * a ≤ 2 * Real.log |t| * a :=
      mul_le_mul_of_nonneg_right hl1 ha
    calc (1 + |t|) ^ a * Real.exp (-c * V t)
        = Real.exp (Real.log (1 + |t|) * a + -c * V t) := by
          rw [Real.rpow_def_of_pos hpos1 a, Real.exp_add]
      _ ≤ Real.exp (-Real.log (1 + t ^ 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = (1 + t ^ 2)⁻¹ := by rw [Real.exp_neg, Real.exp_log hpos2]
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp hev
  have h1 : IntegrableOn (fun t : ℝ ↦ (1 + |t|) ^ a * Real.exp (-c * V t)) K :=
    hcont.continuousOn.integrableOn_compact hK
  have h2 : IntegrableOn (fun t : ℝ ↦ (1 + |t|) ^ a * Real.exp (-c * V t)) Kᶜ := by
    refine Integrable.mono' (integrable_inv_one_add_sq.integrableOn (s := Kᶜ))
      hcont.aestronglyMeasurable ?_
    refine (ae_restrict_iff' hK.measurableSet.compl).mpr (Eventually.of_forall fun t ht ↦ ?_)
    have hnn : 0 ≤ (1 + |t|) ^ a * Real.exp (-c * V t) := by positivity
    rw [Real.norm_of_nonneg hnn]
    exact hKs ht
  have h := h1.union h2
  rwa [Set.union_compl_self, integrableOn_univ] at h

/-- For a confining potential and `β > 0`, the weight of the β-ensemble is integrable. -/
theorem integrable_betaEnsembleWeight {V : ℝ → ℝ} (hV : IsConfiningPotential V) {β : ℝ}
    (hβ : 0 < β) (N : ℕ) :
    Integrable (betaEnsembleWeight V β N) := by
  refine Integrable.mono' (g := fun x : Fin N → ℝ ↦
      ∏ i, ((1 + |x i|) ^ (β * (N - 1 : ℕ)) * Real.exp (-(β * N / 2) * V (x i)))) ?_
    (continuous_betaEnsembleWeight hV.continuous hβ.le N).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  · exact Integrable.fintype_prod (μ := fun _ ↦ volume)
      (f := fun _ t ↦ (1 + |t|) ^ (β * (N - 1 : ℕ)) * Real.exp (-(β * N / 2) * V t)) fun i ↦
        integrable_one_add_abs_rpow_mul_exp_neg hV.continuous hV.tendsto_div_log
          (mul_nonneg hβ.le (Nat.cast_nonneg _))
          (div_pos (mul_pos hβ (Nat.cast_pos.mpr i.pos)) two_pos)
  · rw [Real.norm_of_nonneg (betaEnsembleWeight_nonneg V β x)]
    exact betaEnsembleWeight_le_prod V hβ.le x

/-! ### The partition function and the measure -/

/-- The partition function is positive when the potential is continuous and `β ≥ 0`. -/
theorem betaEnsemblePartition_pos_of_continuous {V : ℝ → ℝ} (hV : Continuous V) {β : ℝ}
    (hβ : 0 ≤ β) (N : ℕ) :
    0 < betaEnsemblePartition V β N := by
  have hcont := continuous_betaEnsembleWeight hV hβ N
  have hopen : IsOpen (betaEnsembleWeight V β N ⁻¹' Set.Ioi 0) := isOpen_Ioi.preimage hcont
  have hne : (betaEnsembleWeight V β N ⁻¹' Set.Ioi 0).Nonempty :=
    ⟨fun i ↦ ((i : ℕ) : ℝ), betaEnsembleWeight_pos V β (Nat.cast_injective.comp Fin.val_injective)⟩
  rw [betaEnsemblePartition, lintegral_pos_iff_support hcont.measurable.ennreal_ofReal]
  refine (hopen.measure_pos volume hne).trans_le (measure_mono fun x hx ↦ ?_)
  simpa using hx

/-- For a confining potential and `β > 0`, the partition function is positive. -/
theorem betaEnsemblePartition_pos {V : ℝ → ℝ} (hV : IsConfiningPotential V) {β : ℝ}
    (hβ : 0 < β) (N : ℕ) :
    0 < betaEnsemblePartition V β N :=
  betaEnsemblePartition_pos_of_continuous hV.continuous hβ.le N

/-- For a confining potential and `β > 0`, the partition function is finite. -/
theorem betaEnsemblePartition_lt_top {V : ℝ → ℝ} (hV : IsConfiningPotential V) {β : ℝ}
    (hβ : 0 < β) (N : ℕ) :
    betaEnsemblePartition V β N < ∞ :=
  (integrable_betaEnsembleWeight hV hβ N).lintegral_lt_top

/-- The β-ensemble is a probability measure as soon as its partition function is neither `0` nor
`∞`, for any potential, any `β` and any `N`. -/
theorem isProbabilityMeasure_betaEnsemble_of_partition {V : ℝ → ℝ} {β : ℝ} {N : ℕ}
    (h0 : betaEnsemblePartition V β N ≠ 0) (htop : betaEnsemblePartition V β N ≠ ∞) :
    IsProbabilityMeasure (betaEnsemble V β N) := by
  refine ⟨?_⟩
  rw [betaEnsemble, smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 htop

/-- For a confining potential and `β > 0`, the β-ensemble is a probability measure. -/
theorem isProbabilityMeasure_betaEnsemble {V : ℝ → ℝ} (hV : IsConfiningPotential V) {β : ℝ}
    (hβ : 0 < β) (N : ℕ) :
    IsProbabilityMeasure (betaEnsemble V β N) :=
  isProbabilityMeasure_betaEnsemble_of_partition (betaEnsemblePartition_pos hV hβ N).ne'
    (betaEnsemblePartition_lt_top hV hβ N).ne

/-- The β-ensemble is invariant under relabelling the particles. -/
theorem betaEnsemble_map_comp_perm (V : ℝ → ℝ) (β : ℝ) (σ : Equiv.Perm (Fin N)) :
    (betaEnsemble V β N).map (fun x ↦ x ∘ σ) = betaEnsemble V β N := by
  -- Relabelling is a measurable equivalence that preserves Lebesgue measure.
  obtain ⟨e, he, hmp⟩ : ∃ e : (Fin N → ℝ) ≃ᵐ (Fin N → ℝ),
      (⇑e = fun x ↦ x ∘ σ) ∧ MeasurePreserving e volume volume := by
    refine ⟨MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) σ.symm, ?_,
      volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) σ.symm⟩
    funext x i
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) σ.symm x (σ i)
    rw [Equiv.symm_apply_apply] at h
    exact h
  have hw : ∀ x, ENNReal.ofReal (betaEnsembleWeight V β N (e x)) =
      ENNReal.ofReal (betaEnsembleWeight V β N x) := fun x ↦ by
    rw [he, betaEnsembleWeight_comp_perm]
  have hmap : (betaEnsemble V β N).map (fun x ↦ x ∘ σ) = (betaEnsemble V β N).map e := by
    rw [he]
  rw [hmap]
  ext s hs
  rw [e.map_apply]
  unfold betaEnsemble
  rw [smul_apply, smul_apply, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs,
    ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs]
  congr 1
  -- No measurability of the weight is needed: this is a change of variables along `e`.
  calc ∫⁻ x, (e ⁻¹' s).indicator (fun x ↦ ENNReal.ofReal (betaEnsembleWeight V β N x)) x
      = ∫⁻ x, s.indicator (fun x ↦ ENNReal.ofReal (betaEnsembleWeight V β N x)) (e x) :=
        lintegral_congr fun x ↦ by
          by_cases hx : e x ∈ s
          · rw [Set.indicator_of_mem (show x ∈ e ⁻¹' s from hx), Set.indicator_of_mem hx, hw]
          · rw [Set.indicator_of_notMem (show x ∉ e ⁻¹' s from hx), Set.indicator_of_notMem hx]
    _ = ∫⁻ x, s.indicator (fun x ↦ ENNReal.ofReal (betaEnsembleWeight V β N x)) x :=
        (hmp.lintegral_map_equiv _ e).symm

/-! ### Integrals against the ensemble -/

/-- An integral against the β-ensemble is the integral against the weight, divided by the
partition function. No integrability is needed: this is an identity between Bochner integrals in
mathlib's convention, both sides being `0` when `Φ` is not integrable, or when `E` is not
complete. It is the formula for an expectation when `E` is complete and `Φ` is integrable. -/
theorem integral_betaEnsemble {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : ℝ → ℝ}
    (hV : Continuous V) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) (Φ : (Fin N → ℝ) → E) :
    ∫ x, Φ x ∂(betaEnsemble V β N) =
      (betaEnsemblePartition V β N)⁻¹.toReal • ∫ x, betaEnsembleWeight V β N x • Φ x := by
  rw [betaEnsemble, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul
    (continuous_betaEnsembleWeight hV hβ N).measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (betaEnsembleWeight_nonneg V β _)]

/-- When the weight is integrable, a function is integrable against the β-ensemble if and only
if its product with the weight is integrable. -/
theorem integrable_betaEnsemble_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : ℝ → ℝ} (hV : Continuous V) {β : ℝ} (hβ : 0 ≤ β)
    (hZ : Integrable (betaEnsembleWeight V β N)) {Φ : (Fin N → ℝ) → E} :
    Integrable Φ (betaEnsemble V β N) ↔
      Integrable fun x ↦ betaEnsembleWeight V β N x • Φ x := by
  have hZt : betaEnsemblePartition V β N ≠ ∞ := hZ.lintegral_lt_top.ne
  rw [betaEnsemble, integrable_smul_measure (ENNReal.inv_ne_zero.mpr hZt)
    (ENNReal.inv_ne_top.mpr (betaEnsemblePartition_pos_of_continuous hV hβ N).ne'),
    integrable_withDensity_iff_integrable_smul'
      (continuous_betaEnsembleWeight hV hβ N).measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (betaEnsembleWeight_nonneg V β _)]

/-! ### The Gaussian case -/

/-- The Gaussian β-ensemble, also called the Hermite β-ensemble: the β-ensemble with the
quadratic potential `x ^ 2 / 2`. Its density is proportional to
`∏ i < j, |x j - x i| ^ β * exp (-(β * N / 4) * ∑ i, x i ^ 2)`.

For `β = 1` and `β = 2` this is the joint law of the eigenvalues, in uniformly random order, of
`gaussianOrthogonalEnsemble` and `gaussianUnitaryEnsemble` divided by `√N`, so that the spectrum
fills `[-2, 2]`. That fact is classical. It is stated, and not proved, in
`Dyson/Universality/GaussianEigenvalues.lean`; the one-particle case `β = 2` is
`gaussianBetaEnsemble_two_one_map_apply_zero`. -/
noncomputable abbrev gaussianBetaEnsemble (β : ℝ) (N : ℕ) : Measure (Fin N → ℝ) :=
  betaEnsemble (fun x ↦ x ^ 2 / 2) β N

/-- The quadratic potential `x ^ 2 / 2` is confining. -/
theorem isConfiningPotential_sq_div_two : IsConfiningPotential fun x ↦ x ^ 2 / 2 where
  continuous := (continuous_id.pow 2).div_const 2
  tendsto_div_log := by
    -- For `y > 1`, `log y ≤ y`, so `y ^ 2 / 2 / log y ≥ y / 2`.
    have h : Tendsto (fun y : ℝ ↦ y ^ 2 / 2 / Real.log y) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
      have hlog : 0 < Real.log y := Real.log_pos hy
      have hle : Real.log y ≤ y :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      change y / 2 ≤ y ^ 2 / 2 / Real.log y
      rw [le_div_iff₀ hlog]
      nlinarith [mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℝ) ≤ y / 2)]
    refine (h.comp tendsto_norm_cocompact_atTop).congr fun x ↦ ?_
    simp only [Function.comp_apply, Real.norm_eq_abs, sq_abs]

/-- The potential `|x|` is confining, although it is not differentiable at `0`. -/
theorem isConfiningPotential_abs : IsConfiningPotential fun x ↦ |x| where
  continuous := continuous_abs
  tendsto_div_log := by
    -- For `y > 1`, `log y ≤ 2 √y`, so `y / log y ≥ √y / 2`.
    have h : Tendsto (fun y : ℝ ↦ y / Real.log y) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_
        (Real.tendsto_sqrt_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
      have hlog : 0 < Real.log y := Real.log_pos hy
      have hs : 0 < √y := Real.sqrt_pos.2 (by linarith)
      have hle : Real.log y ≤ 2 * √y := by
        have h1 := Real.log_le_sub_one_of_pos hs
        rw [Real.log_sqrt (by linarith)] at h1
        linarith
      have hy2 : √y * √y = y := Real.mul_self_sqrt (by linarith)
      change √y / 2 ≤ y / Real.log y
      rw [le_div_iff₀ hlog]
      nlinarith [mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ √y / 2)]
    refine (h.comp tendsto_norm_cocompact_atTop).congr fun x ↦ ?_
    simp only [Function.comp_apply, Real.norm_eq_abs]

/-- A known-answer test of the normalization: for one particle and `β = 2`, the Gaussian
β-ensemble is the standard Gaussian. -/
theorem gaussianBetaEnsemble_two_one_map_apply_zero :
    (gaussianBetaEnsemble 2 1).map (fun x ↦ x 0) = gaussianReal 0 1 := by
  -- With one particle the weight is `exp (-x ^ 2 / 2)`, a multiple of the Gaussian density.
  have hw : ∀ x : Fin 1 → ℝ,
      betaEnsembleWeight (fun t ↦ t ^ 2 / 2) 2 1 x = Real.exp (-(x 0) ^ 2 / 2) := fun x ↦ by
    have hprod : ∏ i : Fin 1, ∏ j ∈ Ioi i, |x j - x i| ^ (2 : ℝ) = 1 :=
      prod_eq_one fun i _ ↦ prod_eq_one fun j hj ↦
        absurd (Subsingleton.elim i j) (mem_Ioi.mp hj).ne
    rw [betaEnsembleWeight, hprod, one_mul, Fin.sum_univ_one]
    congr 1
    push_cast
    ring
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hkey : ∀ x : Fin 1 → ℝ, ENNReal.ofReal (betaEnsembleWeight (fun t ↦ t ^ 2 / 2) 2 1 x) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi)) * gaussianPDF 0 1 (x 0) := fun x ↦ by
    rw [hw x, gaussianPDF, gaussianPDFReal, ← ENNReal.ofReal_mul hpos.le]
    congr 1
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_inv_cancel_left₀ hpos.ne']
  have hG : Measurable (gaussianPDF 0 1) := measurable_gaussianPDF 0 1
  have hGc : Measurable fun x : Fin 1 → ℝ ↦ gaussianPDF 0 1 (x 0) :=
    hG.comp (measurable_pi_apply 0)
  have hG1 : ∫⁻ t, gaussianPDF 0 1 t = 1 := lintegral_gaussianPDFReal_eq_one 0 one_ne_zero
  have hmp : MeasurePreserving (fun x : Fin 1 → ℝ ↦ x 0) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  have hZ : betaEnsemblePartition (fun t ↦ t ^ 2 / 2) 2 1 =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi)) := by
    rw [betaEnsemblePartition]
    simp_rw [hkey]
    rw [lintegral_const_mul _ hGc, hmp.lintegral_comp hG, hG1, mul_one]
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply 0) hs, gaussianReal_apply 0 one_ne_zero s,
    gaussianBetaEnsemble, betaEnsemble, smul_apply, hZ,
    withDensity_apply _ (measurable_pi_apply 0 hs), smul_eq_mul]
  simp_rw [hkey]
  rw [lintegral_const_mul _ hGc, hmp.setLIntegral_comp_preimage hs hG, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, one_mul]

end ProbabilityTheory
