/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The empirical measure of a finite family of points

For a finite family of points `x : ι → α`, its empirical measure is the average of the Dirac
masses at the points,

`Measure.empirical x = (card ι)⁻¹ • ∑ i, Measure.dirac (x i)`.

It is the measure written `L_N = N⁻¹ ∑ δ_{x i}` in random matrix theory: the empirical measure of
the particles of a β-ensemble, and the empirical spectral measure of a Hermitian matrix when `x`
lists its eigenvalues.

## Main definitions

* `MeasureTheory.Measure.empirical`: the empirical measure of a finite family.

## Main results

* `MeasureTheory.Measure.integral_empirical`: integrating against the empirical measure is
  averaging over the points.
* `MeasureTheory.Measure.empirical_map`: the image of an empirical measure is the empirical
  measure of the images.
* `MeasureTheory.Measure.empirical_comp_equiv`: the empirical measure does not depend on how the
  points are labelled.

## Conventions and junk values

Points are counted with multiplicity. For an empty family the empirical measure is the zero
measure; otherwise it is a probability measure.

Mathlib's `MeasureTheory.empiricalMeasure` is a different object: the average of Dirac masses
along an orbit of a map.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace MeasureTheory.Measure

variable {ι ι' α β E : Type*} [Fintype ι] [Fintype ι'] [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The empirical measure of a finite family of points `x : ι → α`: the average of the Dirac
masses at the points, `(card ι)⁻¹ • ∑ i, dirac (x i)`.

It is the zero measure when `ι` is empty. -/
noncomputable def empirical (x : ι → α) : Measure α :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, dirac (x i)

/-- The empirical measure of an empty family is the zero measure. -/
@[simp]
theorem empirical_of_isEmpty [IsEmpty ι] (x : ι → α) : empirical x = 0 := by
  simp [empirical]

/-- The empirical measure of a set is the proportion of the points that lie in it. -/
theorem empirical_apply (x : ι → α) {s : Set α} (hs : MeasurableSet s) :
    empirical x s = (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, s.indicator 1 (x i) := by
  simp [empirical, dirac_apply' _ hs]

/-- The empirical measure of a set, as a real number: the proportion of the points in it. -/
theorem empirical_real_apply (x : ι → α) {s : Set α} (hs : MeasurableSet s)
    [DecidablePred fun i ↦ x i ∈ s] :
    (empirical x).real s =
      (Fintype.card ι : ℝ)⁻¹ * (Finset.univ.filter fun i ↦ x i ∈ s).card := by
  rw [measureReal_def, empirical_apply x hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum (fun i _ ↦ by
      by_cases h : x i ∈ s <;> simp [h]), Finset.card_filter]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : x i ∈ s <;> simp [h]

instance (x : ι → α) : IsFiniteMeasure (empirical x) := by
  unfold empirical
  rcases isEmpty_or_nonempty ι with h | h
  · simp only [univ_eq_empty, sum_empty, smul_zero]
    infer_instance
  · exact Measure.smul_finite _ (ENNReal.inv_ne_top.mpr (by simp))

instance [Nonempty ι] (x : ι → α) : IsProbabilityMeasure (empirical x) := by
  refine ⟨?_⟩
  simp [empirical, ENNReal.inv_mul_cancel]

/-- The empirical measure of a family of copies of one point is the Dirac mass at that point. -/
@[simp]
theorem empirical_const [Nonempty ι] (a : α) : empirical (fun _ : ι ↦ a) = dirac a := by
  rw [empirical, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
    ENNReal.inv_mul_cancel (by simp) (by simp), one_smul]

/-- Integrating a nonnegative function against the empirical measure is averaging over the
points. -/
theorem lintegral_empirical [MeasurableSingletonClass α] (x : ι → α) (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂empirical x = (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, f (x i) := by
  simp [empirical, lintegral_finsetSum_measure]

omit [NormedSpace ℝ E] in
/-- Every function is integrable against the empirical measure. -/
theorem integrable_empirical [MeasurableSingletonClass α] (x : ι → α) (f : α → E) :
    Integrable f (empirical x) := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  · exact (integrable_finsetSum_measure.mpr fun i _ ↦ integrable_dirac (by simp)).smul_measure
      (ENNReal.inv_ne_top.mpr (by simp))

/-- **Integrating against the empirical measure is averaging over the points.** -/
theorem integral_empirical [MeasurableSingletonClass α] [CompleteSpace E] (x : ι → α)
    (f : α → E) :
    ∫ a, f a ∂empirical x = (Fintype.card ι : ℝ)⁻¹ • ∑ i, f (x i) := by
  rw [empirical, integral_smul_measure,
    integral_finsetSum_measure fun i _ ↦ integrable_dirac (by simp)]
  simp

/-- A property that holds at every point of the family holds almost everywhere for its empirical
measure. -/
theorem ae_empirical_of_forall [MeasurableSingletonClass α] (x : ι → α) {p : α → Prop}
    (h : ∀ i, p (x i)) : ∀ᵐ a ∂empirical x, p a := by
  have hmeas : MeasurableSet (Set.range x)ᶜ := (Set.finite_range x).measurableSet.compl
  have hnull : empirical x (Set.range x)ᶜ = 0 := by
    rw [empirical_apply x hmeas]
    simp
  refine measure_mono_null (fun a ha ↦ ?_) hnull
  rintro ⟨i, rfl⟩
  exact ha (h i)

omit [NormedSpace ℝ E] in
/-- Every function is in every `L^p` space of the empirical measure. -/
theorem memLp_empirical [MeasurableSingletonClass α] (x : ι → α) (f : α → E) (p : ℝ≥0∞) :
    MemLp f p (empirical x) :=
  (MemLp.of_bound (integrable_empirical x f).aestronglyMeasurable (∑ i, ‖f (x i)‖)
    (ae_empirical_of_forall x fun i ↦
      Finset.single_le_sum (f := fun i ↦ ‖f (x i)‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ i))).mono_exponent le_top

/-- The image of an empirical measure is the empirical measure of the images. -/
theorem empirical_map (x : ι → α) {g : α → β} (hg : Measurable g) :
    (empirical x).map g = empirical (g ∘ x) := by
  ext s hs
  rw [map_apply hg hs, empirical_apply _ (hg hs), empirical_apply _ hs]
  rfl

/-- The empirical measure does not depend on how the points are labelled. -/
theorem empirical_comp_equiv (x : ι → α) (e : ι' ≃ ι) : empirical (x ∘ e) = empirical x := by
  rw [empirical, empirical, Fintype.card_congr e]
  exact congrArg _ (Equiv.sum_comp e fun i ↦ dirac (x i))

end MeasureTheory.Measure
