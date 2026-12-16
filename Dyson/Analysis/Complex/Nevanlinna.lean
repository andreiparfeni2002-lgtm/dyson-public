/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.MeasureTheory.Measure.StieltjesTransform
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Nevanlinna functions

A Nevanlinna function (also called a Herglotz or Pick function) is a holomorphic function on the
upper half plane whose imaginary part is nonnegative there. The Stieltjes transform of a finite
measure on the real line is one, and the Nevanlinna functions are the natural class in which
limits of Stieltjes transforms live.

## Main definitions

* `IsNevanlinna f`: `f : ℂ → ℂ` is holomorphic on the upper half plane with nonnegative imaginary
  part there.

## Main results

* `MeasureTheory.isNevanlinna_resolventTransform`: the Stieltjes transform of a finite measure
  on `ℝ` is a Nevanlinna function.
* `IsNevanlinna.add`, `IsNevanlinna.const_mul`, `isNevanlinna_const_mul_add`: sums, nonnegative
  multiples, and the affine functions `a * z + b` with `a ≥ 0` and `b` real.
* `isNevanlinna_iff_exists_integral`: **the integral representation**
  `f z = a * z + b + ∫ x, (1 + x * z) / (x - z) ∂μ` with `a ≥ 0`, `b` real and `μ` a finite
  measure.
* `IsNevanlinna.exists_eq_resolventTransform`: a Nevanlinna function with `y * ‖f (y * I)‖`
  bounded is the Stieltjes transform of a finite measure.
* `IsNevanlinna.norm_deriv_le`: the Schwarz–Pick bound `‖f' z‖ ≤ im (f z) / im z`.

## Conventions

A Nevanlinna function is a function on all of `ℂ`, of which only the values on the upper half
plane matter. This is the type of `MeasureTheory.resolventTransform μ`, so that Stieltjes
transforms are Nevanlinna functions with no coercion.

The imaginary part is allowed to vanish. By the open mapping theorem it then vanishes
identically and the function is a real constant (`IsNevanlinna.im_pos_or_exists_eq`).

## Unproved statements

The following are stated here and their proofs are `sorry`:
* `IsNevanlinna.im_pos_or_exists_eq`
* `IsNevanlinna.norm_deriv_le`
* `IsNevanlinna.exists_eq_resolventTransform`
* `IsNevanlinna.exists_eq_resolventTransform_of_tendsto`
* `isNevanlinna_iff_exists_integral`

## References

* Schmüdgen, *Unbounded self-adjoint operators on Hilbert space*, Theorem F.1, formula (F.1),
  for the finite measure representation. It cites Akhiezer and Glazman, Section 69, Theorem 2.
* Bourgade, Huang, *Loop equations characterize random matrix statistics*, Definition 1.1, (1.1).
-/

@[expose] public section

open MeasureTheory Filter Topology Complex

/-- A **Nevanlinna function**: holomorphic on the upper half plane, with nonnegative imaginary
part there. -/
structure IsNevanlinna (f : ℂ → ℂ) : Prop where
  /-- `f` is holomorphic on the upper half plane. -/
  differentiableOn : DifferentiableOn ℂ f {z : ℂ | 0 < z.im}
  /-- The imaginary part of `f` is nonnegative on the upper half plane. -/
  im_nonneg : ∀ z : ℂ, 0 < z.im → 0 ≤ (f z).im

namespace IsNevanlinna

variable {f g : ℂ → ℂ}

theorem add (hf : IsNevanlinna f) (hg : IsNevanlinna g) : IsNevanlinna (f + g) :=
  ⟨DifferentiableOn.add hf.differentiableOn hg.differentiableOn, fun z hz ↦ by
    simpa using add_nonneg (hf.im_nonneg z hz) (hg.im_nonneg z hz)⟩

theorem const_mul (hf : IsNevanlinna f) {a : ℝ} (ha : 0 ≤ a) :
    IsNevanlinna fun z ↦ (a : ℂ) * f z :=
  ⟨DifferentiableOn.const_mul hf.differentiableOn _, fun z hz ↦ by
    simpa using mul_nonneg ha (hf.im_nonneg z hz)⟩

/-- A Nevanlinna function depends only on its values on the upper half plane. -/
theorem congr (hf : IsNevanlinna f) (h : ∀ z : ℂ, 0 < z.im → g z = f z) : IsNevanlinna g :=
  ⟨DifferentiableOn.congr hf.differentiableOn fun z hz ↦ h z hz, fun z hz ↦ by
    rw [h z hz]
    exact hf.im_nonneg z hz⟩

end IsNevanlinna

/-- The affine functions `a * z + b`, with `a ≥ 0` and `b` real, are Nevanlinna functions. -/
theorem isNevanlinna_const_mul_add {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    IsNevanlinna fun z : ℂ ↦ (a : ℂ) * z + b :=
  ⟨((differentiable_id.const_mul (a : ℂ)).add_const (b : ℂ)).differentiableOn,
    fun z hz ↦ by simpa using mul_nonneg ha hz.le⟩

/-- A constant with nonnegative imaginary part is a Nevanlinna function. -/
theorem isNevanlinna_const {c : ℂ} (hc : 0 ≤ c.im) : IsNevanlinna fun _ ↦ c :=
  ⟨differentiableOn_const c, fun _ _ ↦ hc⟩

/-- **The Stieltjes transform of a finite measure on the real line is a Nevanlinna function.** -/
theorem MeasureTheory.isNevanlinna_resolventTransform (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsNevanlinna (resolventTransform μ) :=
  ⟨fun _ hz ↦ (hasDerivAt_resolventTransform_of_im_ne_zero μ
      (ne_of_gt hz)).differentiableAt.differentiableWithinAt,
    fun _ hz ↦ im_resolventTransform_nonneg μ hz⟩

namespace IsNevanlinna

variable {f : ℂ → ℂ}

/-- A Nevanlinna function either has positive imaginary part throughout the upper half plane, or
is a real constant there. -/
theorem im_pos_or_exists_eq (hf : IsNevanlinna f) :
    (∀ z : ℂ, 0 < z.im → 0 < (f z).im) ∨ ∃ c : ℝ, ∀ z : ℂ, 0 < z.im → f z = c := by
  sorry

/-- **The Schwarz–Pick bound** for a Nevanlinna function: `‖f' z‖ ≤ im (f z) / im z`. -/
theorem norm_deriv_le (hf : IsNevanlinna f) {z : ℂ} (hz : 0 < z.im) :
    ‖deriv f z‖ ≤ (f z).im / z.im := by
  sorry

/-- A Nevanlinna function `f` with `y * ‖f (y * I)‖` bounded for `y ≥ 1` is the Stieltjes
transform of a finite measure on the real line. -/
theorem exists_eq_resolventTransform (hf : IsNevanlinna f)
    (hbdd : ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y → y * ‖f (y * I)‖ ≤ C) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ z : ℂ, 0 < z.im → f z = resolventTransform μ z := by
  sorry

/-- A Nevanlinna function `f` with `(y * I) * f (y * I) → -1` as `y → ∞` is the Stieltjes
transform of a probability measure on the real line. -/
theorem exists_eq_resolventTransform_of_tendsto (hf : IsNevanlinna f)
    (hlim : Tendsto (fun y : ℝ ↦ (y * I) * f (y * I)) atTop (𝓝 (-1))) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ z : ℂ, 0 < z.im → f z = resolventTransform μ z := by
  sorry

end IsNevanlinna

/-- **The integral representation of Nevanlinna functions.** A function is a Nevanlinna function
if and only if, on the upper half plane,

`f z = a * z + b + ∫ x, (1 + x * z) / (x - z) ∂μ`

for some `a ≥ 0`, some real `b` and some finite measure `μ` on the real line. -/
theorem isNevanlinna_iff_exists_integral {f : ℂ → ℂ} :
    IsNevanlinna f ↔ ∃ (a b : ℝ) (μ : Measure ℝ), 0 ≤ a ∧ IsFiniteMeasure μ ∧
      ∀ z : ℂ, 0 < z.im → f z = a * z + b + ∫ x : ℝ, (1 + (x : ℂ) * z) / ((x : ℂ) - z) ∂μ := by
  sorry
