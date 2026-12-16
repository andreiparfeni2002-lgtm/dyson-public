/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Functions with bounded differences

Let `Φ` be a bounded measurable function of independent variables `x i`, grouped in `K` blocks,
such that changing the variables of one block changes `Φ` by at most `c`. This file proves that
`Φ` is concentrated around its mean: its variance is at most `K * c ^ 2` and its centred fourth
moment at most `4 * K ^ 2 * c ^ 4`.

In random matrix theory the variables are the entries of a Hermitian matrix on and above the
diagonal, a block is a row, and `Φ` is the Stieltjes transform of the spectral measure: changing
one row and the corresponding column changes it by at most `2 / (N * |im z|)`. The fourth moment
is then of order `N⁻²`, which is summable.

## Main results

* `ProbabilityTheory.integral_sub_integral_sq_le_of_forall_abs_sub_le`: the variance.
* `ProbabilityTheory.integral_sub_integral_pow_four_le_of_forall_abs_sub_le`: the fourth moment.
* `ProbabilityTheory.integral_norm_sub_integral_pow_four_le_of_forall_norm_sub_le`: the fourth
  moment of a complex function.

## Implementation notes

The statements are for a product measure `Measure.pi ν` on `ι → E`, with one type `E` for all
coordinates, and a map `b : ι → κ` that assigns to each coordinate its block. Independent random
variables are brought to this form by `ProbabilityTheory.iIndepFun.map_fun_eq_pi_map`.

The proof is by induction on the set of blocks. Integrating out one block replaces `Φ` by a
function `h` of the other blocks with the same properties, and `Φ - h` has mean zero in the
block that was integrated out and is at most `c`. This is the argument of the martingale
proof (Burkholder's inequality for bounded martingale differences in Bai–Silverstein,
Lemma 2.12), written with iterated integrals in place of conditional expectations. The
constants are not optimal. McDiarmid's inequality gives exponential tails under the same
hypothesis; it is not in mathlib and is not needed here.

## References

* Bai, Silverstein, *Spectral analysis of large dimensional random matrices*, Section 2.3.2,
  Step 1, and Lemma 2.12, for the use in the proof of the semicircle law.
* Boucheron, Lugosi, Massart, *Concentration inequalities: a nonasymptotic theory of
  independence* (2013), Section 3.1 for the Efron–Stein inequality and Section 6.1 for the
  bounded differences inequality.
-/

@[expose] public section

open MeasureTheory Filter

namespace ProbabilityTheory

universe u

section TwoFactors

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ₁ : Measure α}
  {μ₂ : Measure β} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Ψ : α × β → ℝ}
  {B c : ℝ}

/-- Averaging a bounded function over a probability space gives a function with the same
bound. -/
private theorem abs_integral_le_of_forall_abs_le {F : α → ℝ} {C : ℝ} (hC : ∀ u, |F u| ≤ C) :
    |∫ u, F u ∂μ₁| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ₁) (f := F) (C := C)
    (Eventually.of_forall fun u ↦ (Real.norm_eq_abs _).le.trans (hC u))
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this

private theorem integrable_of_forall_abs_le {F : α → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ u, |F u| ≤ C) : Integrable F μ₁ :=
  Integrable.of_bound hF.aestronglyMeasurable C
    (Eventually.of_forall fun u ↦ (Real.norm_eq_abs _).le.trans (hC u))

/-- The mean of a bounded function on a product is the mean of its partial means. -/
private theorem integral_prod_eq_integral_integral_of_forall_abs_le (hΨ : Measurable Ψ)
    (hB : ∀ w, |Ψ w| ≤ B) :
    ∫ w, Ψ w ∂μ₁.prod μ₂ = ∫ v, ∫ u, Ψ (u, v) ∂μ₁ ∂μ₂ :=
  integral_prod_symm Ψ (integrable_of_forall_abs_le hΨ hB)

/-- One step of the method of bounded differences, second moment: integrating out the first
factor adds at most `c ^ 2`. -/
private theorem integral_sub_sq_prod_le (hΨ : Measurable Ψ) (hB : ∀ w, |Ψ w| ≤ B)
    (hc : ∀ u u' v, |Ψ (u, v) - Ψ (u', v)| ≤ c) (m : ℝ) :
    ∫ w, (Ψ w - m) ^ 2 ∂μ₁.prod μ₂ ≤ (∫ v, ((∫ u, Ψ (u, v) ∂μ₁) - m) ^ 2 ∂μ₂) + c ^ 2 := by
  set h : β → ℝ := fun v ↦ ∫ u, Ψ (u, v) ∂μ₁ with hh
  have hhm : Measurable h := hΨ.stronglyMeasurable.integral_prod_left'.measurable
  have hint₁ : ∀ v, Integrable (fun u ↦ Ψ (u, v)) μ₁ := fun v ↦
    integrable_of_forall_abs_le (hΨ.comp measurable_prodMk_right) fun u ↦ hB _
  have hhB : ∀ v, |h v| ≤ B := fun v ↦ abs_integral_le_of_forall_abs_le fun u ↦ hB _
  have hD : ∀ u v, |Ψ (u, v) - h v| ≤ c := by
    intro u v
    have e1 : Ψ (u, v) - h v = ∫ u', (Ψ (u, v) - Ψ (u', v)) ∂μ₁ := by
      rw [integral_sub (integrable_const _) (hint₁ v), integral_const, probReal_univ, one_smul]
    rw [e1]
    exact abs_integral_le_of_forall_abs_le fun u' ↦ hc u u' v
  have hDint : ∀ v, Integrable (fun u ↦ Ψ (u, v) - h v) μ₁ := fun v ↦
    (hint₁ v).sub (integrable_const _)
  have hD0 : ∀ v, ∫ u, (Ψ (u, v) - h v) ∂μ₁ = 0 := fun v ↦ by
    rw [integral_sub (hint₁ v) (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  have hWB : ∀ v, |h v - m| ≤ B + |m| := fun v ↦ (abs_sub _ _).trans (by linarith [hhB v])
  have hΨB : ∀ w, |Ψ w - m| ≤ B + |m| := fun w ↦ (abs_sub _ _).trans (by linarith [hB w])
  have hW2int : Integrable (fun v ↦ (h v - m) ^ 2) μ₂ :=
    integrable_of_forall_abs_le ((hhm.sub measurable_const).pow_const 2)
      (C := (B + |m|) ^ 2) fun v ↦ by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hWB v) 2
  have hin : ∀ v, ∫ u, (Ψ (u, v) - m) ^ 2 ∂μ₁ ≤ (h v - m) ^ 2 + c ^ 2 := by
    intro v
    have hi1 : Integrable (fun _ : α ↦ (h v - m) ^ 2) μ₁ := integrable_const _
    have hi2 : Integrable (fun u ↦ 2 * (h v - m) * (Ψ (u, v) - h v)) μ₁ :=
      (hDint v).const_mul _
    have hi12 : Integrable (fun u ↦ (h v - m) ^ 2 + 2 * (h v - m) * (Ψ (u, v) - h v)) μ₁ :=
      hi1.add hi2
    have hi3 : Integrable (fun _ : α ↦ c ^ 2) μ₁ := integrable_const _
    have hg : Integrable (fun u ↦ (h v - m) ^ 2 + 2 * (h v - m) * (Ψ (u, v) - h v) + c ^ 2)
        μ₁ := hi12.add hi3
    refine (integral_mono_of_nonneg (Eventually.of_forall fun u ↦ sq_nonneg _) hg
      (Eventually.of_forall fun u ↦ ?_)).trans (le_of_eq ?_)
    · have hd := abs_le.1 (hD u v)
      have e2 : (Ψ (u, v) - m) ^ 2 = (h v - m) ^ 2 + 2 * (h v - m) * (Ψ (u, v) - h v) +
          (Ψ (u, v) - h v) ^ 2 := by ring
      have hD2 : (Ψ (u, v) - h v) ^ 2 ≤ c ^ 2 := by nlinarith
      change (Ψ (u, v) - m) ^ 2 ≤ (h v - m) ^ 2 + 2 * (h v - m) * (Ψ (u, v) - h v) + c ^ 2
      linarith
    · rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul, hD0 v,
        integral_const, integral_const, probReal_univ, one_smul, one_smul, mul_zero, add_zero]
  have hi4 : Integrable (fun _ : β ↦ c ^ 2) μ₂ := integrable_const _
  have hrhs : Integrable (fun v ↦ (h v - m) ^ 2 + c ^ 2) μ₂ := hW2int.add hi4
  calc ∫ w, (Ψ w - m) ^ 2 ∂μ₁.prod μ₂
      = ∫ v, ∫ u, (Ψ (u, v) - m) ^ 2 ∂μ₁ ∂μ₂ :=
        integral_prod_eq_integral_integral_of_forall_abs_le
          (Ψ := fun w ↦ (Ψ w - m) ^ 2) ((hΨ.sub measurable_const).pow_const 2)
          (B := (B + |m|) ^ 2) fun w ↦ by
            rw [abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hΨB w) 2
    _ ≤ ∫ v, ((h v - m) ^ 2 + c ^ 2) ∂μ₂ :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun v ↦ integral_nonneg fun u ↦ sq_nonneg _)
          hrhs (Eventually.of_forall hin)
    _ = (∫ v, (h v - m) ^ 2 ∂μ₂) + c ^ 2 := by
        rw [integral_add hW2int hi4, integral_const, probReal_univ, one_smul]

/-- One step of the method of bounded differences, fourth moment. With `W = h - m`, the mean
over the first factor minus a constant, and `D = Ψ - h`, which has mean zero in the first factor
and is at most `c` in absolute value,
`(W + D) ^ 4 ≤ W ^ 4 + 4 W ^ 3 D + 8 c ^ 2 W ^ 2 + 3 c ^ 4`. -/
private theorem integral_sub_pow_four_prod_le (hΨ : Measurable Ψ) (hB : ∀ w, |Ψ w| ≤ B)
    (hc : ∀ u u' v, |Ψ (u, v) - Ψ (u', v)| ≤ c) (m : ℝ) :
    ∫ w, (Ψ w - m) ^ 4 ∂μ₁.prod μ₂ ≤ (∫ v, ((∫ u, Ψ (u, v) ∂μ₁) - m) ^ 4 ∂μ₂) +
      8 * c ^ 2 * (∫ v, ((∫ u, Ψ (u, v) ∂μ₁) - m) ^ 2 ∂μ₂) + 3 * c ^ 4 := by
  set h : β → ℝ := fun v ↦ ∫ u, Ψ (u, v) ∂μ₁ with hh
  have hhm : Measurable h := hΨ.stronglyMeasurable.integral_prod_left'.measurable
  have hint₁ : ∀ v, Integrable (fun u ↦ Ψ (u, v)) μ₁ := fun v ↦
    integrable_of_forall_abs_le (hΨ.comp measurable_prodMk_right) fun u ↦ hB _
  have hhB : ∀ v, |h v| ≤ B := fun v ↦ abs_integral_le_of_forall_abs_le fun u ↦ hB _
  have hD : ∀ u v, |Ψ (u, v) - h v| ≤ c := by
    intro u v
    have e1 : Ψ (u, v) - h v = ∫ u', (Ψ (u, v) - Ψ (u', v)) ∂μ₁ := by
      rw [integral_sub (integrable_const _) (hint₁ v), integral_const, probReal_univ, one_smul]
    rw [e1]
    exact abs_integral_le_of_forall_abs_le fun u' ↦ hc u u' v
  have hDint : ∀ v, Integrable (fun u ↦ Ψ (u, v) - h v) μ₁ := fun v ↦
    (hint₁ v).sub (integrable_const _)
  have hD0 : ∀ v, ∫ u, (Ψ (u, v) - h v) ∂μ₁ = 0 := fun v ↦ by
    rw [integral_sub (hint₁ v) (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  have hWB : ∀ v, |h v - m| ≤ B + |m| := fun v ↦ (abs_sub _ _).trans (by linarith [hhB v])
  have hΨB : ∀ w, |Ψ w - m| ≤ B + |m| := fun w ↦ (abs_sub _ _).trans (by linarith [hB w])
  have hW2int : Integrable (fun v ↦ (h v - m) ^ 2) μ₂ :=
    integrable_of_forall_abs_le ((hhm.sub measurable_const).pow_const 2)
      (C := (B + |m|) ^ 2) fun v ↦ by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hWB v) 2
  have hW4int : Integrable (fun v ↦ (h v - m) ^ 4) μ₂ :=
    integrable_of_forall_abs_le ((hhm.sub measurable_const).pow_const 4)
      (C := (B + |m|) ^ 4) fun v ↦ by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hWB v) 4
  have hin : ∀ v, ∫ u, (Ψ (u, v) - m) ^ 4 ∂μ₁ ≤
      (h v - m) ^ 4 + 8 * c ^ 2 * (h v - m) ^ 2 + 3 * c ^ 4 := by
    intro v
    have hi1 : Integrable (fun _ : α ↦ (h v - m) ^ 4) μ₁ := integrable_const _
    have hi2 : Integrable (fun u ↦ 4 * (h v - m) ^ 3 * (Ψ (u, v) - h v)) μ₁ :=
      (hDint v).const_mul _
    have hi12 : Integrable (fun u ↦ (h v - m) ^ 4 + 4 * (h v - m) ^ 3 * (Ψ (u, v) - h v)) μ₁ :=
      hi1.add hi2
    have hi3 : Integrable (fun _ : α ↦ 8 * c ^ 2 * (h v - m) ^ 2 + 3 * c ^ 4) μ₁ :=
      integrable_const _
    have hg : Integrable (fun u ↦ (h v - m) ^ 4 + 4 * (h v - m) ^ 3 * (Ψ (u, v) - h v) +
        (8 * c ^ 2 * (h v - m) ^ 2 + 3 * c ^ 4)) μ₁ := hi12.add hi3
    refine (integral_mono_of_nonneg (Eventually.of_forall fun u ↦ by positivity) hg
      (Eventually.of_forall fun u ↦ ?_)).trans (le_of_eq ?_)
    · have hDc := hD u v
      have hd := abs_le.1 hDc
      have e2 : (Ψ (u, v) - m) ^ 4 = (h v - m) ^ 4 + 4 * (h v - m) ^ 3 * (Ψ (u, v) - h v) +
          6 * ((h v - m) ^ 2 * (Ψ (u, v) - h v) ^ 2) +
          4 * ((h v - m) * (Ψ (u, v) - h v) ^ 3) + (Ψ (u, v) - h v) ^ 4 := by ring
      have hD2 : (Ψ (u, v) - h v) ^ 2 ≤ c ^ 2 := by nlinarith
      have h1 : (h v - m) ^ 2 * (Ψ (u, v) - h v) ^ 2 ≤ (h v - m) ^ 2 * c ^ 2 :=
        mul_le_mul_of_nonneg_left hD2 (sq_nonneg _)
      have h2 : (h v - m) * (Ψ (u, v) - h v) ^ 3 ≤ |h v - m| * c ^ 3 := by
        have h3 : (h v - m) * (Ψ (u, v) - h v) ^ 3 ≤ |(h v - m) * (Ψ (u, v) - h v) ^ 3| :=
          le_abs_self _
        rw [abs_mul, abs_pow] at h3
        exact h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hDc 3)
          (abs_nonneg _))
      have h4 : (Ψ (u, v) - h v) ^ 4 ≤ c ^ 4 := by
        rw [← Even.pow_abs (by decide) (Ψ (u, v) - h v)]
        exact pow_le_pow_left₀ (abs_nonneg _) hDc 4
      have h5 : 4 * (|h v - m| * c ^ 3) ≤ 2 * c ^ 4 + 2 * ((h v - m) ^ 2 * c ^ 2) := by
        nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg (c - |h v - m|)), sq_abs (h v - m)]
      change (Ψ (u, v) - m) ^ 4 ≤ (h v - m) ^ 4 + 4 * (h v - m) ^ 3 * (Ψ (u, v) - h v) +
        (8 * c ^ 2 * (h v - m) ^ 2 + 3 * c ^ 4)
      linarith
    · rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul, hD0 v,
        integral_const, integral_const, probReal_univ, one_smul, one_smul, mul_zero, add_zero,
        add_assoc]
  have hi5 : Integrable (fun v ↦ 8 * c ^ 2 * (h v - m) ^ 2) μ₂ := hW2int.const_mul _
  have hi45 : Integrable (fun v ↦ (h v - m) ^ 4 + 8 * c ^ 2 * (h v - m) ^ 2) μ₂ :=
    hW4int.add hi5
  have hi6 : Integrable (fun _ : β ↦ 3 * c ^ 4) μ₂ := integrable_const _
  have hrhs : Integrable (fun v ↦ (h v - m) ^ 4 + 8 * c ^ 2 * (h v - m) ^ 2 + 3 * c ^ 4) μ₂ :=
    hi45.add hi6
  calc ∫ w, (Ψ w - m) ^ 4 ∂μ₁.prod μ₂
      = ∫ v, ∫ u, (Ψ (u, v) - m) ^ 4 ∂μ₁ ∂μ₂ :=
        integral_prod_eq_integral_integral_of_forall_abs_le
          (Ψ := fun w ↦ (Ψ w - m) ^ 4) ((hΨ.sub measurable_const).pow_const 4)
          (B := (B + |m|) ^ 4) fun w ↦ by
            rw [abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hΨB w) 4
    _ ≤ ∫ v, ((h v - m) ^ 4 + 8 * c ^ 2 * (h v - m) ^ 2 + 3 * c ^ 4) ∂μ₂ :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun v ↦ integral_nonneg fun u ↦ by positivity)
          hrhs (Eventually.of_forall hin)
    _ = (∫ v, (h v - m) ^ 4 ∂μ₂) + 8 * c ^ 2 * (∫ v, (h v - m) ^ 2 ∂μ₂) + 3 * c ^ 4 := by
        rw [integral_add hi45 hi6, integral_add hW4int hi5, integral_const_mul, integral_const,
          probReal_univ, one_smul]

end TwoFactors

/-- The two inequalities together, by induction on the set of blocks: one block is integrated
out at a time. -/
private theorem integral_sub_integral_pow_le_of_forall_abs_sub_le_aux {κ : Type*}
    {E : Type*} [MeasurableSpace E] (T : Finset κ) :
    ∀ (ι : Type u) [Fintype ι] (ν : ι → Measure E) [∀ i, IsProbabilityMeasure (ν i)]
      (b : ι → κ) (_ : ∀ i, b i ∈ T) (Φ : (ι → E) → ℝ) (_ : Measurable Φ) (B : ℝ)
      (_ : ∀ x, |Φ x| ≤ B) (c : ℝ)
      (_ : ∀ k x y, (∀ i, b i ≠ k → x i = y i) → |Φ x - Φ y| ≤ c),
      ∫ x, (Φ x - ∫ y, Φ y ∂Measure.pi ν) ^ 2 ∂Measure.pi ν ≤ T.card * c ^ 2 ∧
      ∫ x, (Φ x - ∫ y, Φ y ∂Measure.pi ν) ^ 4 ∂Measure.pi ν ≤ 4 * (T.card : ℝ) ^ 2 * c ^ 4 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro ι _ ν _ b hb Φ hΦ B hB c hc
    have : IsEmpty ι := ⟨fun i ↦ by simpa using hb i⟩
    have h0 : ∀ x, Φ x - ∫ y, Φ y ∂Measure.pi ν = 0 := fun x ↦ by
      have : (fun y ↦ Φ y) = fun _ ↦ Φ x := funext fun y ↦ congrArg Φ (Subsingleton.elim y x)
      rw [this, integral_const, probReal_univ, one_smul, sub_self]
    simp [h0]
  | insert k T hk ih =>
    intro ι _ ν _ b hb Φ hΦ B hB c hc
    let p : ι → Prop := fun i ↦ b i = k
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ E) p
    set π₁ : Measure ({i // p i} → E) := Measure.pi fun i : {i // p i} ↦ ν i with hπ₁
    set π₂ : Measure ({i // ¬p i} → E) := Measure.pi fun i : {i // ¬p i} ↦ ν i with hπ₂
    have hmp : MeasurePreserving e (Measure.pi ν) (π₁.prod π₂) :=
      measurePreserving_piEquivPiSubtypeProd ν p
    have hsymm : ∀ (u : {i // p i} → E) (v : {i // ¬p i} → E) (i : ι),
        e.symm (u, v) i = if h : p i then u ⟨i, h⟩ else v ⟨i, h⟩ := fun u v i ↦ rfl
    set Ψ : ({i // p i} → E) × ({i // ¬p i} → E) → ℝ := fun w ↦ Φ (e.symm w) with hΨ
    have hΨm : Measurable Ψ := hΦ.comp e.symm.measurable
    have hΨB : ∀ w, |Ψ w| ≤ B := fun w ↦ hB _
    have hcv : ∀ F : (ι → E) → ℝ,
        ∫ x, F x ∂Measure.pi ν = ∫ w, F (e.symm w) ∂π₁.prod π₂ := fun F ↦
      ((MeasurePreserving.symm e hmp).integral_comp' F).symm
    set h : ({i // ¬p i} → E) → ℝ := fun v ↦ ∫ u, Ψ (u, v) ∂π₁ with hh
    have hhm : Measurable h := hΨm.stronglyMeasurable.integral_prod_left'.measurable
    have hint₁ : ∀ v, Integrable (fun u ↦ Ψ (u, v)) π₁ := fun v ↦
      integrable_of_forall_abs_le (hΨm.comp measurable_prodMk_right) fun u ↦ hΨB _
    have hhB : ∀ v, |h v| ≤ B := fun v ↦ abs_integral_le_of_forall_abs_le fun u ↦ hΨB _
    set m : ℝ := ∫ y, Φ y ∂Measure.pi ν with hm
    have hm' : m = ∫ v, h v ∂π₂ := by
      rw [hm, hcv Φ]
      exact integral_prod_eq_integral_integral_of_forall_abs_le hΨm hΨB
    have hhc : ∀ k' (v v' : {i // ¬p i} → E), (∀ j : {i // ¬p i}, b j ≠ k' → v j = v' j) →
        |h v - h v'| ≤ c := by
      intro k' v v' hvv
      have e1 : h v - h v' = ∫ u, (Ψ (u, v) - Ψ (u, v')) ∂π₁ :=
        (integral_sub (hint₁ v) (hint₁ v')).symm
      rw [e1]
      refine abs_integral_le_of_forall_abs_le fun u ↦ hc k' _ _ fun i hi ↦ ?_
      rw [hsymm, hsymm]
      by_cases hp : p i
      · simp only [hp, ↓reduceDIte]
      · simp only [hp, ↓reduceDIte]
        exact hvv ⟨i, hp⟩ hi
    have hΨc : ∀ u u' v, |Ψ (u, v) - Ψ (u', v)| ≤ c := by
      intro u u' v
      refine hc k _ _ fun i hi ↦ ?_
      have hi' : ¬p i := hi
      rw [hsymm, hsymm]
      simp only [hi', ↓reduceDIte]
    obtain ⟨ih2, ih4⟩ := ih {i // ¬p i} (fun i ↦ ν i) (fun i ↦ b i) (fun i ↦ by
      have := hb i
      rw [Finset.mem_insert] at this
      exact this.resolve_left i.2) h hhm B hhB c hhc
    rw [← hπ₂, ← hm'] at ih2 ih4
    have hcard : ((insert k T).card : ℝ) = T.card + 1 := by
      rw [Finset.card_insert_of_notMem hk]
      push_cast
      ring
    have h2 := integral_sub_sq_prod_le (μ₁ := π₁) (μ₂ := π₂) hΨm hΨB hΨc m
    have h4 := integral_sub_pow_four_prod_le (μ₁ := π₁) (μ₂ := π₂) hΨm hΨB hΨc m
    constructor
    · rw [hcv fun x ↦ (Φ x - m) ^ 2, hcard]
      refine h2.trans ?_
      have : (∫ v, (h v - m) ^ 2 ∂π₂) ≤ T.card * c ^ 2 := ih2
      linarith
    · rw [hcv fun x ↦ (Φ x - m) ^ 4, hcard]
      refine h4.trans ?_
      have i2 : (∫ v, (h v - m) ^ 2 ∂π₂) ≤ T.card * c ^ 2 := ih2
      have i4 : (∫ v, (h v - m) ^ 4 ∂π₂) ≤ 4 * (T.card : ℝ) ^ 2 * c ^ 4 := ih4
      have i3 := mul_le_mul_of_nonneg_left i2 (by positivity : (0 : ℝ) ≤ 8 * c ^ 2)
      have : (0 : ℝ) ≤ c ^ 4 := by positivity
      nlinarith

variable {ι : Type*} [Fintype ι] {E : Type*} [MeasurableSpace E] {κ : Type*} [Fintype κ]
  {ν : ι → Measure E} [∀ i, IsProbabilityMeasure (ν i)] {Φ : (ι → E) → ℝ} {B c : ℝ}

/-- **The variance of a function with bounded differences.** If changing the coordinates of one
block changes `Φ` by at most `c`, and there are `K` blocks, the variance of `Φ` under a product
of probability measures is at most `K * c ^ 2`. This is a special case of the Efron–Stein
inequality, with a weaker constant. -/
theorem integral_sub_integral_sq_le_of_forall_abs_sub_le (b : ι → κ) (hΦ : Measurable Φ)
    (hB : ∀ x, |Φ x| ≤ B)
    (hc : ∀ k x y, (∀ i, b i ≠ k → x i = y i) → |Φ x - Φ y| ≤ c) :
    ∫ x, (Φ x - ∫ y, Φ y ∂Measure.pi ν) ^ 2 ∂Measure.pi ν ≤ Fintype.card κ * c ^ 2 := by
  exact (integral_sub_integral_pow_le_of_forall_abs_sub_le_aux (Finset.univ : Finset κ) ι ν b
    (fun i ↦ Finset.mem_univ _) Φ hΦ B hB c hc).1

/-- **The fourth moment of a function with bounded differences.** If changing the coordinates
of one block changes `Φ` by at most `c`, and there are `K` blocks, then under a product of
probability measures `𝔼 (Φ - 𝔼 Φ) ^ 4 ≤ 4 * K ^ 2 * c ^ 4`. -/
theorem integral_sub_integral_pow_four_le_of_forall_abs_sub_le (b : ι → κ) (hΦ : Measurable Φ)
    (hB : ∀ x, |Φ x| ≤ B)
    (hc : ∀ k x y, (∀ i, b i ≠ k → x i = y i) → |Φ x - Φ y| ≤ c) :
    ∫ x, (Φ x - ∫ y, Φ y ∂Measure.pi ν) ^ 4 ∂Measure.pi ν ≤
      4 * (Fintype.card κ : ℝ) ^ 2 * c ^ 4 := by
  exact (integral_sub_integral_pow_le_of_forall_abs_sub_le_aux (Finset.univ : Finset κ) ι ν b
    (fun i ↦ Finset.mem_univ _) Φ hΦ B hB c hc).2

/-- **The fourth moment of a complex function with bounded differences.** If changing the
coordinates of one block changes `Θ` by at most `c` in norm, and there are `K` blocks, then under
a product of probability measures `𝔼 ‖Θ - 𝔼 Θ‖ ^ 4 ≤ 16 * K ^ 2 * c ^ 4`. The real and the
imaginary part are treated separately. -/
theorem integral_norm_sub_integral_pow_four_le_of_forall_norm_sub_le {Θ : (ι → E) → ℂ} {B c : ℝ}
    (b : ι → κ) (hΘ : Measurable Θ) (hB : ∀ x, ‖Θ x‖ ≤ B)
    (hc : ∀ k x y, (∀ i, b i ≠ k → x i = y i) → ‖Θ x - Θ y‖ ≤ c) :
    ∫ x, ‖Θ x - ∫ y, Θ y ∂Measure.pi ν‖ ^ 4 ∂Measure.pi ν ≤
      16 * (Fintype.card κ : ℝ) ^ 2 * c ^ 4 := by
  have hre := integral_sub_integral_pow_four_le_of_forall_abs_sub_le (ν := ν)
    (Φ := fun g ↦ (Θ g).re) (B := B) (c := c) b
    (Complex.measurable_re.comp hΘ) (fun g ↦ (Complex.abs_re_le_norm _).trans (hB g))
    fun k g g' hgg ↦ by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (hc k g g' hgg)
  have him := integral_sub_integral_pow_four_le_of_forall_abs_sub_le (ν := ν)
    (Φ := fun g ↦ (Θ g).im) (B := B) (c := c) b
    (Complex.measurable_im.comp hΘ) (fun g ↦ (Complex.abs_im_le_norm _).trans (hB g))
    fun k g g' hgg ↦ by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (hc k g g' hgg)
  have hΘint : Integrable Θ (Measure.pi ν) :=
    Integrable.of_bound hΘ.aestronglyMeasurable B (Eventually.of_forall hB)
  set m : ℂ := ∫ g, Θ g ∂Measure.pi ν with hm
  have hmre : ∫ g, (Θ g).re ∂Measure.pi ν = m.re := integral_re hΘint
  have hmim : ∫ g, (Θ g).im ∂Measure.pi ν = m.im := integral_im hΘint
  rw [hmre] at hre
  rw [hmim] at him
  have hRint : Integrable (fun g ↦ ((Θ g).re - m.re) ^ 4) (Measure.pi ν) := by
    refine Integrable.of_bound ((Complex.measurable_re.comp hΘ).sub measurable_const
      |>.pow_const 4).aestronglyMeasurable ((B + |m.re|) ^ 4)
      (Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 4
    linarith [(Complex.abs_re_le_norm _).trans (hB g)]
  have hIint : Integrable (fun g ↦ ((Θ g).im - m.im) ^ 4) (Measure.pi ν) := by
    refine Integrable.of_bound ((Complex.measurable_im.comp hΘ).sub measurable_const
      |>.pow_const 4).aestronglyMeasurable ((B + |m.im|) ^ 4)
      (Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 4
    linarith [(Complex.abs_im_le_norm _).trans (hB g)]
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
  calc ∫ g, ‖Θ g - m‖ ^ 4 ∂Measure.pi ν
      ≤ ∫ g, (2 * ((Θ g).re - m.re) ^ 4 + 2 * ((Θ g).im - m.im) ^ 4) ∂Measure.pi ν :=
        integral_mono_of_nonneg (Eventually.of_forall fun g ↦ by positivity) hsum
          (Eventually.of_forall hpt)
    _ = 2 * (∫ g, ((Θ g).re - m.re) ^ 4 ∂Measure.pi ν) +
          2 * ∫ g, ((Θ g).im - m.im) ^ 4 ∂Measure.pi ν := by
        rw [integral_add hR2 hI2, integral_const_mul, integral_const_mul]
    _ ≤ 16 * (Fintype.card κ : ℝ) ^ 2 * c ^ 4 := by linarith

end ProbabilityTheory
