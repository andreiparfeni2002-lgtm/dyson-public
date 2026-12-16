/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Probability.Independence.Integration

/-!
# Quadratic forms in independent random variables

For independent centred random variables `h k` and a fixed matrix `B`, the quadratic form
`∑ k l, h k * B k l * conj (h l)` has mean `∑ k, 𝔼 |h k| ^ 2 * B k k` and its fluctuations are
controlled by the Hilbert–Schmidt norm of `B`. This is the estimate that makes the diagonal
entries of the resolvent of a Wigner matrix concentrate.

## Main results

* `ProbabilityTheory.integral_norm_sq_sum_mul_mul_conj_sub_le`: the variance bound, under a
  bound on the fourth moments.
* `ProbabilityTheory.integral_norm_sum_mul_mul_conj_sub_le`: a bound on the first moment with
  second moments only, in terms of the contribution of the large values of the variables. It is
  obtained from the variance bound by truncating and centring the variables.
* `ProbabilityTheory.integral_norm_sub_integral_sq`: the second moment of a centred random
  vector.

## The proof

The quadratic form minus its mean is split into a diagonal part `∑ k, (|h k| ^ 2 - v k) * B k k`
and an off-diagonal part `∑ k ≠ l, h k * B k l * conj (h l)`. The second moment of each is a
double sum of expectations of products of at most four of the variables. Such an expectation
factorizes over the indices (`iIndepFun.integral_prod_comp`), and it vanishes as soon as one
index appears exactly once, because the variables are centred. What remains is controlled by
the fourth moments.

## References

* Bai, Silverstein, *Spectral analysis of large dimensional random matrices*, Lemma B.26, for
  bounds of this kind on all moments.
-/

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ι : Type*} [Fintype ι]

/-- The square of the norm of a finite sum of complex numbers, as a double sum. -/
theorem norm_sq_sum_eq_sum_sum_re {κ : Type*} (s : Finset κ) (w : κ → ℂ) :
    ‖∑ a ∈ s, w a‖ ^ 2 = ∑ a ∈ s, ∑ b ∈ s, (w a * conj (w b)).re := by
  have h : ∀ z : ℂ, ‖z‖ ^ 2 = (z * conj z).re := fun z ↦ by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h, map_sum, Finset.sum_mul_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Complex.re_sum _ _

/-- The second moment of a finite sum of complex random variables is at most the sum of the
norms of the mixed second moments. -/
theorem integral_norm_sq_sum_le {κ : Type*} [Fintype κ] {w : κ → Ω → ℂ}
    (hw : ∀ a b, Integrable (fun ω ↦ w a ω * conj (w b ω)) P) :
    Integrable (fun ω ↦ ‖∑ a, w a ω‖ ^ 2) P ∧
      ∫ ω, ‖∑ a, w a ω‖ ^ 2 ∂P ≤ ∑ a, ∑ b, ‖∫ ω, w a ω * conj (w b ω) ∂P‖ := by
  have hre : ∀ a b, Integrable (fun ω ↦ (w a ω * conj (w b ω)).re) P := fun a b ↦ (hw a b).re
  have heq : (fun ω ↦ ‖∑ a, w a ω‖ ^ 2) = fun ω ↦ ∑ a, ∑ b, (w a ω * conj (w b ω)).re := by
    funext ω
    exact norm_sq_sum_eq_sum_sum_re Finset.univ fun a ↦ w a ω
  have hint : Integrable (fun ω ↦ ∑ a, ∑ b, (w a ω * conj (w b ω)).re) P :=
    integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hre a b
  refine ⟨heq ▸ hint, ?_⟩
  rw [heq, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hre a b]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ hre a b]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  have h1 : ∫ ω, (w a ω * conj (w b ω)).re ∂P = (∫ ω, w a ω * conj (w b ω) ∂P).re :=
    integral_re (hw a b)
  rw [h1]
  exact (le_abs_self _).trans (Complex.abs_re_le_norm _)

section FourPoint

variable [DecidableEq ι] {h : ι → Ω → ℂ}

/-- The factor at the index `i` of the product `h k * conj (h l) * conj (h k') * h l'`. -/
private noncomputable def fourFactor (k l k' l' i : ι) (x : ℂ) : ℂ :=
  (if i = k then x else 1) * (if i = l then conj x else 1) * (if i = k' then conj x else 1) *
    (if i = l' then x else 1)

omit [Fintype ι] in
private theorem measurable_fourFactor (k l k' l' i : ι) : Measurable (fourFactor k l k' l' i) := by
  have hc : Measurable fun x : ℂ ↦ conj x := Complex.continuous_conj.measurable
  unfold fourFactor
  refine Measurable.mul (Measurable.mul (Measurable.mul ?_ ?_) ?_) ?_ <;> split_ifs <;>
    first | exact measurable_id | exact hc | exact measurable_const

/-- The expectation of a product of four independent variables factorizes over the indices. -/
private theorem integral_four (hind : iIndepFun h P) (hmeas : ∀ i, AEMeasurable (h i) P)
    (k l k' l' : ι) :
    ∫ ω, h k ω * conj (h l ω) * conj (h k' ω) * h l' ω ∂P =
      ∏ i, ∫ ω, fourFactor k l k' l' i (h i ω) ∂P := by
  have key := hind.integral_prod_comp hmeas (f := fourFactor k l k' l')
    fun i ↦ (measurable_fourFactor k l k' l' i).aestronglyMeasurable
  have hfun : (∏ i, fourFactor k l k' l' i ∘ h i) =
      fun ω ↦ h k ω * conj (h l ω) * conj (h k' ω) * h l' ω := by
    funext ω
    simp only [Finset.prod_apply, Function.comp_apply, fourFactor, Finset.prod_mul_distrib,
      Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hfun] at key
  exact key

omit [Fintype ι] [DecidableEq ι] in
private theorem integral_four_eq_zero_left [Finite ι] (hind : iIndepFun h P)
    (hmeas : ∀ i, AEMeasurable (h i) P) (hmean : ∀ k, ∫ ω, h k ω ∂P = 0) {k l k' l' : ι}
    (h1 : k ≠ l) (h2 : k ≠ k') (h3 : k ≠ l') :
    ∫ ω, h k ω * conj (h l ω) * conj (h k' ω) * h l' ω ∂P = 0 := by
  classical
  have := Fintype.ofFinite ι
  rw [integral_four hind hmeas]
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  simp only [fourFactor, ↓reduceIte, h1, h2, h3, mul_one]
  exact hmean k

omit [Fintype ι] [DecidableEq ι] in
private theorem integral_four_eq_zero_right [Finite ι] (hind : iIndepFun h P)
    (hmeas : ∀ i, AEMeasurable (h i) P) (hmean : ∀ k, ∫ ω, h k ω ∂P = 0) {k l k' l' : ι}
    (h1 : l ≠ k) (h2 : l ≠ k') (h3 : l ≠ l') :
    ∫ ω, h k ω * conj (h l ω) * conj (h k' ω) * h l' ω ∂P = 0 := by
  classical
  have := Fintype.ofFinite ι
  rw [integral_four hind hmeas]
  refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
  simp only [fourFactor, ↓reduceIte, h1, h2, h3, mul_one, one_mul]
  rw [integral_conj, hmean l, map_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- The expectation of `h k * conj (h l) * conj (h k') * h l'` is at most
`𝔼 |h k| ^ 2 * 𝔼 |h l| ^ 2` in norm, when `k ≠ l` and `(k', l')` is `(k, l)` or `(l, k)`. -/
private theorem norm_integral_four_le [Finite ι] (hind : iIndepFun h P)
    (hmeas : ∀ i, AEMeasurable (h i) P) {k l k' l' : ι} (hkl : k ≠ l)
    (hp : (k' = k ∧ l' = l) ∨ (k' = l ∧ l' = k)) :
    ‖∫ ω, h k ω * conj (h l ω) * conj (h k' ω) * h l' ω ∂P‖ ≤
      (∫ ω, ‖h k ω‖ ^ 2 ∂P) * ∫ ω, ‖h l ω‖ ^ 2 ∂P := by
  classical
  have := Fintype.ofFinite ι
  have hP := hind.isProbabilityMeasure
  have hlk : l ≠ k := hkl.symm
  rw [integral_four hind hmeas, Finset.prod_eq_mul k l hkl, norm_mul]
  · have hb : ∀ (i : ι) (g : ℂ → ℂ), (∀ x, ‖g x‖ = ‖x‖ ^ 2) →
        ‖∫ ω, g (h i ω) ∂P‖ ≤ ∫ ω, ‖h i ω‖ ^ 2 ∂P := fun i g hg ↦ by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      simp_rw [hg]
    refine mul_le_mul (hb k _ fun x ↦ ?_) (hb l _ fun x ↦ ?_) (norm_nonneg _)
      (integral_nonneg fun ω ↦ by positivity)
    · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [fourFactor, hkl, sq]
    · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [fourFactor, hlk, sq]
  · intro i _ hi
    have h1 : i ≠ k := hi.1
    have h2 : i ≠ l := hi.2
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [fourFactor, h1, h2]
  · exact fun hk ↦ absurd (Finset.mem_univ _) hk
  · exact fun hk ↦ absurd (Finset.mem_univ _) hk

end FourPoint

/-- The variance bound, for a matrix given as a function of two indices. -/
private theorem integral_norm_sq_sum_mul_mul_conj_sub_le_aux {h : ι → Ω → ℂ}
    (hind : iIndepFun h P) (hL4 : ∀ k, MemLp (h k) 4 P) (hmean : ∀ k, ∫ ω, h k ω ∂P = 0) {K : ℝ}
    (hK : ∀ k, ∫ ω, ‖h k ω‖ ^ 4 ∂P ≤ K) (B : ι → ι → ℂ) :
    Integrable (fun ω ↦ ‖∑ k, ∑ l, h k ω * B k l * conj (h l ω) -
        ∑ k, ((∫ ω, ‖h k ω‖ ^ 2 ∂P : ℝ) : ℂ) * B k k‖ ^ 2) P ∧
    ∫ ω, ‖∑ k, ∑ l, h k ω * B k l * conj (h l ω) -
        ∑ k, ((∫ ω, ‖h k ω‖ ^ 2 ∂P : ℝ) : ℂ) * B k k‖ ^ 2 ∂P ≤
      4 * K * ∑ k, ∑ l, ‖B k l‖ ^ 2 := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨k₀⟩⟩
  · exact ⟨by simp, by simp⟩
  have hP := hind.isProbabilityMeasure
  have hsm : ∀ i, AEStronglyMeasurable (h i) P := fun i ↦ (hL4 i).aestronglyMeasurable
  have hmeas : ∀ i, AEMeasurable (h i) P := fun i ↦ (hsm i).aemeasurable
  have hint4 : ∀ i, Integrable (fun ω ↦ ‖h i ω‖ ^ 4) P := fun i ↦
    (hL4 i).integrable_norm_pow (by norm_num)
  have hint2 : ∀ i, Integrable (fun ω ↦ ‖h i ω‖ ^ 2) P := fun i ↦
    ((hL4 i).mono_exponent (by norm_num : (2 : ENNReal) ≤ 4)).integrable_norm_pow (by norm_num)
  set v : ι → ℝ := fun k ↦ ∫ ω, ‖h k ω‖ ^ 2 ∂P with hv
  have hv0 : ∀ k, 0 ≤ v k := fun k ↦ integral_nonneg fun ω ↦ by positivity
  -- the variance of `‖h k‖ ^ 2`
  have hdint : ∀ k, Integrable (fun ω ↦ (‖h k ω‖ ^ 2 - v k) ^ 2) P := fun k ↦ by
    have he : (fun ω ↦ (‖h k ω‖ ^ 2 - v k) ^ 2) =
        fun ω ↦ ‖h k ω‖ ^ 4 - 2 * v k * ‖h k ω‖ ^ 2 + v k ^ 2 := by
      funext ω
      ring
    rw [he]
    exact ((hint4 k).sub ((hint2 k).const_mul _)).add (integrable_const _)
  have hvar : ∀ k, ∫ ω, (‖h k ω‖ ^ 2 - v k) ^ 2 ∂P = ∫ ω, ‖h k ω‖ ^ 4 ∂P - v k ^ 2 := by
    intro k
    have he : (fun ω ↦ (‖h k ω‖ ^ 2 - v k) ^ 2) =
        fun ω ↦ ‖h k ω‖ ^ 4 - 2 * v k * ‖h k ω‖ ^ 2 + v k ^ 2 := by
      funext ω
      ring
    have hA : Integrable (fun ω ↦ 2 * v k * ‖h k ω‖ ^ 2) P := (hint2 k).const_mul _
    have hAB : Integrable (fun ω ↦ ‖h k ω‖ ^ 4 - 2 * v k * ‖h k ω‖ ^ 2) P := (hint4 k).sub hA
    rw [he, integral_add hAB (integrable_const _), integral_sub (hint4 k) hA, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    change ∫ ω, ‖h k ω‖ ^ 4 ∂P - 2 * v k * v k + v k ^ 2 = _
    ring
  have hvK : ∀ k, v k ^ 2 ≤ K := fun k ↦ by
    have h0 : 0 ≤ ∫ ω, (‖h k ω‖ ^ 2 - v k) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    rw [hvar k] at h0
    linarith [hK k]
  have hdK : ∀ k, ∫ ω, (‖h k ω‖ ^ 2 - v k) ^ 2 ∂P ≤ K := fun k ↦ by
    rw [hvar k]
    linarith [hK k, sq_nonneg (v k)]
  have hvv : ∀ k l, v k * v l ≤ K := fun k l ↦ by
    nlinarith [hvK k, hvK l, sq_nonneg (v k - v l)]
  have hK0 : 0 ≤ K := (sq_nonneg (v k₀)).trans (hvK k₀)
  -- the diagonal part and the off-diagonal part
  set D : Ω → ℂ := fun ω ↦ ∑ k, ((‖h k ω‖ ^ 2 - v k : ℝ) : ℂ) * B k k with hD
  set O : Ω → ℂ := fun ω ↦ ∑ p : ι × ι,
    (if p.1 = p.2 then 0 else B p.1 p.2) * (h p.1 ω * conj (h p.2 ω)) with hO
  have hdecomp : ∀ ω, ∑ k, ∑ l, h k ω * B k l * conj (h l ω) -
      ∑ k, ((v k : ℝ) : ℂ) * B k k = D ω + O ω := by
    intro ω
    simp only [hD, hO]
    rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : ∀ l, (if k = l then 0 else B k l) * (h k ω * conj (h l ω)) =
        h k ω * B k l * conj (h l ω) -
          (if k = l then h k ω * B k l * conj (h l ω) else 0) := fun l ↦ by
      split_ifs <;> ring
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hn : h k ω * conj (h k ω) = ((‖h k ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast at hn ⊢
    linear_combination (B k k) * hn
  -- the diagonal part
  have hDbound : Integrable (fun ω ↦ ‖D ω‖ ^ 2) P ∧
      ∫ ω, ‖D ω‖ ^ 2 ∂P ≤ K * ∑ k, ‖B k k‖ ^ 2 := by
    have hdm : ∀ k, AEStronglyMeasurable (fun ω ↦ ‖h k ω‖ ^ 2 - v k) P := fun k ↦
      ((hsm k).norm.pow 2).sub aestronglyMeasurable_const
    have hdd : ∀ a b, Integrable (fun ω ↦ (‖h a ω‖ ^ 2 - v a) * (‖h b ω‖ ^ 2 - v b)) P :=
      fun a b ↦ by
        refine Integrable.mono' ((hdint a).add (hdint b)) ((hdm a).mul (hdm b))
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        simp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith [sq_nonneg ((‖h a ω‖ ^ 2 - v a) - (‖h b ω‖ ^ 2 - v b)),
          sq_nonneg ((‖h a ω‖ ^ 2 - v a) + (‖h b ω‖ ^ 2 - v b))]
    have hwe : ∀ a b ω, ((‖h a ω‖ ^ 2 - v a : ℝ) : ℂ) * B a a *
        conj (((‖h b ω‖ ^ 2 - v b : ℝ) : ℂ) * B b b) =
        (((‖h a ω‖ ^ 2 - v a) * (‖h b ω‖ ^ 2 - v b) : ℝ) : ℂ) * (B a a * conj (B b b)) :=
      fun a b ω ↦ by
        rw [map_mul, Complex.conj_ofReal]
        push_cast
        ring
    have hw : ∀ a b, Integrable (fun ω ↦ ((‖h a ω‖ ^ 2 - v a : ℝ) : ℂ) * B a a *
        conj (((‖h b ω‖ ^ 2 - v b : ℝ) : ℂ) * B b b)) P := fun a b ↦ by
      simp_rw [hwe]
      exact (hdd a b).ofReal.mul_const _
    obtain ⟨hi, hle⟩ := integral_norm_sq_sum_le (P := P)
      (w := fun k ω ↦ ((‖h k ω‖ ^ 2 - v k : ℝ) : ℂ) * B k k) hw
    refine ⟨hi, hle.trans ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hzero : ∀ b, b ≠ a → ‖∫ ω, ((‖h a ω‖ ^ 2 - v a : ℝ) : ℂ) * B a a *
        conj (((‖h b ω‖ ^ 2 - v b : ℝ) : ℂ) * B b b) ∂P‖ = 0 := fun b hb ↦ by
      simp_rw [hwe]
      rw [integral_mul_const, integral_complex_ofReal]
      have hindep : IndepFun (fun ω ↦ ‖h a ω‖ ^ 2 - v a) (fun ω ↦ ‖h b ω‖ ^ 2 - v b) P :=
        (hind.indepFun hb.symm).comp (φ := fun x : ℂ ↦ ‖x‖ ^ 2 - v a)
          (ψ := fun x : ℂ ↦ ‖x‖ ^ 2 - v b) (by fun_prop) (by fun_prop)
      have h0 : ∀ k, ∫ ω, (‖h k ω‖ ^ 2 - v k) ∂P = 0 := fun k ↦ by
        rw [integral_sub (hint2 k) (integrable_const _), integral_const, probReal_univ, one_smul]
        exact sub_self _
      rw [hindep.integral_fun_mul_eq_mul_integral (hdm a) (hdm b), h0 a, zero_mul]
      simp
    rw [Finset.sum_eq_single a (fun b _ hb ↦ hzero b hb)
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    simp_rw [hwe]
    rw [integral_mul_const, integral_complex_ofReal, norm_mul, Complex.norm_real, norm_mul,
      RCLike.norm_conj, ← sq]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have he : (fun ω ↦ (‖h a ω‖ ^ 2 - v a) * (‖h a ω‖ ^ 2 - v a)) =
        fun ω ↦ (‖h a ω‖ ^ 2 - v a) ^ 2 := by
      funext ω
      ring
    rw [he, Real.norm_of_nonneg (integral_nonneg fun ω ↦ sq_nonneg _)]
    exact hdK a
  -- the off-diagonal part
  set c : ι × ι → ℂ := fun p ↦ if p.1 = p.2 then 0 else B p.1 p.2 with hc
  have hObound : Integrable (fun ω ↦ ‖O ω‖ ^ 2) P ∧
      ∫ ω, ‖O ω‖ ^ 2 ∂P ≤ 2 * K * ∑ p, ‖c p‖ ^ 2 := by
    have h4int : ∀ k l k' l', Integrable
        (fun ω ↦ h k ω * conj (h l ω) * conj (h k' ω) * h l' ω) P := fun k l k' l' ↦ by
      refine Integrable.mono' ((((hint4 k).add (hint4 l)).add (hint4 k')).add (hint4 l')) ?_
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      · exact (((hsm k).mul (Complex.continuous_conj.comp_aestronglyMeasurable (hsm l))).mul
          (Complex.continuous_conj.comp_aestronglyMeasurable (hsm k'))).mul (hsm l')
      · simp only [Pi.add_apply, norm_mul, RCLike.norm_conj]
        have ha := norm_nonneg (h k ω)
        have hb := norm_nonneg (h l ω)
        have hc' := norm_nonneg (h k' ω)
        have hd := norm_nonneg (h l' ω)
        nlinarith [sq_nonneg (‖h k ω‖ * ‖h l ω‖ - ‖h k' ω‖ * ‖h l' ω‖),
          sq_nonneg (‖h k ω‖ ^ 2 - ‖h l ω‖ ^ 2), sq_nonneg (‖h k' ω‖ ^ 2 - ‖h l' ω‖ ^ 2),
          mul_nonneg (mul_nonneg ha hb) (mul_nonneg hc' hd)]
    have hwe : ∀ (p q : ι × ι) (ω : Ω), c p * (h p.1 ω * conj (h p.2 ω)) *
        conj (c q * (h q.1 ω * conj (h q.2 ω))) =
        c p * conj (c q) * (h p.1 ω * conj (h p.2 ω) * conj (h q.1 ω) * h q.2 ω) :=
      fun p q ω ↦ by
        simp only [map_mul, Complex.conj_conj]
        ring
    have hw : ∀ p q : ι × ι, Integrable (fun ω ↦ c p * (h p.1 ω * conj (h p.2 ω)) *
        conj (c q * (h q.1 ω * conj (h q.2 ω)))) P := fun p q ↦ by
      simp_rw [hwe]
      exact (h4int _ _ _ _).const_mul _
    obtain ⟨hi, hle⟩ := integral_norm_sq_sum_le (P := P)
      (w := fun (p : ι × ι) ω ↦ c p * (h p.1 ω * conj (h p.2 ω))) hw
    refine ⟨hi, hle.trans ?_⟩
    have hΓ : ∀ p q : ι × ι, ‖∫ ω, c p * (h p.1 ω * conj (h p.2 ω)) *
        conj (c q * (h q.1 ω * conj (h q.2 ω))) ∂P‖ = ‖c p‖ * ‖c q‖ *
        ‖∫ ω, h p.1 ω * conj (h p.2 ω) * conj (h q.1 ω) * h q.2 ω ∂P‖ := fun p q ↦ by
      simp_rw [hwe]
      rw [integral_const_mul, norm_mul, norm_mul, RCLike.norm_conj]
    simp_rw [hΓ]
    have hrow : ∀ p : ι × ι, ∑ q : ι × ι, ‖c p‖ * ‖c q‖ *
        ‖∫ ω, h p.1 ω * conj (h p.2 ω) * conj (h q.1 ω) * h q.2 ω ∂P‖ ≤
        K * (‖c p‖ ^ 2 + ‖c p‖ * ‖c p.swap‖) := by
      intro p
      by_cases hp : p.1 = p.2
      · have hcp : c p = 0 := by simp [hc, hp]
        simp [hcp]
      · have hne : p ≠ p.swap := fun h ↦ hp (congrArg Prod.fst h)
        have hz : ∀ q : ι × ι, q ∉ ({p, p.swap} : Finset (ι × ι)) → ‖c p‖ * ‖c q‖ *
            ‖∫ ω, h p.1 ω * conj (h p.2 ω) * conj (h q.1 ω) * h q.2 ω ∂P‖ = 0 := by
          intro q hq
          rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
          by_cases hq12 : q.1 = q.2
          · have hcq : c q = 0 := by simp [hc, hq12]
            simp [hcq]
          · have hzero : ∫ ω, h p.1 ω * conj (h p.2 ω) * conj (h q.1 ω) * h q.2 ω ∂P = 0 := by
              by_cases h1 : p.1 = q.1
              · exact integral_four_eq_zero_right hind hmeas hmean (Ne.symm hp)
                  (fun h ↦ hp (h1.trans h.symm)) (fun h ↦ hq.1 (Prod.ext h1.symm h.symm))
              · by_cases h2 : p.1 = q.2
                · exact integral_four_eq_zero_right hind hmeas hmean (Ne.symm hp)
                    (fun h ↦ hq.2 (Prod.ext h.symm h2.symm)) (fun h ↦ hp (h2.trans h.symm))
                · exact integral_four_eq_zero_left hind hmeas hmean hp h1 h2
            rw [hzero, norm_zero, mul_zero]
        rw [← Finset.sum_subset (Finset.subset_univ {p, p.swap}) (fun q _ hq ↦ hz q hq),
          Finset.sum_pair hne]
        have hb1 := (norm_integral_four_le hind hmeas hp (Or.inl ⟨rfl, rfl⟩)).trans (hvv p.1 p.2)
        have hb2 := (norm_integral_four_le hind hmeas (k' := p.swap.1) (l' := p.swap.2) hp
          (Or.inr ⟨rfl, rfl⟩)).trans (hvv p.1 p.2)
        have h1 := mul_le_mul_of_nonneg_left hb1
          (mul_nonneg (norm_nonneg (c p)) (norm_nonneg (c p)))
        have h2 := mul_le_mul_of_nonneg_left hb2
          (mul_nonneg (norm_nonneg (c p)) (norm_nonneg (c p.swap)))
        nlinarith [h1, h2]
    have hswap : ∑ p : ι × ι, ‖c p.swap‖ ^ 2 = ∑ p : ι × ι, ‖c p‖ ^ 2 :=
      (Equiv.prodComm ι ι).sum_comp fun p ↦ ‖c p‖ ^ 2
    calc ∑ p : ι × ι, ∑ q : ι × ι, ‖c p‖ * ‖c q‖ *
          ‖∫ ω, h p.1 ω * conj (h p.2 ω) * conj (h q.1 ω) * h q.2 ω ∂P‖
        ≤ ∑ p : ι × ι, K * (‖c p‖ ^ 2 + ‖c p‖ * ‖c p.swap‖) :=
          Finset.sum_le_sum fun p _ ↦ hrow p
      _ ≤ ∑ p : ι × ι, K * (3 / 2 * ‖c p‖ ^ 2 + 1 / 2 * ‖c p.swap‖ ^ 2) := by
          refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ hK0
          nlinarith [sq_nonneg (‖c p‖ - ‖c p.swap‖)]
      _ = 2 * K * ∑ p : ι × ι, ‖c p‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hswap]
          ring
  -- conclusion
  obtain ⟨hDi, hDb⟩ := hDbound
  obtain ⟨hOi, hOb⟩ := hObound
  have hsplit : ∑ k, ‖B k k‖ ^ 2 + ∑ p, ‖c p‖ ^ 2 = ∑ k, ∑ l, ‖B k l‖ ^ 2 := by
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : ∀ l, ‖c (k, l)‖ ^ 2 = ‖B k l‖ ^ 2 - (if k = l then ‖B k l‖ ^ 2 else 0) := fun l ↦ by
      simp only [hc]
      split_ifs <;> simp
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  have hdiag0 : 0 ≤ ∑ k, ‖B k k‖ ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hXm : AEStronglyMeasurable (fun ω ↦ ‖∑ k, ∑ l, h k ω * B k l * conj (h l ω) -
      ∑ k, ((v k : ℝ) : ℂ) * B k k‖ ^ 2) P :=
    (((Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦ ((hsm k).mul_const _).mul
        (Complex.continuous_conj.comp_aestronglyMeasurable (hsm l))).sub
      aestronglyMeasurable_const).norm).pow 2
  have hXle : ∀ ω, ‖D ω + O ω‖ ^ 2 ≤ 2 * ‖D ω‖ ^ 2 + 2 * ‖O ω‖ ^ 2 := fun ω ↦ by
    nlinarith [norm_add_le (D ω) (O ω), norm_nonneg (D ω + O ω), sq_nonneg (‖D ω‖ - ‖O ω‖)]
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' ((hDi.const_mul 2).add (hOi.const_mul 2)) hXm
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [hdecomp, Real.norm_of_nonneg (sq_nonneg _)]
    exact hXle ω
  calc ∫ ω, ‖∑ k, ∑ l, h k ω * B k l * conj (h l ω) - ∑ k, ((v k : ℝ) : ℂ) * B k k‖ ^ 2 ∂P
      = ∫ ω, ‖D ω + O ω‖ ^ 2 ∂P := by simp_rw [hdecomp]
    _ ≤ ∫ ω, (2 * ‖D ω‖ ^ 2 + 2 * ‖O ω‖ ^ 2) ∂P := by
        exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _)
          ((hDi.const_mul 2).add (hOi.const_mul 2)) (Filter.Eventually.of_forall hXle)
    _ = 2 * ∫ ω, ‖D ω‖ ^ 2 ∂P + 2 * ∫ ω, ‖O ω‖ ^ 2 ∂P := by
        rw [integral_add (hDi.const_mul 2) (hOi.const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ 4 * K * ∑ k, ∑ l, ‖B k l‖ ^ 2 := by
        rw [← hsplit]
        nlinarith [mul_nonneg hK0 hdiag0]

/-- The centred quadratic form of `integral_norm_sq_sum_mul_mul_conj_sub_le` is square
integrable. -/
theorem integrable_norm_sq_sum_mul_mul_conj_sub {h : ι → Ω → ℂ} (hind : iIndepFun h P)
    (hL4 : ∀ k, MemLp (h k) 4 P) (hmean : ∀ k, ∫ ω, h k ω ∂P = 0) (B : Matrix ι ι ℂ) :
    Integrable (fun ω ↦ ‖∑ k, ∑ l, h k ω * B k l * conj (h l ω) -
      ∑ k, ((∫ ω, ‖h k ω‖ ^ 2 ∂P : ℝ) : ℂ) * B k k‖ ^ 2) P := by
  exact (integral_norm_sq_sum_mul_mul_conj_sub_le_aux hind hL4 hmean
    (K := Finset.univ.sup' ⟨none, Finset.mem_univ _⟩ fun k : Option ι ↦
      k.elim 0 fun k ↦ ∫ ω, ‖h k ω‖ ^ 4 ∂P)
    (fun k ↦ Finset.le_sup' (fun k : Option ι ↦ k.elim 0 fun k ↦ ∫ ω, ‖h k ω‖ ^ 4 ∂P)
      (Finset.mem_univ (some k))) fun k l ↦ B k l).1

/-- **The variance of a quadratic form in independent random variables.** Let `h k` be
independent centred complex random variables with `𝔼 |h k| ^ 4 ≤ K`, and let `B` be a matrix.
Then

`𝔼 |∑ k l, h k * B k l * conj (h l) - ∑ k, 𝔼 |h k| ^ 2 * B k k| ^ 2`

is at most `4 * K * ∑ k l, |B k l| ^ 2`. -/
theorem integral_norm_sq_sum_mul_mul_conj_sub_le {h : ι → Ω → ℂ} (hind : iIndepFun h P)
    (hL4 : ∀ k, MemLp (h k) 4 P) (hmean : ∀ k, ∫ ω, h k ω ∂P = 0) {K : ℝ}
    (hK : ∀ k, ∫ ω, ‖h k ω‖ ^ 4 ∂P ≤ K) (B : Matrix ι ι ℂ) :
    ∫ ω, ‖∑ k, ∑ l, h k ω * B k l * conj (h l ω) -
        ∑ k, ((∫ ω, ‖h k ω‖ ^ 2 ∂P : ℝ) : ℂ) * B k k‖ ^ 2 ∂P ≤
      4 * K * ∑ k, ∑ l, ‖B k l‖ ^ 2 :=
  (integral_norm_sq_sum_mul_mul_conj_sub_le_aux hind hL4 hmean hK fun k l ↦ B k l).2

/-! ### Second moments only: truncation -/

/-- The second moment of a centred random vector is the second moment minus the square of the
mean. -/
theorem integral_norm_sub_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : Ω → E} (hf : MemLp f 2 P) :
    ∫ ω, ‖f ω - ∫ ω', f ω' ∂P‖ ^ 2 ∂P = (∫ ω, ‖f ω‖ ^ 2 ∂P) - ‖∫ ω, f ω ∂P‖ ^ 2 := by
  have hfi : Integrable f P := hf.integrable one_le_two
  have hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := hf.integrable_norm_pow (by norm_num)
  set c : E := ∫ ω, f ω ∂P with hc
  have hin : Integrable (fun ω ↦ inner ℝ c (f ω)) P := hfi.const_inner c
  have e : ∀ ω, ‖f ω - c‖ ^ 2 = ‖f ω‖ ^ 2 - 2 * inner ℝ c (f ω) + ‖c‖ ^ 2 := fun ω ↦ by
    rw [norm_sub_sq_real, real_inner_comm]
  simp_rw [e]
  have h0 : Integrable (fun ω ↦ 2 * inner ℝ c (f ω)) P := hin.const_mul 2
  have h1 : Integrable (fun ω ↦ ‖f ω‖ ^ 2 - 2 * inner ℝ c (f ω)) P := hf2.sub h0
  have h3 : Integrable (fun _ : Ω ↦ ‖c‖ ^ 2) P := integrable_const _
  rw [integral_add h1 h3, integral_sub hf2 h0, integral_const_mul, integral_const, probReal_univ,
    one_smul, integral_inner hfi c, ← hc, real_inner_self_eq_norm_sq]
  ring

omit mΩ in
/-- Adding a vector `u` to both arguments of a bounded sesquilinear form changes it by at most
`β * (t * ‖x‖ ^ 2 + (1 / t + 1) * ‖u‖ ^ 2)`, for every `t > 0`. -/
theorem norm_sum_sum_add_sub_le {B : ι → ι → ℂ} {β t : ℝ} (hβ : 0 ≤ β) (ht : 0 < t)
    (hB : ∀ a b : ι → ℂ, ‖∑ k, ∑ l, a k * B k l * conj (b l)‖ ≤
      β * (√(∑ k, ‖a k‖ ^ 2) * √(∑ l, ‖b l‖ ^ 2))) (x u : ι → ℂ) :
    ‖(∑ k, ∑ l, (x k + u k) * B k l * conj (x l + u l)) -
        ∑ k, ∑ l, x k * B k l * conj (x l)‖ ≤
      β * (t * ∑ k, ‖x k‖ ^ 2 + (t⁻¹ + 1) * ∑ k, ‖u k‖ ^ 2) := by
  have e : (∑ k, ∑ l, (x k + u k) * B k l * conj (x l + u l)) -
      ∑ k, ∑ l, x k * B k l * conj (x l) =
      (∑ k, ∑ l, u k * B k l * conj (x l)) + (∑ k, ∑ l, x k * B k l * conj (u l)) +
        ∑ k, ∑ l, u k * B k l * conj (u l) := by
    simp only [add_mul, mul_add, map_add, Finset.sum_add_distrib]
    ring
  rw [e]
  set X : ℝ := ∑ k, ‖x k‖ ^ 2 with hX
  set U : ℝ := ∑ k, ‖u k‖ ^ 2 with hU
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun k _ ↦ by positivity
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun k _ ↦ by positivity
  have h1 := hB u x
  have h2 := hB x u
  have h3 := hB u u
  rw [← hX, ← hU] at h1 h2
  rw [← hU, Real.mul_self_sqrt hU0] at h3
  have hsx : √X ^ 2 = X := Real.sq_sqrt hX0
  have hsu : √U ^ 2 = U := Real.sq_sqrt hU0
  have hy : 2 * (√X * √U) ≤ t * X + t⁻¹ * U := by
    have h := mul_nonneg (inv_nonneg.2 ht.le) (sq_nonneg (t * √X - √U))
    have e2 : t⁻¹ * (t * √X - √U) ^ 2 = t * √X ^ 2 - 2 * (√X * √U) + t⁻¹ * √U ^ 2 := by
      field_simp
      ring
    rw [e2, hsx, hsu] at h
    linarith
  have hn := norm_add₃_le (a := ∑ k, ∑ l, u k * B k l * conj (x l))
    (b := ∑ k, ∑ l, x k * B k l * conj (u l)) (c := ∑ k, ∑ l, u k * B k l * conj (u l))
  have hm : β * (2 * (√X * √U)) ≤ β * (t * X + t⁻¹ * U) := mul_le_mul_of_nonneg_left hy hβ
  have hc : √U * √X = √X * √U := mul_comm _ _
  rw [hc] at h1
  nlinarith

/-- The quadratic form of a vector with independent centred entries with second moments only:
integrability and the bound on the first moment, together. The entries are truncated at level
`t`, the truncated entries are centred, and `integral_norm_sq_sum_mul_mul_conj_sub_le` is applied
to them: their fourth moments are at most `4 * t ^ 2 * v`. -/
private theorem integral_norm_sum_mul_mul_conj_sub_le_aux {h : ι → Ω → ℂ} (hind : iIndepFun h P)
    (hm : ∀ k, Measurable (h k)) (hL2 : ∀ k, MemLp (h k) 2 P)
    (hmean : ∀ k, ∫ ω, h k ω ∂P = 0) {v : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ k, ∫ ω, ‖h k ω‖ ^ 2 ∂P = v) (B : ι → ι → ℂ) {β D t : ℝ} (hβ : 0 ≤ β) (ht : 0 < t)
    (hB : ∀ a b : ι → ℂ, ‖∑ k, ∑ l, a k * B k l * conj (b l)‖ ≤
      β * (√(∑ k, ‖a k‖ ^ 2) * √(∑ l, ‖b l‖ ^ 2)))
    (hdiag : ∀ k, ‖B k k‖ ≤ β) (hD : ∑ k, ∑ l, ‖B k l‖ ^ 2 ≤ D) :
    Integrable (fun ω ↦ ‖(∑ k, ∑ l, h k ω * B k l * conj (h l ω)) - ∑ k, (v : ℂ) * B k k‖) P ∧
    ∫ ω, ‖(∑ k, ∑ l, h k ω * B k l * conj (h l ω)) - ∑ k, (v : ℂ) * B k k‖ ∂P ≤
      β * (2 * t * (Fintype.card ι * v) +
        (2 / t + 4) * ∑ k, ∫ ω in {ω | t ≤ ‖h k ω‖}, ‖h k ω‖ ^ 2 ∂P) +
      t * (1 + 16 * v * D) / 2 := by
  classical
  have hP := hind.isProbabilityMeasure
  -- the truncation
  let φ : ℂ → ℂ := fun x ↦ if ‖x‖ < t then x else 0
  have hφm : Measurable φ :=
    Measurable.ite (measurableSet_lt measurable_norm measurable_const) measurable_id
      measurable_const
  have hφt : ∀ x, ‖φ x‖ ≤ t := fun x ↦ by
    by_cases hx : ‖x‖ < t
    · simp only [φ, hx, ↓reduceIte]
      exact hx.le
    · simp only [φ, hx, ↓reduceIte, norm_zero]
      exact ht.le
  have hφx : ∀ x, ‖φ x‖ ≤ ‖x‖ := fun x ↦ by
    by_cases hx : ‖x‖ < t
    · simp only [φ, hx, ↓reduceIte, le_refl]
    · simp only [φ, hx, ↓reduceIte, norm_zero]
      exact norm_nonneg _
  have hsplit : ∀ x : ℂ, ‖x‖ ^ 2 = ‖φ x‖ ^ 2 + ‖x - φ x‖ ^ 2 := fun x ↦ by
    by_cases hx : ‖x‖ < t
    · simp [φ, hx]
    · simp [φ, hx]
  have hlarge : ∀ x : ℂ, ‖x - φ x‖ ^ 2 = if t ≤ ‖x‖ then ‖x‖ ^ 2 else 0 := fun x ↦ by
    by_cases hx : ‖x‖ < t
    · simp [φ, hx, not_le.2 hx]
    · simp [φ, hx, not_lt.1 hx]
  -- integrability
  have hh2 : ∀ k, Integrable (fun ω ↦ ‖h k ω‖ ^ 2) P := fun k ↦
    (hL2 k).integrable_norm_pow (by norm_num)
  have hg'L : ∀ (k : ι) (p : ENNReal), MemLp (fun ω ↦ φ (h k ω)) p P := fun k p ↦
    MemLp.of_bound (hφm.comp (hm k)).aestronglyMeasurable t
      (Filter.Eventually.of_forall fun ω ↦ hφt _)
  have hg'2 : ∀ k, Integrable (fun ω ↦ ‖φ (h k ω)‖ ^ 2) P := fun k ↦
    (hg'L k 2).integrable_norm_pow (by norm_num)
  have hg''L : ∀ k, MemLp (fun ω ↦ h k ω - φ (h k ω)) 2 P := fun k ↦ (hL2 k).sub (hg'L k 2)
  have hg''2 : ∀ k, Integrable (fun ω ↦ ‖h k ω - φ (h k ω)‖ ^ 2) P := fun k ↦
    (hg''L k).integrable_norm_pow (by norm_num)
  -- the large part
  set L : ι → ℝ := fun k ↦ ∫ ω in {ω | t ≤ ‖h k ω‖}, ‖h k ω‖ ^ 2 ∂P with hL
  have hLeq : ∀ k, ∫ ω, ‖h k ω - φ (h k ω)‖ ^ 2 ∂P = L k := fun k ↦ by
    have hset : MeasurableSet {ω | t ≤ ‖h k ω‖} := measurableSet_le measurable_const (hm k).norm
    rw [hL]
    simp only
    rw [← integral_indicator hset]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [hlarge, Set.indicator, Set.mem_ofPred_eq]
  have hL0 : ∀ k, 0 ≤ L k := fun k ↦ by
    rw [← hLeq k]
    exact integral_nonneg fun ω ↦ by positivity
  have hvsplit : ∀ k, (∫ ω, ‖φ (h k ω)‖ ^ 2 ∂P) + L k = v := fun k ↦ by
    rw [← hLeq k, ← integral_add (hg'2 k) (hg''2 k), ← hv k]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ (hsplit _).symm)
  -- the mean of the truncated variable
  set m : ι → ℂ := fun k ↦ ∫ ω, φ (h k ω) ∂P with hmdef
  have hmt : ∀ k, ‖m k‖ ≤ t := fun k ↦ by
    have := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω ↦ φ (h k ω)) (C := t)
      (Filter.Eventually.of_forall fun ω ↦ hφt _)
    rwa [probReal_univ, mul_one] at this
  have hm2 : ∀ k, ‖m k‖ ^ 2 ≤ L k := fun k ↦ by
    have h1 := integral_norm_sub_integral_sq (hg''L k)
    have h2 : ∫ ω, (h k ω - φ (h k ω)) ∂P = -m k := by
      rw [integral_sub ((hL2 k).integrable one_le_two) ((hg'L k 1).integrable le_rfl), hmean k,
        zero_sub]
    rw [h2, norm_neg, hLeq k] at h1
    have h3 : 0 ≤ ∫ ω, ‖h k ω - φ (h k ω) - -m k‖ ^ 2 ∂P := integral_nonneg fun ω ↦ by positivity
    linarith
  -- the centred truncated variable
  let g : ι → Ω → ℂ := fun k ω ↦ φ (h k ω) - m k
  have hgbd : ∀ k ω, ‖g k ω‖ ≤ 2 * t := fun k ω ↦
    (norm_sub_le _ _).trans (by linarith [hφt (h k ω), hmt k])
  have hgmeas : ∀ k, Measurable (g k) := fun k ↦ (hφm.comp (hm k)).sub measurable_const
  have hgL : ∀ (k : ι) (p : ENNReal), MemLp (g k) p P := fun k p ↦
    MemLp.of_bound (hgmeas k).aestronglyMeasurable (2 * t) (Filter.Eventually.of_forall (hgbd k))
  have hg2 : ∀ k, Integrable (fun ω ↦ ‖g k ω‖ ^ 2) P := fun k ↦
    (hgL k 2).integrable_norm_pow (by norm_num)
  have hgmean : ∀ k, ∫ ω, g k ω ∂P = 0 := fun k ↦ by
    change ∫ ω, (φ (h k ω) - m k) ∂P = 0
    rw [integral_sub ((hg'L k 1).integrable le_rfl) (integrable_const _), integral_const,
      probReal_univ, one_smul]
    exact sub_self _
  have hgsq : ∀ k, ∫ ω, ‖g k ω‖ ^ 2 ∂P = (∫ ω, ‖φ (h k ω)‖ ^ 2 ∂P) - ‖m k‖ ^ 2 := fun k ↦
    integral_norm_sub_integral_sq (hg'L k 2)
  have hgv : ∀ k, ∫ ω, ‖g k ω‖ ^ 2 ∂P ≤ v := fun k ↦ by
    rw [hgsq k]
    have := hvsplit k
    have := hL0 k
    have : 0 ≤ ‖m k‖ ^ 2 := by positivity
    linarith
  have hgind : iIndepFun g P :=
    hind.comp (fun k x ↦ φ x - m k) fun k ↦ hφm.sub measurable_const
  have hK : ∀ k, ∫ ω, ‖g k ω‖ ^ 4 ∂P ≤ 4 * t ^ 2 * v := fun k ↦ by
    have hpt : ∀ ω, ‖g k ω‖ ^ 4 ≤ 4 * t ^ 2 * ‖g k ω‖ ^ 2 := fun ω ↦ by
      have h1 := hgbd k ω
      have h2 : ‖g k ω‖ ^ 2 ≤ (2 * t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖g k ω‖)]
    calc ∫ ω, ‖g k ω‖ ^ 4 ∂P ≤ ∫ ω, 4 * t ^ 2 * ‖g k ω‖ ^ 2 ∂P :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω ↦ by positivity)
            ((hg2 k).const_mul _) (Filter.Eventually.of_forall hpt)
      _ = 4 * t ^ 2 * ∫ ω, ‖g k ω‖ ^ 2 ∂P := integral_const_mul _ _
      _ ≤ 4 * t ^ 2 * v := mul_le_mul_of_nonneg_left (hgv k) (by positivity)
  -- the quadratic form of the centred truncated vector
  have hQ := integral_norm_sq_sum_mul_mul_conj_sub_le hgind (fun k ↦ hgL k 4) hgmean hK
    (Matrix.of B)
  have hQi := integrable_norm_sq_sum_mul_mul_conj_sub hgind (fun k ↦ hgL k 4) hgmean
    (Matrix.of B)
  simp only [Matrix.of_apply] at hQ hQi
  set T : Ω → ℂ := fun ω ↦ (∑ k, ∑ l, g k ω * B k l * conj (g l ω)) -
    ∑ k, ((∫ ω, ‖g k ω‖ ^ 2 ∂P : ℝ) : ℂ) * B k k with hT
  have hT2 : ∫ ω, ‖T ω‖ ^ 2 ∂P ≤ 16 * t ^ 2 * v * D := by
    refine hQ.trans ?_
    have : 0 ≤ 4 * (4 * t ^ 2 * v) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hD this]
  -- the pointwise bound
  set Ltot : ℝ := ∑ k, L k with hLtot
  have hLtot0 : 0 ≤ Ltot := Finset.sum_nonneg fun k _ ↦ hL0 k
  have hn2m : ∑ k, ‖m k‖ ^ 2 ≤ Ltot := Finset.sum_le_sum fun k _ ↦ hm2 k
  have hT4 : ‖∑ k, (((∫ ω, ‖g k ω‖ ^ 2 ∂P : ℝ) : ℂ) - (v : ℂ)) * B k k‖ ≤ 2 * β * Ltot := by
    refine (norm_sum_le _ _).trans ?_
    rw [hLtot, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |(∫ ω, ‖g k ω‖ ^ 2 ∂P) - v| ≤ 2 * L k := by
      rw [hgsq k, abs_le]
      have := hvsplit k
      have := hm2 k
      have := hL0 k
      have : 0 ≤ ‖m k‖ ^ 2 := by positivity
      constructor <;> linarith
    calc |(∫ ω, ‖g k ω‖ ^ 2 ∂P) - v| * ‖B k k‖ ≤ 2 * L k * β :=
          mul_le_mul h1 (hdiag k) (norm_nonneg _) (by linarith [hL0 k])
      _ = 2 * β * L k := by ring
  have hpt : ∀ ω, ‖(∑ k, ∑ l, h k ω * B k l * conj (h l ω)) - ∑ k, (v : ℂ) * B k k‖ ≤
      β * t * (∑ k, ‖φ (h k ω)‖ ^ 2) + β * (t⁻¹ + 1) * (∑ k, ‖h k ω - φ (h k ω)‖ ^ 2) +
        β * t * (∑ k, ‖g k ω‖ ^ 2) + t⁻¹ / 2 * ‖T ω‖ ^ 2 +
        (β * (t⁻¹ + 1) * Ltot + t / 2 + 2 * β * Ltot) := by
    intro ω
    have h1 := norm_sum_sum_add_sub_le hβ ht hB (fun k ↦ φ (h k ω))
      (fun k ↦ h k ω - φ (h k ω))
    simp only [add_sub_cancel] at h1
    have h2 := norm_sum_sum_add_sub_le hβ ht hB (fun k ↦ g k ω) m
    have hgm : ∀ k, g k ω + m k = φ (h k ω) := fun k ↦ sub_add_cancel _ _
    simp only [hgm] at h2
    have h3 : ‖T ω‖ ≤ t / 2 + t⁻¹ / 2 * ‖T ω‖ ^ 2 := by
      have h := mul_nonneg (inv_nonneg.2 ht.le) (sq_nonneg (t - ‖T ω‖))
      have e2 : t⁻¹ * (t - ‖T ω‖) ^ 2 = t - 2 * ‖T ω‖ + t⁻¹ * ‖T ω‖ ^ 2 := by
        field_simp
        ring
      rw [e2] at h
      linarith
    have e : (∑ k, ∑ l, h k ω * B k l * conj (h l ω)) - ∑ k, (v : ℂ) * B k k =
        ((∑ k, ∑ l, h k ω * B k l * conj (h l ω)) -
          ∑ k, ∑ l, φ (h k ω) * B k l * conj (φ (h l ω))) +
        ((∑ k, ∑ l, φ (h k ω) * B k l * conj (φ (h l ω))) -
          ∑ k, ∑ l, g k ω * B k l * conj (g l ω)) + T ω +
        ∑ k, (((∫ ω, ‖g k ω‖ ^ 2 ∂P : ℝ) : ℂ) - (v : ℂ)) * B k k := by
      rw [hT]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e]
    have hn := norm_add₃_le
      (a := (∑ k, ∑ l, h k ω * B k l * conj (h l ω)) -
        ∑ k, ∑ l, φ (h k ω) * B k l * conj (φ (h l ω)))
      (b := (∑ k, ∑ l, φ (h k ω) * B k l * conj (φ (h l ω))) -
        ∑ k, ∑ l, g k ω * B k l * conj (g l ω)) (c := T ω)
    have hn' := norm_add_le
      (((∑ k, ∑ l, h k ω * B k l * conj (h l ω)) -
        ∑ k, ∑ l, φ (h k ω) * B k l * conj (φ (h l ω))) +
        ((∑ k, ∑ l, φ (h k ω) * B k l * conj (φ (h l ω))) -
          ∑ k, ∑ l, g k ω * B k l * conj (g l ω)) + T ω)
      (∑ k, (((∫ ω, ‖g k ω‖ ^ 2 ∂P : ℝ) : ℂ) - (v : ℂ)) * B k k)
    have h5 : β * ((t⁻¹ + 1) * ∑ k, ‖m k‖ ^ 2) ≤ β * ((t⁻¹ + 1) * Ltot) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hn2m (by positivity)) hβ
    nlinarith
  -- integrate
  have hi1 : Integrable (fun ω ↦ β * t * ∑ k, ‖φ (h k ω)‖ ^ 2) P :=
    (integrable_finsetSum _ fun k _ ↦ hg'2 k).const_mul _
  have hi2 : Integrable (fun ω ↦ β * (t⁻¹ + 1) * ∑ k, ‖h k ω - φ (h k ω)‖ ^ 2) P :=
    (integrable_finsetSum _ fun k _ ↦ hg''2 k).const_mul _
  have hi3 : Integrable (fun ω ↦ β * t * ∑ k, ‖g k ω‖ ^ 2) P :=
    (integrable_finsetSum _ fun k _ ↦ hg2 k).const_mul _
  have hi4 : Integrable (fun ω ↦ t⁻¹ / 2 * ‖T ω‖ ^ 2) P := hQi.const_mul _
  have hi5 : Integrable (fun _ : Ω ↦ β * (t⁻¹ + 1) * Ltot + t / 2 + 2 * β * Ltot) P :=
    integrable_const _
  have hi12 : Integrable (fun ω ↦ β * t * (∑ k, ‖φ (h k ω)‖ ^ 2) +
      β * (t⁻¹ + 1) * ∑ k, ‖h k ω - φ (h k ω)‖ ^ 2) P := hi1.add hi2
  have hi123 : Integrable (fun ω ↦ β * t * (∑ k, ‖φ (h k ω)‖ ^ 2) +
      β * (t⁻¹ + 1) * (∑ k, ‖h k ω - φ (h k ω)‖ ^ 2) + β * t * ∑ k, ‖g k ω‖ ^ 2) P :=
    hi12.add hi3
  have hi1234 : Integrable (fun ω ↦ β * t * (∑ k, ‖φ (h k ω)‖ ^ 2) +
      β * (t⁻¹ + 1) * (∑ k, ‖h k ω - φ (h k ω)‖ ^ 2) + β * t * (∑ k, ‖g k ω‖ ^ 2) +
      t⁻¹ / 2 * ‖T ω‖ ^ 2) P := hi123.add hi4
  have hiU : Integrable (fun ω ↦ β * t * (∑ k, ‖φ (h k ω)‖ ^ 2) +
      β * (t⁻¹ + 1) * (∑ k, ‖h k ω - φ (h k ω)‖ ^ 2) + β * t * (∑ k, ‖g k ω‖ ^ 2) +
      t⁻¹ / 2 * ‖T ω‖ ^ 2 + (β * (t⁻¹ + 1) * Ltot + t / 2 + 2 * β * Ltot)) P := hi1234.add hi5
  have hmeas : Measurable fun ω ↦
      ‖(∑ k, ∑ l, h k ω * B k l * conj (h l ω)) - ∑ k, (v : ℂ) * B k k‖ :=
    ((Finset.measurable_fun_sum _ fun k _ ↦ Finset.measurable_fun_sum _ fun l _ ↦
      ((hm k).mul measurable_const).mul (Complex.continuous_conj.measurable.comp (hm l))).sub
      measurable_const).norm
  refine ⟨hiU.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_), ?_⟩
  · rw [Real.norm_eq_abs, abs_norm]
    exact hpt ω
  have hI1 : ∫ ω, ∑ k, ‖φ (h k ω)‖ ^ 2 ∂P ≤ Fintype.card ι * v := by
    rw [integral_finsetSum _ fun k _ ↦ hg'2 k]
    calc ∑ k, ∫ ω, ‖φ (h k ω)‖ ^ 2 ∂P ≤ ∑ _k : ι, v :=
          Finset.sum_le_sum fun k _ ↦ by linarith [hvsplit k, hL0 k]
      _ = Fintype.card ι * v := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hI2 : ∫ ω, ∑ k, ‖h k ω - φ (h k ω)‖ ^ 2 ∂P = Ltot := by
    rw [integral_finsetSum _ fun k _ ↦ hg''2 k]
    exact Finset.sum_congr rfl fun k _ ↦ hLeq k
  have hI3 : ∫ ω, ∑ k, ‖g k ω‖ ^ 2 ∂P ≤ Fintype.card ι * v := by
    rw [integral_finsetSum _ fun k _ ↦ hg2 k]
    calc ∑ k, ∫ ω, ‖g k ω‖ ^ 2 ∂P ≤ ∑ _k : ι, v := Finset.sum_le_sum fun k _ ↦ hgv k
      _ = Fintype.card ι * v := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω ↦ norm_nonneg _) hiU
    (Filter.Eventually.of_forall hpt)).trans ?_
  rw [integral_add hi1234 hi5, integral_add hi123 hi4, integral_add hi12 hi3,
    integral_add hi1 hi2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul, hI2]
  have hβt : 0 ≤ β * t := by positivity
  have h1 := mul_le_mul_of_nonneg_left hI1 hβt
  have h3 := mul_le_mul_of_nonneg_left hI3 hβt
  have h4 := mul_le_mul_of_nonneg_left hT2 (by positivity : (0 : ℝ) ≤ t⁻¹ / 2)
  have e4 : t⁻¹ / 2 * (16 * t ^ 2 * v * D) = 8 * t * v * D := by
    field_simp
    ring
  have e5 : (2 / t + 4) * Ltot = 2 * t⁻¹ * Ltot + 4 * Ltot := by
    rw [div_eq_mul_inv]
    ring
  rw [e4] at h4
  rw [e5]
  nlinarith

/-- A quadratic form in square integrable random variables, minus a constant, is integrable on
a finite measure. Neither independence nor a bound on the matrix is needed. In particular the
quantity of `integral_norm_sum_mul_mul_conj_sub_le` is integrable. -/
theorem integrable_norm_sum_mul_mul_conj_sub [IsFiniteMeasure P] {h : ι → Ω → ℂ}
    (hL2 : ∀ k, MemLp (h k) 2 P) (B : ι → ι → ℂ) (c : ℂ) :
    Integrable (fun ω ↦ ‖(∑ k, ∑ l, h k ω * B k l * conj (h l ω)) - c‖) P := by
  have hterm : ∀ k l, Integrable (fun ω ↦ h k ω * B k l * conj (h l ω)) P := fun k l ↦ by
    have h1 : Integrable (fun ω ↦ h k ω * conj (h l ω)) P := (hL2 k).integrable_mul (hL2 l).star
    refine (h1.mul_const (B k l)).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    ring
  exact ((integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hterm k l).sub
    (integrable_const c)).norm

/-- **The quadratic form of a vector with independent centred entries, with second moments
only.** Let `h k` be independent centred random variables with `𝔼 |h k| ^ 2 = v`, and `B` a
matrix whose sesquilinear form is bounded by `β`, with diagonal entries at most `β` and
`∑ k l, |B k l| ^ 2 ≤ D`. Then for every level `t > 0`,

`𝔼 |∑ k l, h k * B k l * conj (h l) - v * ∑ k, B k k| ≤
  β * (2 * t * (card * v) + (2 / t + 4) * L) + t * (1 + 16 * v * D) / 2`,

where `L = ∑ k, 𝔼 [|h k| ^ 2 ; |h k| ≥ t]` is the contribution of the large values. This replaces
the fourth moments of `integral_norm_sq_sum_mul_mul_conj_sub_le` by a condition of Lindeberg
type. -/
theorem integral_norm_sum_mul_mul_conj_sub_le {h : ι → Ω → ℂ} (hind : iIndepFun h P)
    (hm : ∀ k, Measurable (h k)) (hL2 : ∀ k, MemLp (h k) 2 P)
    (hmean : ∀ k, ∫ ω, h k ω ∂P = 0) {v : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ k, ∫ ω, ‖h k ω‖ ^ 2 ∂P = v) (B : ι → ι → ℂ) {β D t : ℝ} (hβ : 0 ≤ β) (ht : 0 < t)
    (hB : ∀ a b : ι → ℂ, ‖∑ k, ∑ l, a k * B k l * conj (b l)‖ ≤
      β * (√(∑ k, ‖a k‖ ^ 2) * √(∑ l, ‖b l‖ ^ 2)))
    (hdiag : ∀ k, ‖B k k‖ ≤ β) (hD : ∑ k, ∑ l, ‖B k l‖ ^ 2 ≤ D) :
    ∫ ω, ‖(∑ k, ∑ l, h k ω * B k l * conj (h l ω)) - ∑ k, (v : ℂ) * B k k‖ ∂P ≤
      β * (2 * t * (Fintype.card ι * v) +
        (2 / t + 4) * ∑ k, ∫ ω in {ω | t ≤ ‖h k ω‖}, ‖h k ω‖ ^ 2 ∂P) +
      t * (1 + 16 * v * D) / 2 :=
  (integral_norm_sum_mul_mul_conj_sub_le_aux hind hm hL2 hmean hv0 hv B hβ ht hB hdiag hD).2

end ProbabilityTheory
