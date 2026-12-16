/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.Ensemble.IndependentEntries

/-!
# Random sign matrices

The Rademacher distribution gives mass `1 / 2` to each of `1` and `-1`. A Hermitian matrix whose
entries on and above the diagonal are independent Rademacher signs is the simplest Wigner matrix
that is not Gaussian, and every hypothesis on the entries used in this library holds for it:
it is centred with variance `1`, and bounded. It is the standing example against which the
predicates of the library are tested.

## Main definitions

* `ProbabilityTheory.rademacher 𝕜`: the Rademacher distribution, as a measure on `𝕜`.
* `ProbabilityTheory.rademacherEnsemble 𝕜 n`: the law of the Hermitian matrix with independent
  Rademacher entries on and above the diagonal.
* `ProbabilityTheory.complexRademacher`: the complex sign distribution, uniform on the four
  points `(±1 ± I) / √2`.
* `ProbabilityTheory.complexRademacherEnsemble n`: the law of the Hermitian matrix with
  independent complex signs above the diagonal and independent real signs on the diagonal. It is
  the standing example of a Wigner matrix that is complex Hermitian, not real symmetric, and not
  Gaussian.

## Main results

* `ProbabilityTheory.integral_rademacher`: `𝔼 f = (f 1 + f (-1)) / 2`.
* `ProbabilityTheory.rademacherEnsemble_map_apply`: every entry is a Rademacher sign.
* `ProbabilityTheory.isGeneralizedWigner_rademacherEnsemble`: it is a generalized Wigner matrix
  with constants `c = C = 1`, hence a Wigner matrix.
* `ProbabilityTheory.integral_norm_pow_rademacherEnsemble`: every absolute moment of every entry
  is `1`.
* `ProbabilityTheory.hasIndependentStandardizedEntries_independentEnsemble_rademacher`: the
  matrix with no symmetry and independent Rademacher entries has independent standardized
  entries.
* `ProbabilityTheory.integral_re_mul_sq_complexRademacher`: a complex sign has variance `1 / 2`
  in every direction.
* `ProbabilityTheory.isGeneralizedWigner_complexRademacherEnsemble`: the matrix of complex signs
  is a generalized Wigner matrix with constants `c = C = 1`, hence a Wigner matrix.
-/

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate ENNReal

namespace ProbabilityTheory

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The **Rademacher distribution**: mass `1 / 2` at each of `1` and `-1`. It is defined on `𝕜`,
the real or the complex numbers, so that it can be the law of an entry of a matrix over `𝕜`. -/
noncomputable def rademacher : Measure 𝕜 :=
  Measure.empirical ![(1 : 𝕜), -1]

instance : IsProbabilityMeasure (rademacher 𝕜) := by
  unfold rademacher
  infer_instance

variable {𝕜}

/-- Integrating against the Rademacher distribution is averaging the values at `1` and `-1`. -/
theorem integral_rademacher {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : 𝕜 → E) :
    ∫ x, f x ∂rademacher 𝕜 = (2 : ℝ)⁻¹ • (f 1 + f (-1)) := by
  rw [rademacher, Measure.integral_empirical]
  simp

/-- A property of `1` and of `-1` holds almost surely for the Rademacher distribution. -/
theorem ae_rademacher {p : 𝕜 → Prop} (h1 : p 1) (h2 : p (-1)) : ∀ᵐ x ∂rademacher 𝕜, p x :=
  Measure.ae_empirical_of_forall _ fun i ↦ by fin_cases i <;> simpa

theorem memLp_rademacher {E : Type*} [NormedAddCommGroup E] (f : 𝕜 → E) (p : ℝ≥0∞) :
    MemLp f p (rademacher 𝕜) :=
  Measure.memLp_empirical _ f p

/-- The Rademacher distribution is centred. -/
theorem integral_id_rademacher : ∫ x, x ∂rademacher 𝕜 = 0 := by
  rw [integral_rademacher]
  simp

/-- Every absolute moment of the Rademacher distribution is `1`. -/
theorem integral_norm_pow_rademacher (p : ℕ) : ∫ x, ‖x‖ ^ p ∂rademacher 𝕜 = 1 := by
  rw [integral_rademacher]
  simp
  norm_num

theorem integral_re_sq_rademacher : ∫ x, RCLike.re x ^ 2 ∂rademacher 𝕜 = 1 := by
  rw [integral_rademacher]
  simp
  norm_num

/-- The Rademacher distribution is invariant under conjugation. -/
theorem rademacher_map_conj : (rademacher 𝕜).map (fun x ↦ conj x) = rademacher 𝕜 := by
  rw [rademacher, Measure.empirical_map _ RCLike.continuous_conj.measurable]
  congr 1
  funext i
  fin_cases i <;> simp

/-- The Rademacher distribution is carried by the real axis. -/
theorem rademacher_map_re : (rademacher 𝕜).map (fun x ↦ (RCLike.re x : 𝕜)) = rademacher 𝕜 := by
  have hre : Measurable fun x : 𝕜 ↦ (RCLike.re x : 𝕜) :=
    RCLike.measurable_ofReal.comp RCLike.measurable_re
  rw [rademacher, Measure.empirical_map _ hre]
  congr 1
  funext i
  fin_cases i <;> simp

/-! ### The Hermitian matrix of random signs -/

section Hermitian

variable (𝕜) (n : Type*) [Fintype n] [LinearOrder n]

/-- The law of the Hermitian random matrix whose entries on and above the diagonal are
independent Rademacher signs. -/
noncomputable def rademacherEnsemble : Measure (Matrix n n 𝕜) :=
  hermitianEnsemble fun _ ↦ rademacher 𝕜

instance : IsProbabilityMeasure (rademacherEnsemble 𝕜 n) := by
  unfold rademacherEnsemble
  infer_instance

variable {𝕜 n}

/-- Every entry of the matrix of random signs is a Rademacher sign. -/
theorem rademacherEnsemble_map_apply (i j : n) :
    (rademacherEnsemble 𝕜 n).map (fun A ↦ A i j) = rademacher 𝕜 := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [rademacherEnsemble, hermitianEnsemble_map_apply_of_lt h]
  · rw [rademacherEnsemble, hermitianEnsemble_map_apply_self, rademacher_map_re]
  · rw [rademacherEnsemble, hermitianEnsemble_map_apply_of_gt h, rademacher_map_conj]

/-- Every entry of the matrix of random signs has variance `1`. -/
theorem hasVarianceProfile_rademacherEnsemble :
    HasVarianceProfile (Matrix.of fun _ _ : n ↦ (1 : ℝ)) (rademacherEnsemble 𝕜 n) := by
  have h := hasVarianceProfile_hermitianEnsemble
    (ν := fun _ : {p : n × n // p.1 ≤ p.2} ↦ rademacher 𝕜)
    (fun _ ↦ memLp_rademacher _ _) (fun _ ↦ integral_id_rademacher)
  rw [rademacherEnsemble]
  convert h using 1
  ext i j
  by_cases hij : i = j
  · simp [hij, integral_re_sq_rademacher]
  · simp [hij, integral_norm_pow_rademacher]

/-- The matrix of random signs is a generalized Wigner matrix with constants `c = C = 1`. -/
theorem isGeneralizedWigner_rademacherEnsemble :
    IsGeneralizedWigner 1 1 (rademacherEnsemble 𝕜 n) :=
  isGeneralizedWigner_one_one_iff.2 ⟨_, hasVarianceProfile_rademacherEnsemble, fun _ _ ↦ rfl⟩

/-- The matrix of random signs is a Wigner matrix. -/
theorem isWigner_rademacherEnsemble : IsWigner (rademacherEnsemble 𝕜 n) :=
  isGeneralizedWigner_rademacherEnsemble.isWigner

/-- Every entry of the matrix of random signs is in every `L^p`. -/
theorem memLp_apply_rademacherEnsemble (i j : n) (p : ℝ≥0∞) :
    MemLp (fun A : Matrix n n 𝕜 ↦ A i j) p (rademacherEnsemble 𝕜 n) := by
  have h : MemLp id p ((rademacherEnsemble 𝕜 n).map fun A ↦ A i j) := by
    rw [rademacherEnsemble_map_apply]
    exact memLp_rademacher _ _
  exact (memLp_map_measure_iff aestronglyMeasurable_id
    Matrix.measurable_apply.aemeasurable).1 h

/-- Every absolute moment of every entry of the matrix of random signs is `1`. -/
theorem integral_norm_pow_rademacherEnsemble (i j : n) (p : ℕ) :
    ∫ A, ‖A i j‖ ^ p ∂rademacherEnsemble 𝕜 n = 1 := by
  have h := integral_map (μ := rademacherEnsemble 𝕜 n)
    (φ := fun A : Matrix n n 𝕜 ↦ A i j) Matrix.measurable_apply.aemeasurable
    (f := fun x : 𝕜 ↦ ‖x‖ ^ p) (measurable_norm.pow_const p).aestronglyMeasurable
  rw [← h, rademacherEnsemble_map_apply, integral_norm_pow_rademacher]

/-- Every entry of the matrix of random signs has absolute value `1`, almost surely. -/
theorem ae_norm_apply_rademacherEnsemble (i j : n) :
    ∀ᵐ A ∂rademacherEnsemble 𝕜 n, ‖A i j‖ = 1 := by
  have h : ∀ᵐ x ∂(rademacherEnsemble 𝕜 n).map (fun A ↦ A i j), ‖x‖ = 1 := by
    rw [rademacherEnsemble_map_apply]
    exact ae_rademacher (by simp) (by simp)
  exact ae_of_ae_map Matrix.measurable_apply.aemeasurable h

end Hermitian

/-! ### The matrix of random signs with no symmetry -/

/-- The random matrix with independent Rademacher entries and no symmetry has independent
entries in the sense of `HasIndependentStandardizedEntries`. -/
theorem hasIndependentStandardizedEntries_independentEnsemble_rademacher {m n : Type*} [Fintype m]
    [Fintype n] :
    HasIndependentStandardizedEntries (independentEnsemble fun _ : m × n ↦ rademacher 𝕜) :=
  hasIndependentStandardizedEntries_independentEnsemble (fun _ ↦ memLp_rademacher _ _)
    (fun _ ↦ integral_id_rademacher) fun _ ↦ integral_norm_pow_rademacher 2

/-! ### Complex signs -/

/-- The **complex sign distribution**: mass `1 / 4` at each of the four points `(ε + δ I) / √2`
with `ε` and `δ` signs. Its real and imaginary parts are independent, centred, of variance
`1 / 2`, so that it is centred with `𝔼 |x| ^ 2 = 1` and `𝔼 x ^ 2 = 0`, as the entries of the GUE
above the diagonal. -/
noncomputable def complexRademacher : Measure ℂ :=
  Measure.empirical ![(1 + Complex.I) / (√2 : ℝ), (1 - Complex.I) / (√2 : ℝ),
    (-1 + Complex.I) / (√2 : ℝ), (-1 - Complex.I) / (√2 : ℝ)]

instance : IsProbabilityMeasure complexRademacher := by
  unfold complexRademacher
  infer_instance

/-- Integrating against the complex sign distribution is averaging over its four points. -/
theorem integral_complexRademacher {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℂ → E) :
    ∫ x, f x ∂complexRademacher = (4 : ℝ)⁻¹ • (f ((1 + Complex.I) / (√2 : ℝ)) +
      f ((1 - Complex.I) / (√2 : ℝ)) + f ((-1 + Complex.I) / (√2 : ℝ)) +
      f ((-1 - Complex.I) / (√2 : ℝ))) := by
  rw [complexRademacher, Measure.integral_empirical]
  simp [Fin.sum_univ_four]

/-- A property of the four points holds almost surely for the complex sign distribution. -/
theorem ae_complexRademacher {p : ℂ → Prop} (h1 : p ((1 + Complex.I) / (√2 : ℝ)))
    (h2 : p ((1 - Complex.I) / (√2 : ℝ))) (h3 : p ((-1 + Complex.I) / (√2 : ℝ)))
    (h4 : p ((-1 - Complex.I) / (√2 : ℝ))) : ∀ᵐ x ∂complexRademacher, p x :=
  Measure.ae_empirical_of_forall _ fun i ↦ by fin_cases i <;> simpa

theorem memLp_complexRademacher {E : Type*} [NormedAddCommGroup E] (f : ℂ → E) (p : ℝ≥0∞) :
    MemLp f p complexRademacher :=
  Measure.memLp_empirical _ f p

/-- The complex sign distribution is centred. -/
theorem integral_id_complexRademacher : ∫ x, x ∂complexRademacher = 0 := by
  rw [integral_complexRademacher, ← add_div, ← add_div, ← add_div]
  simp

theorem norm_add_mul_I_div_sqrt_two {a b : ℝ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    ‖((a : ℂ) + b * Complex.I) / (√2 : ℝ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, Complex.norm_add_mul_I, ha, hb, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg 2), one_add_one_eq_two]
  exact div_self (by positivity)

/-- The complex sign distribution is carried by the unit circle. -/
theorem ae_norm_complexRademacher : ∀ᵐ x ∂complexRademacher, ‖x‖ = 1 := by
  refine ae_complexRademacher ?_ ?_ ?_ ?_
  · simpa using norm_add_mul_I_div_sqrt_two (a := 1) (b := 1) (by norm_num) (by norm_num)
  · simpa [sub_eq_add_neg] using
      norm_add_mul_I_div_sqrt_two (a := 1) (b := -1) (by norm_num) (by norm_num)
  · simpa using norm_add_mul_I_div_sqrt_two (a := -1) (b := 1) (by norm_num) (by norm_num)
  · simpa [sub_eq_add_neg] using
      norm_add_mul_I_div_sqrt_two (a := -1) (b := -1) (by norm_num) (by norm_num)

/-- Every absolute moment of the complex sign distribution is `1`. -/
theorem integral_norm_pow_complexRademacher (p : ℕ) : ∫ x, ‖x‖ ^ p ∂complexRademacher = 1 := by
  have h : (fun x : ℂ ↦ ‖x‖ ^ p) =ᵐ[complexRademacher] fun _ ↦ 1 := by
    filter_upwards [ae_norm_complexRademacher] with x hx
    rw [hx, one_pow]
  rw [integral_congr_ae h]
  simp

/-- The complex sign distribution has variance `1 / 2` in every direction: `𝔼 (re (w x)) ^ 2` is
`1 / 2` for every `w` of absolute value `1`. -/
theorem integral_re_mul_sq_complexRademacher {w : ℂ} (hw : ‖w‖ = 1) :
    ∫ x, (w * x).re ^ 2 ∂complexRademacher = 1 / 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at this
    nlinarith
  have hre : ∀ a b : ℝ, (w * (((a : ℂ) + b * Complex.I) / (√2 : ℝ))).re ^ 2 =
      (w.re * a - w.im * b) ^ 2 / 2 := fun a b ↦ by
    rw [← mul_div_assoc, Complex.div_ofReal_re, div_pow, h2]
    simp
  have e1 := hre 1 1
  have e2 := hre 1 (-1)
  have e3 := hre (-1) 1
  have e4 := hre (-1) (-1)
  simp only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_mul, ← sub_eq_add_neg]
    at e1 e2 e3 e4
  rw [integral_complexRademacher, e1, e2, e3, e4, smul_eq_mul]
  nlinarith

/-- The complex sign distribution is invariant under conjugation. -/
theorem complexRademacher_map_conj :
    complexRademacher.map (fun x ↦ conj x) = complexRademacher := by
  rw [complexRademacher, Measure.empirical_map _ Complex.continuous_conj.measurable]
  have h := Measure.empirical_comp_equiv ![(1 + Complex.I) / (√2 : ℝ),
    (1 - Complex.I) / (√2 : ℝ), (-1 + Complex.I) / (√2 : ℝ), (-1 - Complex.I) / (√2 : ℝ)]
    ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 2 3))
  rw [← h]
  congr 1
  funext i
  fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne, map_div₀, sub_eq_add_neg]

/-! ### The Hermitian matrix of complex signs -/

section ComplexSigns

variable (n : Type*) [Fintype n] [LinearOrder n]

/-- The law of the Hermitian random matrix whose entries above the diagonal are independent
complex signs `(ε + δ I) / √2` and whose diagonal entries are independent real signs. It is a
Wigner matrix which is complex Hermitian and not real symmetric, and not Gaussian. -/
noncomputable def complexRademacherEnsemble : Measure (Matrix n n ℂ) :=
  hermitianEnsemble fun p ↦ if p.1.1 < p.1.2 then complexRademacher else rademacher ℂ

variable {n}

instance : IsProbabilityMeasure (complexRademacherEnsemble n) := by
  unfold complexRademacherEnsemble
  infer_instance

/-- The entries of the matrix of complex signs off the diagonal are complex signs. -/
theorem complexRademacherEnsemble_map_apply_of_ne {i j : n} (hij : i ≠ j) :
    (complexRademacherEnsemble n).map (fun A ↦ A i j) = complexRademacher := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [complexRademacherEnsemble, hermitianEnsemble_map_apply_of_lt h]
    simp only [h, ↓reduceIte]
  · rw [complexRademacherEnsemble, hermitianEnsemble_map_apply_of_gt h]
    simp only [h, ↓reduceIte]
    exact complexRademacher_map_conj

/-- The diagonal entries of the matrix of complex signs are real signs. -/
theorem complexRademacherEnsemble_map_apply_self (i : n) :
    (complexRademacherEnsemble n).map (fun A ↦ A i i) = rademacher ℂ := by
  rw [complexRademacherEnsemble, hermitianEnsemble_map_apply_self]
  simp only [lt_self_iff_false, ↓reduceIte]
  exact rademacher_map_re

/-- Every entry of the matrix of complex signs has absolute value `1`, almost surely. -/
theorem ae_norm_apply_complexRademacherEnsemble (i j : n) :
    ∀ᵐ A ∂complexRademacherEnsemble n, ‖A i j‖ = 1 := by
  have h : ∀ᵐ x ∂(complexRademacherEnsemble n).map (fun A ↦ A i j), ‖x‖ = 1 := by
    rcases eq_or_ne i j with rfl | hij
    · rw [complexRademacherEnsemble_map_apply_self]
      exact ae_rademacher (by simp) (by simp)
    · rw [complexRademacherEnsemble_map_apply_of_ne hij]
      exact ae_norm_complexRademacher
  exact ae_of_ae_map Matrix.measurable_apply.aemeasurable h

/-- Every entry of the matrix of complex signs has variance `1`. -/
theorem hasVarianceProfile_complexRademacherEnsemble :
    HasVarianceProfile (Matrix.of fun _ _ : n ↦ (1 : ℝ)) (complexRademacherEnsemble n) := by
  have h := hasVarianceProfile_hermitianEnsemble
    (ν := fun p : {p : n × n // p.1 ≤ p.2} ↦
      if p.1.1 < p.1.2 then complexRademacher else rademacher ℂ)
    (fun p ↦ by split_ifs <;> [exact memLp_complexRademacher _ _; exact memLp_rademacher _ _])
    (fun p ↦ by
      split_ifs <;> [exact integral_id_complexRademacher; exact integral_id_rademacher])
  rw [complexRademacherEnsemble]
  convert h using 1
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp only [Matrix.of_apply, ↓reduceIte, lt_self_iff_false]
    exact (integral_re_sq_rademacher (𝕜 := ℂ)).symm
  · simp only [Matrix.of_apply, hij, ↓reduceIte, min_lt_max.2 hij]
    exact (integral_norm_pow_complexRademacher 2).symm

/-- The matrix of complex signs is a generalized Wigner matrix with constants `c = C = 1`. -/
theorem isGeneralizedWigner_complexRademacherEnsemble :
    IsGeneralizedWigner 1 1 (complexRademacherEnsemble n) :=
  isGeneralizedWigner_one_one_iff.2 ⟨_, hasVarianceProfile_complexRademacherEnsemble,
    fun _ _ ↦ rfl⟩

/-- The matrix of complex signs is a Wigner matrix. -/
theorem isWigner_complexRademacherEnsemble : IsWigner (complexRademacherEnsemble n) :=
  isGeneralizedWigner_complexRademacherEnsemble.isWigner

end ComplexSigns

end ProbabilityTheory
