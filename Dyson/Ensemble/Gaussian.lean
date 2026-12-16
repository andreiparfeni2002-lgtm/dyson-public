/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.Ensemble.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The Gaussian orthogonal and unitary ensembles

The Gaussian orthogonal ensemble (GOE) is the law of the real symmetric random matrix whose
entries on and above the diagonal are independent centred Gaussians, of variance `1` off the
diagonal and `2` on it. The Gaussian unitary ensemble (GUE) is the law of the complex Hermitian
random matrix whose entries on and above the diagonal are independent, standard complex Gaussian
off the diagonal and standard real Gaussian on it.

## Main definitions

* `ProbabilityTheory.stdComplexGaussian`: the standard complex Gaussian, with `𝔼 ‖z‖ ^ 2 = 1`.
* `ProbabilityTheory.gaussianOrthogonalEnsemble n`: the GOE, a measure on `Matrix n n ℝ`.
* `ProbabilityTheory.gaussianUnitaryEnsemble n`: the GUE, a measure on `Matrix n n ℂ`.

## Main results

* `ProbabilityTheory.isWigner_gaussianOrthogonalEnsemble`,
  `ProbabilityTheory.isWigner_gaussianUnitaryEnsemble`: both are Wigner matrices.
* `ProbabilityTheory.isGeneralizedWigner_gaussianUnitaryEnsemble`: the GUE is a generalized
  Wigner matrix with constants `c = C = 1`.
* `ProbabilityTheory.exists_hasVarianceProfile`: every symmetric matrix with nonnegative entries
  is the variance profile of some law.
* `ProbabilityTheory.matrixCharFun_gaussianOrthogonalEnsemble`,
  `ProbabilityTheory.matrixCharFun_gaussianUnitaryEnsemble`: the characteristic functions,
  `𝔼 exp (i re (tr (Bᴴ A))) = exp (-‖B + Bᴴ‖ ^ 2 / (4 β))` with the Hilbert–Schmidt norm, `β = 1`
  for the GOE and `β = 2` for the GUE.
* `ProbabilityTheory.gaussianOrthogonalEnsemble_map_conj`,
  `ProbabilityTheory.gaussianUnitaryEnsemble_map_conj`: invariance under conjugation by
  orthogonal, respectively unitary, matrices.
* `ProbabilityTheory.stdComplexGaussian_map_mul`: the standard complex Gaussian is invariant
  under rotations.

## The proof of invariance

The entries on and above the diagonal are independent, so the characteristic function of either
ensemble (`ProbabilityTheory.matrixCharFun`) is a product over them, and each factor is the
characteristic function of a Gaussian. The exponents add up to a multiple of the squared
Hilbert–Schmidt norm of `B + Bᴴ`, which conjugation by a unitary matrix does not change. A finite
measure on matrices is determined by its characteristic function.

## Conventions

The normalization is that of Anderson–Guionnet–Zeitouni, Section 2.5: the entries off the
diagonal have variance `1`, and the densities are proportional to `exp (-β / 4 * tr (A ^ 2))` with
`β = 1` for the GOE and `β = 2` for the GUE. The eigenvalues of a matrix of size `N` are then of
order `√N`.

The GOE is *not* a generalized Wigner matrix in the sense of
`ProbabilityTheory.IsGeneralizedWigner`: its diagonal entries have variance `2`, so the rows of
its variance profile sum to `N + 1` and not to `N`.

The definitions name the upper triangle through a linear order on the index type. The ensembles
do not depend on it; this follows from invariance under conjugation by permutation matrices.

## References

* Anderson, Guionnet, Zeitouni, *An introduction to random matrices*, Section 2.5.1.
* Mehta, *Random matrices*, 2nd ed., Chapters 2 and 3, for the matrix and eigenvalue densities.
-/

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate NNReal ENNReal Matrix

namespace ProbabilityTheory

/-! ### Real Gaussians -/

theorem integral_sq_gaussianReal_zero (v : ℝ≥0) : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
  rw [← variance_of_integral_eq_zero aemeasurable_id' integral_id_gaussianReal,
    variance_fun_id_gaussianReal]

section ofReal

variable {𝕜 : Type*} [RCLike 𝕜] (v : ℝ≥0)

theorem memLp_two_id_map_ofReal_gaussianReal :
    MemLp id 2 ((gaussianReal 0 v).map (RCLike.ofReal : ℝ → 𝕜)) :=
  (memLp_map_measure_iff aestronglyMeasurable_id RCLike.measurable_ofReal.aemeasurable).2
    ((memLp_id_gaussianReal' 2 (by simp)).ofReal)

theorem integral_id_map_ofReal_gaussianReal :
    ∫ z, z ∂(gaussianReal 0 v).map (RCLike.ofReal : ℝ → 𝕜) = 0 := by
  have h := integral_map (μ := gaussianReal 0 v) (φ := (RCLike.ofReal : ℝ → 𝕜))
    RCLike.measurable_ofReal.aemeasurable (f := fun z ↦ z) aestronglyMeasurable_id
  rw [h, integral_ofReal, integral_id_gaussianReal, RCLike.ofReal_zero]

theorem integral_norm_sq_map_ofReal_gaussianReal :
    ∫ z, ‖z‖ ^ 2 ∂(gaussianReal 0 v).map (RCLike.ofReal : ℝ → 𝕜) = v := by
  rw [integral_map RCLike.measurable_ofReal.aemeasurable
    (measurable_norm.pow_const 2).aestronglyMeasurable]
  simpa [sq_abs] using integral_sq_gaussianReal_zero v

theorem integral_re_sq_map_ofReal_gaussianReal :
    ∫ z, RCLike.re z ^ 2 ∂(gaussianReal 0 v).map (RCLike.ofReal : ℝ → 𝕜) = v := by
  rw [integral_map RCLike.measurable_ofReal.aemeasurable
    (RCLike.measurable_re.pow_const 2).aestronglyMeasurable]
  simpa using integral_sq_gaussianReal_zero v

end ofReal

/-! ### The standard complex Gaussian -/

/-- The **standard complex Gaussian**: the law of `x + y * I` with `x` and `y` independent
centred real Gaussians of variance `1 / 2`. It is normalized by `𝔼 ‖z‖ ^ 2 = 1`.

This is not mathlib's `stdGaussian ℂ`, whose real and imaginary parts have variance `1`. -/
noncomputable def stdComplexGaussian : Measure ℂ :=
  ((gaussianReal 0 2⁻¹).prod (gaussianReal 0 2⁻¹)).map fun p ↦ (p.1 : ℂ) + p.2 * Complex.I

instance : IsProbabilityMeasure stdComplexGaussian := by
  unfold stdComplexGaussian
  infer_instance

theorem measurable_ofReal_add_ofReal_mul_I :
    Measurable fun p : ℝ × ℝ ↦ (p.1 : ℂ) + p.2 * Complex.I := by
  fun_prop

theorem memLp_two_id_stdComplexGaussian : MemLp id 2 stdComplexGaussian := by
  refine (memLp_map_measure_iff aestronglyMeasurable_id
    measurable_ofReal_add_ofReal_mul_I.aemeasurable).2 ?_
  have hg : MemLp (fun x : ℝ ↦ (x : ℂ)) 2 (gaussianReal 0 2⁻¹) :=
    (memLp_id_gaussianReal' 2 (by simp)).ofReal
  exact (hg.comp_fst _).add ((hg.comp_snd _).mul_const Complex.I)

/-- The standard complex Gaussian has moments of every order. -/
theorem memLp_id_stdComplexGaussian (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp id p stdComplexGaussian := by
  refine (memLp_map_measure_iff aestronglyMeasurable_id
    measurable_ofReal_add_ofReal_mul_I.aemeasurable).2 ?_
  have hg : MemLp (fun x : ℝ ↦ (x : ℂ)) p (gaussianReal 0 2⁻¹) :=
    (memLp_id_gaussianReal' p hp).ofReal
  exact (hg.comp_fst _).add ((hg.comp_snd _).mul_const Complex.I)

theorem integral_id_stdComplexGaussian : ∫ z, z ∂stdComplexGaussian = 0 := by
  have hg : Integrable (fun x : ℝ ↦ (x : ℂ)) (gaussianReal 0 2⁻¹) :=
    ((memLp_id_gaussianReal' 2 (by simp)).ofReal).integrable one_le_two
  have h0 : ∫ x : ℝ, (x : ℂ) ∂gaussianReal 0 2⁻¹ = 0 :=
    (integral_ofReal (𝕜 := ℂ) (f := fun x : ℝ ↦ x)).trans (by rw [integral_id_gaussianReal]; simp)
  have h := integral_map (μ := (gaussianReal 0 2⁻¹).prod (gaussianReal 0 2⁻¹))
    measurable_ofReal_add_ofReal_mul_I.aemeasurable (f := fun z ↦ z) aestronglyMeasurable_id
  rw [stdComplexGaussian, h, integral_add (hg.comp_fst _) ((hg.comp_snd _).mul_const _),
    integral_mul_const, integral_fun_fst (f := fun x : ℝ ↦ (x : ℂ)),
    integral_fun_snd (f := fun x : ℝ ↦ (x : ℂ)), h0]
  simp

theorem integral_norm_sq_stdComplexGaussian : ∫ z, ‖z‖ ^ 2 ∂stdComplexGaussian = 1 := by
  have hg : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 2⁻¹) :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  have h := integral_map (μ := (gaussianReal 0 2⁻¹).prod (gaussianReal 0 2⁻¹))
    measurable_ofReal_add_ofReal_mul_I.aemeasurable (f := fun z : ℂ ↦ ‖z‖ ^ 2)
    (measurable_norm.pow_const 2).aestronglyMeasurable
  rw [stdComplexGaussian, h]
  simp_rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  rw [integral_add (hg.comp_fst _) (hg.comp_snd _), integral_fun_fst (f := fun x : ℝ ↦ x ^ 2),
    integral_fun_snd (f := fun x : ℝ ↦ x ^ 2), integral_sq_gaussianReal_zero]
  norm_num

/-- The standard complex Gaussian has no preferred direction to second order: `𝔼 z ^ 2 = 0`. -/
theorem integral_sq_stdComplexGaussian : ∫ z, z ^ 2 ∂stdComplexGaussian = 0 := by
  have hm : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 2⁻¹) := memLp_id_gaussianReal' 2 (by simp)
  have hg : Integrable (fun x : ℝ ↦ (x : ℂ)) (gaussianReal 0 2⁻¹) :=
    (hm.ofReal).integrable one_le_two
  have hsq : Integrable (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ)) (gaussianReal 0 2⁻¹) :=
    hm.integrable_sq.ofReal
  have h0 : ∫ x : ℝ, (x : ℂ) ∂gaussianReal 0 2⁻¹ = 0 :=
    (integral_ofReal (𝕜 := ℂ) (f := fun x : ℝ ↦ x)).trans (by rw [integral_id_gaussianReal]; simp)
  have h := integral_map (μ := (gaussianReal 0 2⁻¹).prod (gaussianReal 0 2⁻¹))
    measurable_ofReal_add_ofReal_mul_I.aemeasurable (f := fun z : ℂ ↦ z ^ 2)
    (measurable_id.pow_const 2).aestronglyMeasurable
  have hexp : ∀ p : ℝ × ℝ, ((p.1 : ℂ) + p.2 * Complex.I) ^ 2 =
      (((p.1 ^ 2 : ℝ) : ℂ) - ((p.2 ^ 2 : ℝ) : ℂ)) + 2 * Complex.I * ((p.1 : ℂ) * (p.2 : ℂ)) :=
    fun p ↦ by
      push_cast
      linear_combination (p.2 : ℂ) ^ 2 * Complex.I_sq
  have hprod : Integrable (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * (p.2 : ℂ))
      ((gaussianReal 0 2⁻¹).prod (gaussianReal 0 2⁻¹)) := hg.mul_prod hg
  rw [stdComplexGaussian, h]
  simp_rw [hexp]
  have hsub : Integrable (fun p : ℝ × ℝ ↦ ((p.1 ^ 2 : ℝ) : ℂ) - ((p.2 ^ 2 : ℝ) : ℂ))
      ((gaussianReal 0 2⁻¹).prod (gaussianReal 0 2⁻¹)) := (hsq.comp_fst _).sub (hsq.comp_snd _)
  have hmul : Integrable (fun p : ℝ × ℝ ↦ 2 * Complex.I * ((p.1 : ℂ) * (p.2 : ℂ)))
      ((gaussianReal 0 2⁻¹).prod (gaussianReal 0 2⁻¹)) := hprod.const_mul _
  rw [integral_add hsub hmul,
    integral_sub (hsq.comp_fst _) (hsq.comp_snd _), integral_const_mul,
    integral_prod_mul (f := fun x : ℝ ↦ (x : ℂ)) (g := fun x : ℝ ↦ (x : ℂ)), h0,
    integral_fun_fst (f := fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ)),
    integral_fun_snd (f := fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ))]
  simp

/-- The real part of a standard complex Gaussian in any direction has variance `1 / 2`. -/
theorem integral_re_mul_sq_stdComplexGaussian {w : ℂ} (hw : ‖w‖ = 1) :
    ∫ z, (w * z).re ^ 2 ∂stdComplexGaussian = 1 / 2 := by
  have hre : ∀ u : ℂ, u.re ^ 2 = (‖u‖ ^ 2 + (u ^ 2).re) / 2 := fun u ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply, sq u, Complex.mul_re]
    ring
  have key : ∀ z : ℂ, (w * z).re ^ 2 = (‖z‖ ^ 2 + (w ^ 2 * z ^ 2).re) / 2 := fun z ↦ by
    rw [hre, norm_mul, hw, one_mul, mul_pow]
  have hL2 := memLp_two_id_stdComplexGaussian
  have hi1 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) stdComplexGaussian :=
    hL2.integrable_norm_pow (by norm_num)
  have hz2 : Integrable (fun z : ℂ ↦ z ^ 2) stdComplexGaussian :=
    (hL2.integrable_mul hL2).congr (ae_of_all _ fun z ↦ (sq z).symm)
  have hi2 : Integrable (fun z : ℂ ↦ w ^ 2 * z ^ 2) stdComplexGaussian := hz2.const_mul _
  have h0 : ∫ z, (w ^ 2 * z ^ 2).re ∂stdComplexGaussian = 0 := by
    have h := integral_re hi2
    simp only [RCLike.re_to_complex] at h
    rw [h, integral_const_mul, integral_sq_stdComplexGaussian]
    simp
  simp_rw [key]
  have hi3 : Integrable (fun z : ℂ ↦ (w ^ 2 * z ^ 2).re) stdComplexGaussian := hi2.re
  rw [integral_div, integral_add hi1 hi3, integral_norm_sq_stdComplexGaussian, h0]
  norm_num

/-! ### Characteristic functions of the entries -/

/-- The integrand of the characteristic function of a law on `ℝ` or `ℂ` is measurable. -/
theorem measurable_exp_re_conj_mul {𝕜 : Type*} [RCLike 𝕜] (s : 𝕜) :
    Measurable fun z : 𝕜 ↦ Complex.exp ((RCLike.re (conj s * z) : ℝ) * Complex.I) :=
  Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
    (RCLike.measurable_re.comp (measurable_const.mul measurable_id))).mul_const _)

/-- The characteristic function of a centred real Gaussian. -/
theorem integral_exp_mul_gaussianReal (v : ℝ≥0) (s : ℝ) :
    ∫ x, Complex.exp (((s * x : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 v =
      Complex.exp (-((v * s ^ 2 / 2 : ℝ) : ℂ)) := by
  have h := charFun_gaussianReal (μ := 0) (v := v) s
  rw [charFun_apply_real] at h
  push_cast
  rw [h]
  congr 1
  simp

/-- The characteristic function of a centred real Gaussian, seen in `ℂ`. -/
theorem integral_exp_re_conj_mul_map_ofReal_gaussianReal (v : ℝ≥0) (s : ℂ) :
    ∫ z, Complex.exp ((RCLike.re (conj s * z) : ℝ) * Complex.I)
        ∂(gaussianReal 0 v).map Complex.ofReal =
      Complex.exp (-((v * s.re ^ 2 / 2 : ℝ) : ℂ)) := by
  rw [integral_map Complex.measurable_ofReal.aemeasurable
    (measurable_exp_re_conj_mul s).aestronglyMeasurable]
  have h : ∀ x : ℝ, RCLike.re (conj s * (x : ℂ)) = s.re * x := fun x ↦ by simp
  simp_rw [h]
  exact integral_exp_mul_gaussianReal v s.re

/-- **The characteristic function of the standard complex Gaussian** is `exp (-|s| ^ 2 / 4)`. -/
theorem integral_exp_re_conj_mul_stdComplexGaussian (s : ℂ) :
    ∫ z, Complex.exp ((RCLike.re (conj s * z) : ℝ) * Complex.I) ∂stdComplexGaussian =
      Complex.exp (-((‖s‖ ^ 2 / 4 : ℝ) : ℂ)) := by
  rw [stdComplexGaussian, integral_map measurable_ofReal_add_ofReal_mul_I.aemeasurable
    (measurable_exp_re_conj_mul s).aestronglyMeasurable]
  have h : ∀ p : ℝ × ℝ,
      Complex.exp ((RCLike.re (conj s * ((p.1 : ℂ) + p.2 * Complex.I)) : ℝ) * Complex.I) =
        Complex.exp (((s.re * p.1 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((s.im * p.2 : ℝ) : ℂ) * Complex.I) := by
    intro p
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    congr 3
    simp
  simp_rw [h]
  rw [integral_prod_mul (fun x : ℝ ↦ Complex.exp (((s.re * x : ℝ) : ℂ) * Complex.I))
    (fun y : ℝ ↦ Complex.exp (((s.im * y : ℝ) : ℂ) * Complex.I)),
    integral_exp_mul_gaussianReal, integral_exp_mul_gaussianReal, ← Complex.exp_add]
  congr 1
  rw [Complex.sq_norm, Complex.normSq_apply]
  push_cast
  ring

/-- The standard complex Gaussian is invariant under rotations. -/
theorem stdComplexGaussian_map_mul {c : ℂ} (hc : ‖c‖ = 1) :
    stdComplexGaussian.map (c * ·) = stdComplexGaussian := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hm : Measurable fun z : ℂ ↦ c * z := measurable_const_mul c
  rw [charFun_apply, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  have h1 : ∀ z : ℂ, inner ℝ (c * z) t = RCLike.re (conj (conj c * t) * z) := fun z ↦ by
    simp only [Complex.inner, RCLike.re_to_complex, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have h2 : ∀ z : ℂ, inner ℝ z t = RCLike.re (conj t * z) := fun z ↦ by
    simp only [Complex.inner, RCLike.re_to_complex, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  simp_rw [h1, h2]
  rw [integral_exp_re_conj_mul_stdComplexGaussian, integral_exp_re_conj_mul_stdComplexGaussian,
    norm_mul, RCLike.norm_conj, hc, one_mul]

/-! ### The Gaussian orthogonal ensemble -/

section GOE

variable (n : Type*) [Fintype n] [LinearOrder n]

/-- The **Gaussian orthogonal ensemble**: the law of the real symmetric random matrix whose
entries on and above the diagonal are independent centred Gaussians, of variance `1` off the
diagonal and `2` on it. -/
noncomputable def gaussianOrthogonalEnsemble : Measure (Matrix n n ℝ) :=
  hermitianEnsemble fun p ↦ gaussianReal 0 (if p.1.1 = p.1.2 then 2 else 1)

instance : IsProbabilityMeasure (gaussianOrthogonalEnsemble n) := by
  unfold gaussianOrthogonalEnsemble
  infer_instance

variable {n}

/-- The entry `(i, j)` of the GOE is a centred Gaussian, of variance `2` on the diagonal and `1`
off it. -/
theorem gaussianOrthogonalEnsemble_map_apply (i j : n) :
    (gaussianOrthogonalEnsemble n).map (fun A ↦ A i j) =
      gaussianReal 0 (if i = j then 2 else 1) := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [gaussianOrthogonalEnsemble, hermitianEnsemble_map_apply_of_lt h]
  · rw [gaussianOrthogonalEnsemble, hermitianEnsemble_map_apply_self]
    simp
  · rw [gaussianOrthogonalEnsemble, hermitianEnsemble_map_apply_of_gt h]
    simp [h.ne, h.ne']

/-- The variance profile of the GOE: `2` on the diagonal and `1` off it. -/
theorem hasVarianceProfile_gaussianOrthogonalEnsemble :
    HasVarianceProfile (Matrix.of fun i j : n ↦ if i = j then (2 : ℝ) else 1)
      (gaussianOrthogonalEnsemble n) := by
  have h := hasVarianceProfile_hermitianEnsemble
    (ν := fun p : {p : n × n // p.1 ≤ p.2} ↦ gaussianReal 0 (if p.1.1 = p.1.2 then 2 else 1))
    (fun p ↦ memLp_id_gaussianReal' 2 (by simp)) (fun p ↦ integral_id_gaussianReal)
  rw [gaussianOrthogonalEnsemble]
  convert h using 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [integral_sq_gaussianReal_zero]
  · simp [hij, sq_abs, integral_sq_gaussianReal_zero]

theorem isWigner_gaussianOrthogonalEnsemble : IsWigner (gaussianOrthogonalEnsemble n) :=
  ⟨_, hasVarianceProfile_gaussianOrthogonalEnsemble, fun i j hij ↦ by simp [hij]⟩

/-- The entries of the GOE have moments of every order. -/
theorem memLp_apply_gaussianOrthogonalEnsemble (i j : n) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun A : Matrix n n ℝ ↦ A i j) p (gaussianOrthogonalEnsemble n) := by
  have h : MemLp id p ((gaussianOrthogonalEnsemble n).map fun A ↦ A i j) := by
    rw [gaussianOrthogonalEnsemble_map_apply]
    exact memLp_id_gaussianReal' p hp
  exact (memLp_map_measure_iff aestronglyMeasurable_id Matrix.measurable_apply.aemeasurable).1 h

/-- The moments of the entries of the GOE are bounded independently of the size. -/
theorem integral_norm_pow_apply_gaussianOrthogonalEnsemble_le (i j : n) (p : ℕ) :
    ∫ A, ‖A i j‖ ^ p ∂gaussianOrthogonalEnsemble n ≤
      ∫ x, ‖x‖ ^ p ∂gaussianReal 0 1 + ∫ x, ‖x‖ ^ p ∂gaussianReal 0 2 := by
  have h := integral_map (μ := gaussianOrthogonalEnsemble n)
    (φ := fun A : Matrix n n ℝ ↦ A i j) Matrix.measurable_apply.aemeasurable
    (f := fun x : ℝ ↦ ‖x‖ ^ p) (measurable_norm.pow_const p).aestronglyMeasurable
  rw [← h, gaussianOrthogonalEnsemble_map_apply]
  have h1 : 0 ≤ ∫ x, ‖x‖ ^ p ∂gaussianReal 0 1 := integral_nonneg fun x ↦ by positivity
  have h2 : 0 ≤ ∫ x, ‖x‖ ^ p ∂gaussianReal 0 2 := integral_nonneg fun x ↦ by positivity
  split_ifs <;> linarith

/-- **The characteristic function of the GOE**: `𝔼 exp (i tr (Bᵀ A)) = exp (-‖B + Bᵀ‖ ^ 2 / 4)`,
with the Hilbert–Schmidt norm. -/
theorem matrixCharFun_gaussianOrthogonalEnsemble (B : Matrix n n ℝ) :
    matrixCharFun (gaussianOrthogonalEnsemble n) B =
      Complex.exp (-((RCLike.re ((B + Bᴴ)ᴴ * (B + Bᴴ)).trace / 4 : ℝ) : ℂ)) := by
  rw [gaussianOrthogonalEnsemble, matrixCharFun_hermitianEnsemble,
    Matrix.re_trace_conjTranspose_mul_self, Finset.sum_div]
  simp_rw [Finset.sum_div]
  rw [Finset.sum_sum_eq_sum_upper, Complex.ofReal_sum, ← Finset.sum_neg_distrib,
    Complex.exp_sum]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  obtain ⟨⟨i, j⟩, hij⟩ := p
  simp only [conj_trivial, RCLike.re_to_real, Matrix.add_apply, Matrix.conjTranspose_apply,
    star_trivial, Real.norm_eq_abs, sq_abs]
  by_cases hd : i = j
  · subst hd
    simp only [↓reduceIte]
    have h := integral_exp_mul_gaussianReal 2 (B i i)
    simp only [RCLike.ofReal_real_eq_id, id] at h ⊢
    rw [h]
    congr 2
    push_cast
    ring
  · simp only [hd, ↓reduceIte]
    rw [integral_exp_mul_gaussianReal 1 (B i j + B j i)]
    congr 2
    push_cast
    ring

/-- **The GOE is invariant under conjugation by orthogonal matrices.** -/
theorem gaussianOrthogonalEnsemble_map_conj {U : Matrix n n ℝ}
    (hU : U ∈ Matrix.orthogonalGroup n ℝ) :
    (gaussianOrthogonalEnsemble n).map (fun A ↦ U * A * U.transpose) =
      gaussianOrthogonalEnsemble n := by
  classical
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hU
  have hf : (fun A : Matrix n n ℝ ↦ U * A * U.transpose) = fun A ↦ U * A * Uᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hf]
  refine Measure.ext_of_matrixCharFun fun B ↦ ?_
  rw [matrixCharFun_map_conj, matrixCharFun_gaussianOrthogonalEnsemble,
    matrixCharFun_gaussianOrthogonalEnsemble, Matrix.re_trace_conjTranspose_mul_self_conj hUU]

end GOE

/-! ### The Gaussian unitary ensemble -/

section GUE

variable (n : Type*) [Fintype n] [LinearOrder n]

/-- The **Gaussian unitary ensemble**: the law of the complex Hermitian random matrix whose
entries on and above the diagonal are independent, standard complex Gaussian off the diagonal and
standard real Gaussian on it. -/
noncomputable def gaussianUnitaryEnsemble : Measure (Matrix n n ℂ) :=
  hermitianEnsemble fun p ↦
    if p.1.1 = p.1.2 then (gaussianReal 0 1).map Complex.ofReal else stdComplexGaussian

instance : IsProbabilityMeasure (gaussianUnitaryEnsemble n) := by
  unfold gaussianUnitaryEnsemble
  infer_instance

variable {n}

/-- An entry of the GUE above the diagonal is a standard complex Gaussian. -/
theorem gaussianUnitaryEnsemble_map_apply_of_lt {i j : n} (h : i < j) :
    (gaussianUnitaryEnsemble n).map (fun A ↦ A i j) = stdComplexGaussian := by
  rw [gaussianUnitaryEnsemble, hermitianEnsemble_map_apply_of_lt h]
  simp [h.ne]

/-- A diagonal entry of the GUE is a standard real Gaussian. -/
theorem gaussianUnitaryEnsemble_map_apply_self (i : n) :
    (gaussianUnitaryEnsemble n).map (fun A ↦ A i i) = (gaussianReal 0 1).map Complex.ofReal := by
  rw [gaussianUnitaryEnsemble, hermitianEnsemble_map_apply_self]
  simp only [↓reduceIte]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

/-- The variance profile of the GUE: every entry has variance `1`. -/
theorem hasVarianceProfile_gaussianUnitaryEnsemble :
    HasVarianceProfile (Matrix.of fun _ _ : n ↦ (1 : ℝ)) (gaussianUnitaryEnsemble n) := by
  have h := hasVarianceProfile_hermitianEnsemble
    (ν := fun p : {p : n × n // p.1 ≤ p.2} ↦
      if p.1.1 = p.1.2 then (gaussianReal 0 1).map Complex.ofReal else stdComplexGaussian)
    (fun p ↦ by
      split_ifs
      · exact memLp_two_id_map_ofReal_gaussianReal (𝕜 := ℂ) 1
      · exact memLp_two_id_stdComplexGaussian)
    (fun p ↦ by
      split_ifs
      · exact integral_id_map_ofReal_gaussianReal (𝕜 := ℂ) 1
      · exact integral_id_stdComplexGaussian)
  rw [gaussianUnitaryEnsemble]
  convert h using 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simpa using (integral_re_sq_map_ofReal_gaussianReal (𝕜 := ℂ) 1).symm
  · simp [hij, integral_norm_sq_stdComplexGaussian]

theorem isWigner_gaussianUnitaryEnsemble : IsWigner (gaussianUnitaryEnsemble n) :=
  ⟨_, hasVarianceProfile_gaussianUnitaryEnsemble, fun _ _ _ ↦ rfl⟩

/-- The GUE is a generalized Wigner matrix with constants `c = C = 1`. -/
theorem isGeneralizedWigner_gaussianUnitaryEnsemble :
    IsGeneralizedWigner 1 1 (gaussianUnitaryEnsemble n) :=
  isGeneralizedWigner_one_one_iff.2 ⟨_, hasVarianceProfile_gaussianUnitaryEnsemble, fun _ _ ↦ rfl⟩

/-- The entries of the GUE below the diagonal are conjugates of standard complex Gaussians. -/
theorem gaussianUnitaryEnsemble_map_apply_of_gt {i j : n} (h : j < i) :
    (gaussianUnitaryEnsemble n).map (fun A ↦ A i j) = stdComplexGaussian.map fun z ↦ conj z := by
  rw [gaussianUnitaryEnsemble, hermitianEnsemble_map_apply_of_gt h]
  simp [h.ne]

/-! ### The covariance of the entries of the GUE -/

private theorem gue_integral_comp_mul_comp {p q : {p : n × n // p.1 ≤ p.2}} (hpq : p ≠ q)
    {f g : ℂ → ℂ} (hf : Measurable f) (hg : Measurable g) :
    ∫ A, f (A p.1.1 p.1.2) * g (A q.1.1 q.1.2) ∂gaussianUnitaryEnsemble n =
      (∫ A, f (A p.1.1 p.1.2) ∂gaussianUnitaryEnsemble n) *
        ∫ A, g (A q.1.1 q.1.2) ∂gaussianUnitaryEnsemble n :=
  ((hasVarianceProfile_gaussianUnitaryEnsemble (n := n)).iIndepFun.indepFun
    hpq).integral_fun_comp_mul_comp Matrix.measurable_apply.aemeasurable
    Matrix.measurable_apply.aemeasurable hf.aestronglyMeasurable hg.aestronglyMeasurable

private theorem gue_integral_apply (i j : n) :
    ∫ A, A i j ∂gaussianUnitaryEnsemble n = 0 :=
  hasVarianceProfile_gaussianUnitaryEnsemble.integral_eq_zero i j

private theorem gue_integral_conj_apply (i j : n) :
    ∫ A, conj (A i j) ∂gaussianUnitaryEnsemble n = 0 := by
  rw [integral_conj, gue_integral_apply, map_zero]

private theorem gue_integral_apply_mul_self_of_lt {i j : n} (h : i < j) :
    ∫ A, A i j * A i j ∂gaussianUnitaryEnsemble n = 0 := by
  have h1 : ∫ z, z * z ∂((gaussianUnitaryEnsemble n).map fun A ↦ A i j) =
      ∫ A, A i j * A i j ∂gaussianUnitaryEnsemble n :=
    integral_map Matrix.measurable_apply.aemeasurable
      (measurable_id.mul measurable_id).aestronglyMeasurable
  rw [← h1, gaussianUnitaryEnsemble_map_apply_of_lt h]
  simpa [pow_two] using integral_sq_stdComplexGaussian

private theorem gue_integral_apply_mul_conj (i j : n) :
    ∫ A, A i j * conj (A i j) ∂gaussianUnitaryEnsemble n = 1 := by
  have h := (hasVarianceProfile_gaussianUnitaryEnsemble (n := n)).integral_norm_sq i j
  simp only [Matrix.of_apply] at h
  simp_rw [RCLike.mul_conj]
  have h2 : ∫ A : Matrix n n ℂ, ((‖A i j‖ ^ 2 : ℝ) : ℂ) ∂gaussianUnitaryEnsemble n = 1 :=
    (integral_ofReal (f := fun A : Matrix n n ℂ ↦ ‖A i j‖ ^ 2)).trans (by rw [h]; simp)
  simpa using h2

private theorem gue_integral_apply_self_mul_self (i : n) :
    ∫ A, A i i * A i i ∂gaussianUnitaryEnsemble n = 1 := by
  rw [← gue_integral_apply_mul_conj i i]
  refine integral_congr_ae ?_
  filter_upwards [(hasVarianceProfile_gaussianUnitaryEnsemble (n := n)).isHermitian] with A hA
  have h : conj (A i i) = A i i := hA.apply i i
  rw [h]

/-- **The covariance of the entries of the GUE**: `𝔼 [A i j * A k l]` is `1` if
`(k, l) = (j, i)` and `0` otherwise. -/
theorem integral_apply_mul_apply_gaussianUnitaryEnsemble (i j k l : n) :
    ∫ A, A i j * A k l ∂gaussianUnitaryEnsemble n = if i = l ∧ j = k then 1 else 0 := by
  have hH := (hasVarianceProfile_gaussianUnitaryEnsemble (n := n)).isHermitian
  have hconj : ∀ a b : n, ∀ᵐ A ∂gaussianUnitaryEnsemble n, A a b = conj (A b a) := fun a b ↦ by
    filter_upwards [hH] with A hA using (hA.apply a b).symm
  rcases le_or_gt i j with hij | hij <;> rcases le_or_gt k l with hkl | hkl
  · -- both on or above the diagonal
    by_cases hpq : (⟨(i, j), hij⟩ : {p : n × n // p.1 ≤ p.2}) = ⟨(k, l), hkl⟩
    · obtain ⟨rfl, rfl⟩ : i = k ∧ j = l := by simpa using hpq
      rcases hij.eq_or_lt with rfl | hlt
      · simp [gue_integral_apply_self_mul_self]
      · rw [gue_integral_apply_mul_self_of_lt hlt, ite_eq_right]
        rintro ⟨h1, -⟩
        exact hlt.ne h1
    · have h := gue_integral_comp_mul_comp hpq measurable_id measurable_id
      simp only [id_eq] at h
      rw [h, gue_integral_apply, zero_mul, ite_eq_right]
      rintro ⟨rfl, rfl⟩
      exact hpq (by
        have : i = j := le_antisymm hij hkl
        subst this
        rfl)
  · -- the second below the diagonal
    have hcongr : ∫ A, A i j * A k l ∂gaussianUnitaryEnsemble n =
        ∫ A, A i j * conj (A l k) ∂gaussianUnitaryEnsemble n :=
      integral_congr_ae (by filter_upwards [hconj k l] with A hA; rw [hA])
    rw [hcongr]
    by_cases hpq : (⟨(i, j), hij⟩ : {p : n × n // p.1 ≤ p.2}) = ⟨(l, k), hkl.le⟩
    · obtain ⟨rfl, rfl⟩ : i = l ∧ j = k := by simpa using hpq
      simp [gue_integral_apply_mul_conj]
    · have h := gue_integral_comp_mul_comp hpq measurable_id
        (Complex.continuous_conj.measurable)
      simp only [id_eq] at h
      rw [h, gue_integral_apply, zero_mul, ite_eq_right]
      rintro ⟨rfl, rfl⟩
      exact hpq rfl
  · -- the first below the diagonal
    have hcongr : ∫ A, A i j * A k l ∂gaussianUnitaryEnsemble n =
        ∫ A, conj (A j i) * A k l ∂gaussianUnitaryEnsemble n :=
      integral_congr_ae (by filter_upwards [hconj i j] with A hA; rw [hA])
    rw [hcongr]
    by_cases hpq : (⟨(j, i), hij.le⟩ : {p : n × n // p.1 ≤ p.2}) = ⟨(k, l), hkl⟩
    · obtain ⟨rfl, rfl⟩ : j = k ∧ i = l := by simpa using hpq
      simp_rw [mul_comm (conj _)]
      simp [gue_integral_apply_mul_conj]
    · have h := gue_integral_comp_mul_comp hpq (Complex.continuous_conj.measurable)
        measurable_id
      simp only [id_eq] at h
      rw [h, gue_integral_conj_apply, zero_mul, ite_eq_right]
      rintro ⟨rfl, rfl⟩
      exact hpq rfl
  · -- both below the diagonal
    have hcongr : ∫ A, A i j * A k l ∂gaussianUnitaryEnsemble n =
        ∫ A, conj (A j i) * conj (A l k) ∂gaussianUnitaryEnsemble n :=
      integral_congr_ae (by
        filter_upwards [hconj i j, hconj k l] with A hA hA'
        rw [hA, hA'])
    rw [hcongr, ite_eq_right (by rintro ⟨rfl, rfl⟩; exact lt_asymm hij hkl)]
    by_cases hpq : (⟨(j, i), hij.le⟩ : {p : n × n // p.1 ≤ p.2}) = ⟨(l, k), hkl.le⟩
    · obtain ⟨rfl, rfl⟩ : j = l ∧ i = k := by simpa using hpq
      simp_rw [← map_mul]
      rw [integral_conj, gue_integral_apply_mul_self_of_lt hij, map_zero]
    · have h := gue_integral_comp_mul_comp hpq (Complex.continuous_conj.measurable)
        (Complex.continuous_conj.measurable)
      rw [h, gue_integral_conj_apply, zero_mul]

/-- The entries of the GUE have moments of every order. -/
theorem memLp_apply_gaussianUnitaryEnsemble (i j : n) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun A : Matrix n n ℂ ↦ A i j) p (gaussianUnitaryEnsemble n) := by
  have h : MemLp id p ((gaussianUnitaryEnsemble n).map fun A ↦ A i j) := by
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [gaussianUnitaryEnsemble_map_apply_of_lt hij]
      exact memLp_id_stdComplexGaussian p hp
    · rw [gaussianUnitaryEnsemble_map_apply_self]
      exact (memLp_map_measure_iff aestronglyMeasurable_id
        Complex.measurable_ofReal.aemeasurable).2 ((memLp_id_gaussianReal' p hp).ofReal)
    · rw [gaussianUnitaryEnsemble_map_apply_of_gt hij]
      refine (memLp_map_measure_iff aestronglyMeasurable_id
        Complex.continuous_conj.measurable.aemeasurable).2 ?_
      exact (memLp_id_stdComplexGaussian p hp).congr_norm
        Complex.continuous_conj.aestronglyMeasurable (ae_of_all _ fun z ↦ by simp)
  exact (memLp_map_measure_iff aestronglyMeasurable_id Matrix.measurable_apply.aemeasurable).1 h

/-- The moments of the entries of the GUE are bounded independently of the size. -/
theorem integral_norm_pow_apply_gaussianUnitaryEnsemble_le (i j : n) (p : ℕ) :
    ∫ A, ‖A i j‖ ^ p ∂gaussianUnitaryEnsemble n ≤
      ∫ z, ‖z‖ ^ p ∂stdComplexGaussian + ∫ x, ‖x‖ ^ p ∂gaussianReal 0 1 := by
  have hmeas : Measurable fun z : ℂ ↦ ‖z‖ ^ p := measurable_norm.pow_const p
  have h := integral_map (μ := gaussianUnitaryEnsemble n)
    (φ := fun A : Matrix n n ℂ ↦ A i j) Matrix.measurable_apply.aemeasurable
    (f := fun z : ℂ ↦ ‖z‖ ^ p) hmeas.aestronglyMeasurable
  have h1 : 0 ≤ ∫ z, ‖z‖ ^ p ∂stdComplexGaussian := integral_nonneg fun z ↦ by positivity
  have h2 : 0 ≤ ∫ x, ‖x‖ ^ p ∂gaussianReal 0 1 := integral_nonneg fun x ↦ by positivity
  rw [← h]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [gaussianUnitaryEnsemble_map_apply_of_lt hij]
    linarith
  · rw [gaussianUnitaryEnsemble_map_apply_self,
      integral_map Complex.measurable_ofReal.aemeasurable hmeas.aestronglyMeasurable]
    simp only [Complex.norm_real]
    linarith
  · rw [gaussianUnitaryEnsemble_map_apply_of_gt hij,
      integral_map Complex.continuous_conj.measurable.aemeasurable hmeas.aestronglyMeasurable]
    simp only [RCLike.norm_conj]
    linarith

/-- **The characteristic function of the GUE**:
`𝔼 exp (i re (tr (Bᴴ A))) = exp (-‖B + Bᴴ‖ ^ 2 / 8)`, with the Hilbert–Schmidt norm. -/
theorem matrixCharFun_gaussianUnitaryEnsemble (B : Matrix n n ℂ) :
    matrixCharFun (gaussianUnitaryEnsemble n) B =
      Complex.exp (-((RCLike.re ((B + Bᴴ)ᴴ * (B + Bᴴ)).trace / 8 : ℝ) : ℂ)) := by
  rw [gaussianUnitaryEnsemble, matrixCharFun_hermitianEnsemble,
    Matrix.re_trace_conjTranspose_mul_self, Finset.sum_div]
  simp_rw [Finset.sum_div]
  rw [Finset.sum_sum_eq_sum_upper, Complex.ofReal_sum, ← Finset.sum_neg_distrib,
    Complex.exp_sum]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  obtain ⟨⟨i, j⟩, hij⟩ := p
  simp only [Matrix.add_apply, Matrix.conjTranspose_apply, RCLike.star_def]
  by_cases hd : i = j
  · subst hd
    simp only [↓reduceIte]
    rw [integral_exp_re_conj_mul_map_ofReal_gaussianReal]
    refine congrArg Complex.exp (congrArg Neg.neg (congrArg (fun r : ℝ ↦ (r : ℂ)) ?_))
    have h : B i i + conj (B i i) = ((2 * (B i i).re : ℝ) : ℂ) := by
      rw [Complex.add_conj]
    rw [h, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [RCLike.re_to_complex, NNReal.coe_one, Complex.coe_algebraMap, Complex.ofReal_re]
    ring
  · simp only [hd, ↓reduceIte]
    rw [integral_exp_re_conj_mul_stdComplexGaussian]
    congr 2
    have h : B j i + conj (B i j) = conj (B i j + conj (B j i)) := by
      rw [map_add, RCLike.conj_conj, add_comm]
    rw [h, RCLike.norm_conj]
    push_cast
    ring

/-- **The GUE is invariant under conjugation by unitary matrices.** -/
theorem gaussianUnitaryEnsemble_map_conj {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    (gaussianUnitaryEnsemble n).map (fun A ↦ U * A * star U) = gaussianUnitaryEnsemble n := by
  classical
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hU
  have hf : (fun A : Matrix n n ℂ ↦ U * A * star U) = fun A ↦ U * A * Uᴴ := rfl
  rw [hf]
  refine Measure.ext_of_matrixCharFun fun B ↦ ?_
  rw [matrixCharFun_map_conj, matrixCharFun_gaussianUnitaryEnsemble,
    matrixCharFun_gaussianUnitaryEnsemble, Matrix.re_trace_conjTranspose_mul_self_conj hUU]

end GUE

/-! ### Existence of laws with a given variance profile -/

/-- **Every symmetric matrix with nonnegative entries is a variance profile.** The law
constructed has independent real Gaussian entries. -/
theorem exists_hasVarianceProfile {n : Type*} [Finite n] [LinearOrder n] {𝕜 : Type*} [RCLike 𝕜]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h0 : ∀ i j, 0 ≤ S i j) :
    ∃ μ : Measure (Matrix n n 𝕜), HasVarianceProfile S μ := by
  have := Fintype.ofFinite n
  refine ⟨hermitianEnsemble fun p ↦
    (gaussianReal 0 (S p.1.1 p.1.2).toNNReal).map (RCLike.ofReal : ℝ → 𝕜), ?_⟩
  have h := hasVarianceProfile_hermitianEnsemble
    (ν := fun p : {p : n × n // p.1 ≤ p.2} ↦
      (gaussianReal 0 (S p.1.1 p.1.2).toNNReal).map (RCLike.ofReal : ℝ → 𝕜))
    (fun p ↦ memLp_two_id_map_ofReal_gaussianReal _) (fun p ↦ integral_id_map_ofReal_gaussianReal _)
  convert h using 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [integral_re_sq_map_ofReal_gaussianReal, h0]
  · simp only [Matrix.of_apply, hij, ↓reduceIte, integral_norm_sq_map_ofReal_gaussianReal,
      Real.coe_toNNReal _ (h0 _ _)]
    rcases le_total i j with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, hS.apply]

end ProbabilityTheory
