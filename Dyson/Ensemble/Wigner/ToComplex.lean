/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.Analysis.RCLike.ToComplex
public import Dyson.Ensemble.Wigner

/-!
# Real symmetric random matrices as complex Hermitian random matrices

The resolvent of a matrix at a complex spectral parameter is a complex matrix. To treat real
symmetric and complex Hermitian random matrices at once, a matrix over a field `𝕜` with
`RCLike 𝕜` is mapped to a complex matrix, entry by entry, with `RCLike.toComplex`. This file
proves that nothing is lost: the spectral measure is the same, and the image of a Wigner matrix
is a Wigner matrix.

## Main statements

* `Matrix.IsHermitian.realSpectralMeasure_map_toComplex`: a Hermitian matrix and its image have
  the same spectral measure.
* `Matrix.map_toComplex_smul_ofReal`: the map commutes with multiplication by a real number.
* `ProbabilityTheory.HasVarianceProfile.map_toComplex`, `ProbabilityTheory.IsWigner.map_toComplex`:
  the image of a law with a variance profile has the same variance profile.
-/

@[expose] public section

open MeasureTheory

namespace Matrix

variable {n : Type*} {𝕜 : Type*} [RCLike 𝕜]

/-- Mapping a matrix to the complex numbers, entry by entry, is measurable. -/
theorem measurable_map_toComplex {m : Type*} :
    Measurable fun A : Matrix m n 𝕜 ↦ A.map RCLike.toComplex :=
  Measurable.of_eval_matrix _ fun _ _ ↦
    RCLike.continuous_toComplex.measurable.comp Matrix.measurable_apply

/-- Mapping to the complex numbers commutes with multiplication by a real number. -/
theorem map_toComplex_smul_ofReal (c : ℝ) (A : Matrix n n 𝕜) :
    ((c : 𝕜) • A).map RCLike.toComplex = (c : ℂ) • A.map RCLike.toComplex := by
  ext i j
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    smul_eq_mul, map_mul, RCLike.toComplex_ofReal]

/-- The image over the complex numbers of a Hermitian matrix is Hermitian. -/
theorem IsHermitian.map_toComplex {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    (A.map RCLike.toComplex).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  rw [Matrix.map_apply, Matrix.map_apply, Complex.star_def, ← RCLike.toComplex_conj]
  exact congrArg _ (hA.apply i j)

/-- A real multiple of a Hermitian matrix is Hermitian. -/
theorem IsHermitian.smul_ofReal {A : Matrix n n 𝕜} (hA : A.IsHermitian) (c : ℝ) :
    ((c : 𝕜) • A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hA.eq, RCLike.star_def, RCLike.conj_ofReal]

/-- A Hermitian matrix over a real or complex field and its image over the complex numbers have
the same spectral measure. -/
theorem IsHermitian.realSpectralMeasure_map_toComplex [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    (A.map RCLike.toComplex).realSpectralMeasure = A.realSpectralMeasure := by
  have hroots : (A.map RCLike.toComplex).charpoly.roots =
      Finset.univ.val.map fun i ↦ ((hA.eigenvalues i : ℝ) : ℂ) := by
    rw [Matrix.charpoly_map, ← Polynomial.roots_map_of_injective_of_card_eq_natDegree
      RCLike.toComplex_injective, hA.roots_charpoly_eq_eigenvalues, Multiset.map_map]
    · refine Multiset.map_congr rfl fun i _ ↦ ?_
      simp
    · rw [hA.roots_charpoly_eq_eigenvalues, Multiset.card_map, Matrix.charpoly_natDegree_eq_dim]
      rfl
  have hemp : (A.map RCLike.toComplex).spectralMeasure =
      Measure.empirical fun i ↦ ((hA.eigenvalues i : ℝ) : ℂ) := by
    rw [Matrix.spectralMeasure, hroots, Multiset.map_map]
    rfl
  rw [hA.realSpectralMeasure_eq, Matrix.realSpectralMeasure, hemp,
    Measure.empirical_map _ RCLike.measurable_re]
  congr 1

end Matrix

namespace ProbabilityTheory

variable {n : Type*} [LinearOrder n] {𝕜 : Type*} [RCLike 𝕜] {S : Matrix n n ℝ}
  {μ : Measure (Matrix n n 𝕜)}

/-- The image over the complex numbers of a law with a variance profile has the same variance
profile. -/
theorem HasVarianceProfile.map_toComplex [Countable n] (hμ : HasVarianceProfile S μ) :
    HasVarianceProfile S (μ.map fun A : Matrix n n 𝕜 ↦ A.map RCLike.toComplex) := by
  have hΦ : Measurable fun A : Matrix n n 𝕜 ↦ A.map RCLike.toComplex :=
    Matrix.measurable_map_toComplex
  have hentry : ∀ i j, Measurable fun B : Matrix n n ℂ ↦ B i j := fun i j ↦
    Matrix.measurable_apply
  have hP := hμ.isProbabilityMeasure
  refine ⟨?_, ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · have hH : ∀ᵐ A ∂μ, (A.map RCLike.toComplex).IsHermitian :=
      hμ.isHermitian.mono fun A hA ↦ hA.map_toComplex
    exact (ae_map_iff hΦ.aemeasurable Matrix.measurableSet_isHermitian).2 hH
  · exact iIndepFun.map (g := fun A : Matrix n n 𝕜 ↦ A.map RCLike.toComplex)
      (hμ.iIndepFun.comp (fun _ ↦ RCLike.toComplex)
        fun _ ↦ RCLike.continuous_toComplex.measurable) hΦ.aemeasurable fun p ↦ hentry _ _
  · rw [memLp_map_measure_iff (hentry i j).aestronglyMeasurable hΦ.aemeasurable]
    exact (hμ.memLp i j).congr_norm
      (RCLike.continuous_toComplex.measurable.comp Matrix.measurable_apply).aestronglyMeasurable
      (ae_of_all _ fun A ↦ (RCLike.norm_toComplex _).symm)
  · rw [integral_map hΦ.aemeasurable (hentry i j).aestronglyMeasurable]
    have hI := hμ.integrable_apply i j
    have hmeas : AEStronglyMeasurable (fun A : Matrix n n 𝕜 ↦ RCLike.toComplex (A i j)) μ :=
      (RCLike.continuous_toComplex.measurable.comp Matrix.measurable_apply).aestronglyMeasurable
    have hg : Integrable (fun A : Matrix n n 𝕜 ↦ RCLike.toComplex (A i j)) μ :=
      (integrable_norm_iff hmeas).1 (by simpa only [RCLike.norm_toComplex] using hI.norm)
    simp only [Matrix.map_apply]
    apply Complex.ext
    · rw [← RCLike.re_to_complex, ← integral_re hg]
      simp only [RCLike.re_to_complex, RCLike.toComplex_re]
      rw [integral_re hI, hμ.integral_eq_zero]
      simp
    · rw [← RCLike.im_to_complex, ← integral_im hg]
      simp only [RCLike.im_to_complex, RCLike.toComplex_im]
      rw [integral_im hI, hμ.integral_eq_zero]
      simp
  · rw [integral_map hΦ.aemeasurable ((hentry i j).norm.pow_const 2).aestronglyMeasurable]
    simp only [Matrix.map_apply, RCLike.norm_toComplex]
    exact hμ.integral_norm_sq i j

/-- The image over the complex numbers of a Wigner matrix is a Wigner matrix. -/
theorem IsWigner.map_toComplex [Countable n] (hμ : IsWigner μ) :
    IsWigner (μ.map fun A : Matrix n n 𝕜 ↦ A.map RCLike.toComplex) :=
  let ⟨S, hS, h1⟩ := hμ
  ⟨S, hS.map_toComplex, h1⟩

end ProbabilityTheory
