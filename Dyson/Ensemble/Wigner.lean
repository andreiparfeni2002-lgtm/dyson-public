/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.LinearAlgebra.Matrix.SpectralMeasure
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Integration

/-!
# Wigner matrices and variance profiles

A random Hermitian matrix with independent entries is described here by its law, a measure on
`Matrix n n 𝕜` with `𝕜` the real or the complex numbers. The primitive notion is
`ProbabilityTheory.HasVarianceProfile S μ`: under `μ` the matrix is Hermitian, its entries on and
above the diagonal are independent and centred, and the entry `(i, j)` has variance `S i j`.
Wigner matrices and the generalized Wigner matrices of Erdős and Yau are the special cases given
by conditions on `S`.

## Main definitions

* `ProbabilityTheory.HasVarianceProfile S μ`: `μ` is the law of a Hermitian random matrix with
  independent centred entries and variance profile `S`.
* `ProbabilityTheory.IsWigner μ`: a variance profile equal to `1` off the diagonal.
* `ProbabilityTheory.IsUniversalWigner μ`: a variance profile whose rows sum to the size `N` of
  the matrix.
* `ProbabilityTheory.IsGeneralizedWigner c C μ`: a variance profile whose rows sum to `N` and
  whose entries lie between `c` and `C`.
* `ProbabilityTheory.HasWignerLaw X P`: the random matrix `X` is a Wigner matrix under `P`.
* `ProbabilityTheory.IsHermitianLaw μ`: `μ` is a probability measure carried by Hermitian
  matrices. This is the setting in which the statements of this library about eigenvalues of
  random matrices are about eigenvalues; every law with a variance profile is one.

## Main results

* `ProbabilityTheory.HasVarianceProfile.isSymm`, `ProbabilityTheory.HasVarianceProfile.nonneg`,
  `ProbabilityTheory.HasVarianceProfile.eq`: the profile is symmetric, nonnegative and determined
  by the law.
* `ProbabilityTheory.HasVarianceProfile.integral_mul_conj_eq_zero`: distinct entries on and above
  the diagonal are uncorrelated.
* `ProbabilityTheory.HasVarianceProfile.map_smul`: scaling the matrix by `r` scales the profile
  by `r ^ 2`.
* `ProbabilityTheory.HasVarianceProfile.integral_integral_sq_realSpectralMeasure`: the mean
  second moment of the spectral measure is the average of the profile. For a universal Wigner
  matrix divided by `√N` it equals `1`, the second moment of the semicircle law
  (`ProbabilityTheory.IsUniversalWigner.integral_integral_sq_realSpectralMeasure_map_smul`).
* `ProbabilityTheory.isGeneralizedWigner_one_one_iff`: a generalized Wigner matrix with
  `c = C = 1` is one all of whose entries have variance `1`. It is a Wigner matrix.
* `ProbabilityTheory.IsGeneralizedWigner.exists_hasVarianceProfile_map_smul`: a generalized
  Wigner matrix divided by `√N` has a profile with rows summing to `1` and entries between
  `c / N` and `C / N`. This is the form of the definition in Erdős–Yau.

## Conventions

The factor `1 / √N` appears in the statements of theorems, as in Tao, Section 2.4.
Anderson–Guionnet–Zeitouni put it in the Wigner matrix in (2.1.2), but use unscaled entries for
the GOE and GUE in Section 2.5. With variance `1` off the diagonal and a diagonal that does not
dominate, the eigenvalues are of order `√N`. `IsWigner` alone does not give this, since it
leaves the variances on the diagonal free.

In Erdős–Yau, Definition 2.1, the matrix is divided by `√N`, so the variances are of order
`1 / N` for generalized Wigner matrices. The rows of the variance profile sum to `1`.
`IsGeneralizedWigner.exists_hasVarianceProfile_map_smul` gives these variance conditions
after scaling. `HasVarianceProfile.map_smul` moves between the two normalizations for a
given profile.

For complex Hermitian matrices, Definition 2.1 of Erdős–Yau asks in addition that the covariance
matrix of the real and imaginary parts of the entries be bounded below by a constant times
`1 / N`. The book writes "for each `i, j`"; this can only be meant off the diagonal, since a
diagonal entry of a Hermitian matrix is real and the covariance matrix of its real and imaginary
parts is degenerate. `IsGeneralizedWigner` does not ask this: it constrains only the variances
`E |a| ^ 2`. The condition is `HasNondegenerateCovariance` in
`Dyson/Universality/Bulk.lean`, for the entries off the diagonal.

Compared with the books, `IsWigner` asks for less: the entries need not be identically
distributed, and the variances on the diagonal are finite but otherwise free. The diagonal
entries are centred. No moments beyond the second are assumed; theorems that need more say so.

The upper triangle is named through a linear order on the index type, as `Fin N` has. Because the
matrix is Hermitian, the notion does not depend on the order.

`IsGeneralizedWigner c C μ` is meant for `0 < c ≤ C`, constants that stay fixed as the size
grows. The definition does not ask for this: with `c ≤ 0` the lower bound says nothing.

## References

* Anderson, Guionnet, Zeitouni, *An introduction to random matrices*, Section 2.1.
* Tao, *Topics in random matrix theory*, Section 2.3.
* Erdős, Yau, *A dynamical approach to random matrix theory*, Definition 2.1.
-/

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace ProbabilityTheory

variable {n : Type*} [LinearOrder n] {𝕜 : Type*} [RCLike 𝕜]
  {S S' : Matrix n n ℝ} {μ : Measure (Matrix n n 𝕜)}

/-- `HasVarianceProfile S μ` says that `μ` is the law of a Hermitian random matrix whose entries
on and above the diagonal are independent and centred, the entry `(i, j)` having variance
`S i j = 𝔼 ‖A i j‖ ^ 2`.

Such a `μ` is a probability measure (`HasVarianceProfile.isProbabilityMeasure`), and `S` is
symmetric with nonnegative entries and is determined by `μ`. -/
structure HasVarianceProfile (S : Matrix n n ℝ) (μ : Measure (Matrix n n 𝕜)) : Prop where
  /-- The matrix is Hermitian, almost surely. -/
  isHermitian : ∀ᵐ A ∂μ, A.IsHermitian
  /-- The entries on and above the diagonal are independent. -/
  iIndepFun : iIndepFun (fun (p : {p : n × n // p.1 ≤ p.2}) (A : Matrix n n 𝕜) ↦ A p.1.1 p.1.2) μ
  /-- The entries are square integrable. -/
  memLp : ∀ i j, MemLp (fun A : Matrix n n 𝕜 ↦ A i j) 2 μ
  /-- The entries are centred. -/
  integral_eq_zero : ∀ i j, ∫ A, A i j ∂μ = 0
  /-- The entry `(i, j)` has variance `S i j`. -/
  integral_norm_sq : ∀ i j, ∫ A, ‖A i j‖ ^ 2 ∂μ = S i j

/-- The law of a **Wigner matrix**: a Hermitian random matrix with independent centred entries on
and above the diagonal, those off the diagonal having variance `1`. -/
def IsWigner (μ : Measure (Matrix n n 𝕜)) : Prop :=
  ∃ S : Matrix n n ℝ, HasVarianceProfile S μ ∧ ∀ i j, i ≠ j → S i j = 1

/-- The law of a **universal Wigner matrix**: a Hermitian random matrix with independent centred
entries on and above the diagonal, whose variance profile has rows summing to the size `N` of the
matrix. The variances are `1` on average along each row.

In the normalization of Erdős–Yau, where the matrix is divided by `√N`, the rows sum to `1`. -/
def IsUniversalWigner [Fintype n] (μ : Measure (Matrix n n 𝕜)) : Prop :=
  ∃ S : Matrix n n ℝ, HasVarianceProfile S μ ∧ ∀ i, ∑ j, S i j = Fintype.card n

/-- The law of a **generalized Wigner matrix** with constants `c` and `C`: a universal Wigner
matrix whose variances satisfy `c ≤ S i j ≤ C`.

This is Erdős–Yau, Definition 2.1, for the matrix multiplied by `√N`: there the rows sum to `1`
and `c / N ≤ S i j ≤ C / N`. See `IsGeneralizedWigner.exists_hasVarianceProfile_map_smul`.

Two things in that definition are not in this predicate, which is about the variances only.
The book takes `c > 0`; here `c` is any real number, and theorems that need the lower bound
assume `0 < c`. For complex Hermitian matrices the book also bounds from below the covariance
of the real and imaginary parts of each entry; that is
`ProbabilityTheory.HasNondegenerateCovariance`, assumed separately where it is needed. Without
it a real symmetric matrix, seen over `ℂ`, satisfies the predicate. -/
def IsGeneralizedWigner [Fintype n] (c C : ℝ) (μ : Measure (Matrix n n 𝕜)) : Prop :=
  ∃ S : Matrix n n ℝ, HasVarianceProfile S μ ∧ (∀ i, ∑ j, S i j = Fintype.card n) ∧
    ∀ i j, c ≤ S i j ∧ S i j ≤ C

/-- `HasWignerLaw X P` says that under the measure `P` the random matrix `X` is a Wigner matrix:
its law `P.map X` satisfies `IsWigner`. -/
structure HasWignerLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} (X : Ω → Matrix n n 𝕜)
    (P : Measure Ω) : Prop where
  protected aemeasurable : AEMeasurable X P
  protected isWigner_map : IsWigner (P.map X)

/-! ### Measure-theoretic preliminaries -/

omit [LinearOrder n] in
/-- The Hermitian matrices form a measurable set. -/
theorem _root_.Matrix.measurableSet_isHermitian [Countable n] :
    MeasurableSet {A : Matrix n n 𝕜 | A.IsHermitian} := by
  have hset : {A : Matrix n n 𝕜 | A.IsHermitian} = ⋂ i, ⋂ j, {A | star (A j i) = A i j} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i j ↦ h.apply i j, fun h ↦ Matrix.IsHermitian.ext h⟩
  rw [hset]
  exact .iInter fun i ↦ .iInter fun j ↦ measurableSet_eq_fun
    (continuous_star.measurable.comp Matrix.measurable_apply) Matrix.measurable_apply

/-- Independence of a family of functions under a pushforward measure follows from independence
of the composed family. -/
theorem iIndepFun.map {Ω Ω' ι : Type*} {β : ι → Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {m : ∀ i, MeasurableSpace (β i)} {P : Measure Ω} {g : Ω → Ω'}
    {f : ∀ i, Ω' → β i} (h : iIndepFun (fun i ↦ f i ∘ g) P) (hg : AEMeasurable g P)
    (hf : ∀ i, Measurable (f i)) : iIndepFun f (P.map g) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s sets H
  have hm : ∀ i ∈ s, MeasurableSet (f i ⁻¹' sets i) := fun i hi ↦ hf i (H i hi)
  rw [Measure.map_apply_of_aemeasurable hg (s.measurableSet_biInter hm)]
  simp only [Set.preimage_iInter]
  exact (h s H).trans (Finset.prod_congr rfl fun i hi ↦
    (Measure.map_apply_of_aemeasurable hg (hm i hi)).symm)

/-! ### Consequences of having a variance profile -/

namespace HasVarianceProfile

theorem isProbabilityMeasure (h : HasVarianceProfile S μ) : IsProbabilityMeasure μ :=
  h.iIndepFun.isProbabilityMeasure

theorem integrable_apply (h : HasVarianceProfile S μ) (i j : n) :
    Integrable (fun A : Matrix n n 𝕜 ↦ A i j) μ :=
  have := h.isProbabilityMeasure
  (h.memLp i j).integrable one_le_two

theorem integrable_norm_sq_apply (h : HasVarianceProfile S μ) (i j : n) :
    Integrable (fun A : Matrix n n 𝕜 ↦ ‖A i j‖ ^ 2) μ :=
  (h.memLp i j).integrable_norm_pow (by norm_num)

theorem nonneg (h : HasVarianceProfile S μ) (i j : n) : 0 ≤ S i j := by
  rw [← h.integral_norm_sq i j]
  exact integral_nonneg fun A ↦ by positivity

theorem apply_comm (h : HasVarianceProfile S μ) (i j : n) : S i j = S j i := by
  rw [← h.integral_norm_sq i j, ← h.integral_norm_sq j i]
  refine integral_congr_ae ?_
  filter_upwards [h.isHermitian] with A hA
  rw [← hA.apply i j, norm_star]

/-- The variance profile is a symmetric matrix. -/
theorem isSymm (h : HasVarianceProfile S μ) : S.IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ h.apply_comm j i

/-- The variance profile is determined by the law. -/
protected theorem eq (h : HasVarianceProfile S μ) (h' : HasVarianceProfile S' μ) : S = S' := by
  ext i j
  rw [← h.integral_norm_sq i j, ← h'.integral_norm_sq i j]

/-- Distinct entries on and above the diagonal are uncorrelated. -/
theorem integral_mul_conj_eq_zero (h : HasVarianceProfile S μ) {i j k l : n} (hij : i ≤ j)
    (hkl : k ≤ l) (hne : (i, j) ≠ (k, l)) : ∫ A, A i j * conj (A k l) ∂μ = 0 := by
  have hp : (⟨(i, j), hij⟩ : {p : n × n // p.1 ≤ p.2}) ≠ ⟨(k, l), hkl⟩ :=
    fun h' ↦ hne (congrArg Subtype.val h')
  have hind := (h.iIndepFun.indepFun hp).comp measurable_id
    (RCLike.continuous_conj.measurable : Measurable (conj : 𝕜 → 𝕜))
  have hint := hind.integral_fun_mul_eq_mul_integral
    (h.memLp i j).aestronglyMeasurable
    (RCLike.continuous_conj.comp_aestronglyMeasurable (h.memLp k l).aestronglyMeasurable)
  simp only [Function.comp_apply, id_eq] at hint
  rw [hint, h.integral_eq_zero, zero_mul]

/-- Scaling the matrix by a real number `r` scales the variance profile by `r ^ 2`. -/
theorem map_smul [Countable n] (h : HasVarianceProfile S μ) (r : ℝ) :
    HasVarianceProfile (r ^ 2 • S) (μ.map fun A ↦ (r : 𝕜) • A) := by
  have hf : Measurable fun A : Matrix n n 𝕜 ↦ (r : 𝕜) • A :=
    Measurable.of_eval_matrix _ fun i j ↦ Matrix.measurable_apply.const_mul _
  have hentry : ∀ i j, AEStronglyMeasurable (fun A : Matrix n n 𝕜 ↦ A i j)
      (μ.map fun A ↦ (r : 𝕜) • A) := fun i j ↦ Matrix.measurable_apply.aestronglyMeasurable
  refine ⟨?_, ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · refine (ae_map_iff hf.aemeasurable Matrix.measurableSet_isHermitian).2
      (h.isHermitian.mono fun A hA ↦ ?_)
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    simp [hA.apply i j]
  · exact iIndepFun.map (h.iIndepFun.comp (fun _ ↦ ((r : 𝕜) * ·)) fun _ ↦ measurable_const_mul _)
      hf.aemeasurable fun p ↦ Matrix.measurable_apply
  · exact (memLp_map_measure_iff (hentry i j) hf.aemeasurable).2 ((h.memLp i j).const_mul (r : 𝕜))
  · rw [integral_map hf.aemeasurable (hentry i j)]
    simp [integral_const_mul, h.integral_eq_zero]
  · have hsq : AEStronglyMeasurable (fun A : Matrix n n 𝕜 ↦ ‖A i j‖ ^ 2)
        (μ.map fun A ↦ (r : 𝕜) • A) :=
      (Matrix.measurable_apply.norm.pow_const 2).aestronglyMeasurable
    rw [integral_map hf.aemeasurable hsq]
    simp [mul_pow, integral_const_mul, h.integral_norm_sq]

/-- The mean of `tr (A ^ 2)` is the sum of the variance profile. -/
theorem integral_re_trace_sq [Fintype n] (h : HasVarianceProfile S μ) :
    ∫ A, RCLike.re (A ^ 2).trace ∂μ = ∑ i, ∑ j, S i j := by
  have key : ∀ᵐ A ∂μ, RCLike.re (A ^ 2).trace = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
    filter_upwards [h.isHermitian] with A hA
    simp only [pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hA.apply j i, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    ring
  rw [integral_congr_ae key, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ h.integrable_norm_sq_apply i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ h.integrable_norm_sq_apply i j]
  exact Finset.sum_congr rfl fun j _ ↦ h.integral_norm_sq i j

/-- The mean second moment of the spectral measure is the average of the variance profile. -/
theorem integral_integral_sq_realSpectralMeasure [Fintype n] (h : HasVarianceProfile S μ) :
    ∫ A, (∫ x, x ^ 2 ∂A.realSpectralMeasure) ∂μ = (Fintype.card n : ℝ)⁻¹ * ∑ i, ∑ j, S i j := by
  have key : ∀ᵐ A ∂μ, ∫ x, x ^ 2 ∂A.realSpectralMeasure =
      (Fintype.card n : ℝ)⁻¹ * RCLike.re (A ^ 2).trace := by
    filter_upwards [h.isHermitian] with A hA
    exact hA.integral_pow_realSpectralMeasure 2
  rw [integral_congr_ae key, integral_const_mul, h.integral_re_trace_sq]

end HasVarianceProfile

/-- The Dirac mass at the zero matrix has variance profile `0`. -/
theorem hasVarianceProfile_dirac_zero [Countable n] :
    HasVarianceProfile (0 : Matrix n n ℝ) (Measure.dirac (0 : Matrix n n 𝕜)) := by
  refine ⟨?_, ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · exact (ae_dirac_iff Matrix.measurableSet_isHermitian).2 Matrix.isHermitian_zero
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s sets H
    by_cases hmem : ∀ i ∈ s, (0 : 𝕜) ∈ sets i
    · rw [Measure.dirac_apply_of_mem (by simpa using hmem)]
      exact (Finset.prod_eq_one fun i hi ↦ Measure.dirac_apply_of_mem
        (s := (fun A : Matrix n n 𝕜 ↦ A i.1.1 i.1.2) ⁻¹' sets i) (hmem i hi)).symm
    · push Not at hmem
      obtain ⟨i, hi, hi0⟩ := hmem
      have hz : Measure.dirac (0 : Matrix n n 𝕜)
          ((fun A : Matrix n n 𝕜 ↦ A i.1.1 i.1.2) ⁻¹' sets i) = 0 := by
        rw [Measure.dirac_apply' _ (Matrix.measurable_apply (H i hi)), Set.indicator_of_notMem]
        exact hi0
      rw [Finset.prod_eq_zero hi hz]
      exact measure_mono_null (Set.biInter_subset_of_mem hi) hz
  · have hae : (fun A : Matrix n n 𝕜 ↦ A i j) =ᵐ[Measure.dirac 0] 0 :=
      (ae_dirac_iff (measurableSet_eq_fun Matrix.measurable_apply measurable_const)).2 rfl
    exact (memLp_congr_ae hae).2 MemLp.zero
  · rw [integral_dirac' _ _ Matrix.measurable_apply.stronglyMeasurable]
    rfl
  · rw [integral_dirac' _ _ (Matrix.measurable_apply.norm.pow_const 2).stronglyMeasurable]
    simp

/-! ### Wigner, universal Wigner and generalized Wigner matrices -/

section Wigner

variable [Fintype n] {c C c' C' : ℝ}

theorem IsGeneralizedWigner.isUniversalWigner (h : IsGeneralizedWigner c C μ) :
    IsUniversalWigner μ :=
  let ⟨S, hS, hsum, _⟩ := h
  ⟨S, hS, hsum⟩

theorem IsGeneralizedWigner.mono (h : IsGeneralizedWigner c C μ) (hc : c' ≤ c) (hC : C ≤ C') :
    IsGeneralizedWigner c' C' μ :=
  let ⟨S, hS, hsum, hb⟩ := h
  ⟨S, hS, hsum, fun i j ↦ ⟨hc.trans (hb i j).1, (hb i j).2.trans hC⟩⟩

/-- The constants of a generalized Wigner matrix satisfy `c ≤ 1 ≤ C`. -/
theorem IsGeneralizedWigner.le_one_and_one_le [Nonempty n] (h : IsGeneralizedWigner c C μ) :
    c ≤ 1 ∧ 1 ≤ C := by
  obtain ⟨S, hS, hsum, hb⟩ := h
  obtain ⟨i⟩ := ‹Nonempty n›
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hc : ∑ _j : n, c ≤ ∑ j, S i j := Finset.sum_le_sum fun j _ ↦ (hb i j).1
  have hC : ∑ j, S i j ≤ ∑ _j : n, C := Finset.sum_le_sum fun j _ ↦ (hb i j).2
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hc hC
  rw [hsum] at hc hC
  constructor <;> nlinarith

/-- A generalized Wigner matrix with constants `c = C = 1` is one all of whose entries have
variance `1`. -/
theorem isGeneralizedWigner_one_one_iff :
    IsGeneralizedWigner 1 1 μ ↔ ∃ S : Matrix n n ℝ, HasVarianceProfile S μ ∧ ∀ i j, S i j = 1 := by
  refine ⟨fun ⟨S, hS, _, hb⟩ ↦ ⟨S, hS, fun i j ↦ le_antisymm (hb i j).2 (hb i j).1⟩,
    fun ⟨S, hS, h1⟩ ↦ ⟨S, hS, fun i ↦ ?_, fun i j ↦ ⟨(h1 i j).ge, (h1 i j).le⟩⟩⟩
  simp [h1]

/-- A generalized Wigner matrix with constants `c = C = 1` is a Wigner matrix. -/
theorem IsGeneralizedWigner.isWigner (h : IsGeneralizedWigner 1 1 μ) : IsWigner μ :=
  let ⟨S, hS, h1⟩ := isGeneralizedWigner_one_one_iff.1 h
  ⟨S, hS, fun i j _ ↦ h1 i j⟩

/-- The mean second moment of the spectral measure of a universal Wigner matrix of size `N`
is `N`. -/
theorem IsUniversalWigner.integral_integral_sq_realSpectralMeasure (h : IsUniversalWigner μ) :
    ∫ A, (∫ x, x ^ 2 ∂A.realSpectralMeasure) ∂μ = Fintype.card n := by
  obtain ⟨S, hS, hsum⟩ := h
  rw [hS.integral_integral_sq_realSpectralMeasure]
  rcases eq_or_ne (Fintype.card n : ℝ) 0 with hN | hN
  · simp [hN]
  · simp [hsum, hN]

/-- The mean second moment of the spectral measure of a universal Wigner matrix divided by `√N`
is `1`, the second moment of the semicircle law. -/
theorem IsUniversalWigner.integral_integral_sq_realSpectralMeasure_map_smul [Nonempty n]
    (h : IsUniversalWigner μ) :
    ∫ A, (∫ x, x ^ 2 ∂A.realSpectralMeasure)
      ∂(μ.map fun A ↦ (((√(Fintype.card n : ℝ))⁻¹ : ℝ) : 𝕜) • A) = 1 := by
  obtain ⟨S, hS, hsum⟩ := h
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hsq : (√(Fintype.card n : ℝ))⁻¹ ^ 2 = (Fintype.card n : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hN.le]
  rw [(hS.map_smul _).integral_integral_sq_realSpectralMeasure]
  simp [hsq, ← Finset.mul_sum, hsum, hN.ne']

/-- **Variance conditions in Erdős–Yau, Definition 2.1.** Dividing a generalized Wigner matrix
of size `N` by `√N` gives a variance profile whose rows sum to `1` and whose entries lie between
`c / N` and `C / N`. -/
theorem IsGeneralizedWigner.exists_hasVarianceProfile_map_smul [Nonempty n]
    (h : IsGeneralizedWigner c C μ) :
    ∃ S : Matrix n n ℝ,
      HasVarianceProfile S (μ.map fun A ↦ (((√(Fintype.card n : ℝ))⁻¹ : ℝ) : 𝕜) • A) ∧
      (∀ i, ∑ j, S i j = 1) ∧
      ∀ i j, c / Fintype.card n ≤ S i j ∧ S i j ≤ C / Fintype.card n := by
  obtain ⟨S, hS, hsum, hb⟩ := h
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hsq : (√(Fintype.card n : ℝ))⁻¹ ^ 2 = (Fintype.card n : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hN.le]
  refine ⟨_, hS.map_smul _, fun i ↦ ?_, fun i j ↦ ?_⟩
  · simp [hsq, ← Finset.mul_sum, hsum, hN.ne']
  · simp only [hsq, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
    exact ⟨mul_le_mul_of_nonneg_left (hb i j).1 (inv_nonneg.2 hN.le),
      mul_le_mul_of_nonneg_left (hb i j).2 (inv_nonneg.2 hN.le)⟩

end Wigner

/-- A Wigner matrix is Hermitian, almost surely. -/
theorem IsWigner.isHermitian (h : IsWigner μ) : ∀ᵐ A ∂μ, A.IsHermitian :=
  let ⟨_, hS, _⟩ := h
  hS.isHermitian

/-- The law of a Wigner matrix is a probability measure. -/
theorem IsWigner.isProbabilityMeasure (h : IsWigner μ) : IsProbabilityMeasure μ :=
  let ⟨_, hS, _⟩ := h
  hS.isProbabilityMeasure

/-! ### Laws of Hermitian random matrices -/

/-- `IsHermitianLaw μ`: `μ` is **the law of a Hermitian random matrix**, a probability measure
on matrices that is carried by the Hermitian ones.

This is the setting in which statements about the eigenvalues of a random matrix, written with
`Matrix.realSpectralMeasure` and `Matrix.orderedEigenvalues`, are statements about its
eigenvalues. Without the first condition "with high probability" and expectations lose their
meaning; without the second those two functions return real parts of eigenvalues, or, over `ℝ`,
only the eigenvalues that are real. Every law with a variance profile satisfies it. -/
structure IsHermitianLaw (μ : Measure (Matrix n n 𝕜)) : Prop where
  /-- The law is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- The matrix is Hermitian, almost surely. -/
  isHermitian : ∀ᵐ A ∂μ, A.IsHermitian

/-- A law with a variance profile is the law of a Hermitian random matrix. -/
theorem HasVarianceProfile.isHermitianLaw {S : Matrix n n ℝ} (h : HasVarianceProfile S μ) :
    IsHermitianLaw μ :=
  ⟨h.isProbabilityMeasure, h.isHermitian⟩

/-- The law of a Wigner matrix is the law of a Hermitian random matrix. -/
theorem IsWigner.isHermitianLaw (h : IsWigner μ) : IsHermitianLaw μ :=
  ⟨h.isProbabilityMeasure, h.isHermitian⟩

/-- The law of a generalized Wigner matrix is the law of a Hermitian random matrix. -/
theorem IsGeneralizedWigner.isHermitianLaw [Fintype n] {c C : ℝ}
    (h : IsGeneralizedWigner c C μ) : IsHermitianLaw μ :=
  let ⟨_, hS, _⟩ := h
  hS.isHermitianLaw

omit [LinearOrder n] in
/-- A deterministic Hermitian matrix is a Hermitian random matrix. -/
theorem isHermitianLaw_dirac [MeasurableSingletonClass (Matrix n n 𝕜)] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) : IsHermitianLaw (Measure.dirac A) :=
  ⟨inferInstance, by simpa [ae_dirac_eq] using hA⟩

/-- The entries of a Wigner matrix on and above the diagonal are independent. -/
theorem IsWigner.iIndepFun (h : IsWigner μ) :
    ProbabilityTheory.iIndepFun
      (fun (p : {p : n × n // p.1 ≤ p.2}) (A : Matrix n n 𝕜) ↦ A p.1.1 p.1.2) μ :=
  let ⟨_, hS, _⟩ := h
  hS.iIndepFun

/-! ### Random matrices with a Wigner law -/

namespace HasWignerLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {X : Ω → Matrix n n 𝕜} {P : Measure Ω}

/-- A Wigner matrix is Hermitian, almost surely. -/
theorem isHermitian (h : HasWignerLaw X P) : ∀ᵐ ω ∂P, (X ω).IsHermitian :=
  let ⟨_, hS, _⟩ := h.isWigner_map
  ae_of_ae_map h.aemeasurable hS.isHermitian

theorem isProbabilityMeasure (h : HasWignerLaw X P) : IsProbabilityMeasure P := by
  obtain ⟨_, hS, _⟩ := h.isWigner_map
  have := hS.isProbabilityMeasure
  have h1 : P.map X Set.univ = 1 := measure_univ
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable .univ, Set.preimage_univ] at h1
  exact ⟨h1⟩

end HasWignerLaw

theorem hasWignerLaw_id_iff : HasWignerLaw id μ ↔ IsWigner μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨aemeasurable_id, ?_⟩⟩
  · simpa using h.isWigner_map
  · simpa using h

end ProbabilityTheory
