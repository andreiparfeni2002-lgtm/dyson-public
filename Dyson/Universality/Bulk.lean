/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.Ensemble.Gaussian
public import Dyson.LocalLaw.Semicircle
public import Dyson.LocalLaw.Rigidity
public import Dyson.Probability.Distributions.SemicircleQuantile
public import Dyson.Universality.EigenvalueCorrelation
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Universality of local eigenvalue statistics in the bulk

The eigenvalues of a Wigner matrix `A / √N` near an energy `E` inside `(-2, 2)` are spaced by
about `1 / (N ρ_sc (E))`, where `ρ_sc` is the density of the semicircle distribution. Seen on that
scale they form a random configuration of points whose statistics, as `N → ∞`, depend on the
symmetry class of the matrix (real symmetric or complex Hermitian) and on nothing else. This is
the Wigner–Dyson–Mehta conjecture, and "nothing else" is made precise by comparing with the
Gaussian ensemble of the same class.

This file defines the four notions of bulk universality of Erdős and Yau and states the theorems
of their Section 18.1 for generalized Wigner matrices. **The theorems are stated and not proved.**

## Main definitions

* `ProbabilityTheory.localCorrelationMeasure μ E k`: the `k`-point correlation measure of the
  points `N ρ_sc (E) (λ i - E)`, where `λ` are the eigenvalues of `A / √N` and `A` has law `μ`.
* `Matrix.rescaledGaps A n j`: the `n` gaps `λ j - λ (j + 1)`, …, `λ j - λ (j + n)` between
  ordered eigenvalues of `A / √N`, multiplied by `N ρ_sc (γ j)`, where `γ j` is the classical
  location of `λ j`.
* `ProbabilityTheory.HasFixedEnergyUniversality μ ν E`: the local correlation measures of `μ N`
  and `ν N` at `E` are asymptotically equal, tested against continuous functions with compact
  support. Neither is asked to converge.
* `ProbabilityTheory.HasAveragedEnergyUniversality μ ν E ξ`: the same after averaging the energy
  over the window `[E - N ^ (-1 + ξ), E + N ^ (-1 + ξ)]`.
* `ProbabilityTheory.HasFixedGapUniversality μ ν`: the gaps after an eigenvalue of `μ N` in the
  bulk and after an eigenvalue of `ν N` in the bulk have asymptotically the same law.
* `ProbabilityTheory.HasAveragedGapUniversality μ ν ξ`: the same for one index and after
  averaging it over a window of `N ^ ξ` indices.
* `Matrix.rescaledGapsAtEigenvalue A n j`: the same gaps multiplied by `N ρ_sc (λ j)`, the
  density at the eigenvalue itself.
* `ProbabilityTheory.HasAveragedGapUniversalityAtEigenvalue μ ν O α ξ`: averaged gap universality
  for the gaps rescaled in that way, for one test function `O` and one margin `α`.
* `ProbabilityTheory.HasMomentBound q K μ`: every entry has `q`-th absolute moment at most `K`.
  With `q = 4 + ε` it is the moment hypothesis of the theorems of this file.
* `ProbabilityTheory.sineKernel`, `ProbabilityTheory.sineCorrelationMeasure k`: the sine kernel
  `sin (π x) / (π x)` and the measure on `ℝ ^ k` of density `det (S (x i - x j))`, the limit for
  the complex Hermitian class.

## Main statements

* `ProbabilityTheory.tendsto_integral_localCorrelationMeasure_gaussianUnitaryEnsemble`: the
  local correlation measures of the GUE converge to those of the sine process, at every energy
  of the bulk. Erdős–Yau (4.38).
* `ProbabilityTheory.hasAveragedEnergyUniversality_of_isGeneralizedWigner_real`, `…_complex`:
  Erdős–Yau, Theorem 18.1.
* `ProbabilityTheory.hasFixedEnergyUniversality_of_isGeneralizedWigner_real`, `…_complex`:
  Erdős–Yau, Theorem 18.3.
* `ProbabilityTheory.hasAveragedGapUniversality_of_isGeneralizedWigner_real`, `…_complex`:
  Erdős–Yau, Corollary 18.2, with the density at the classical location and every `0 < ξ < 1`.
* `ProbabilityTheory.exists_hasAveragedGapUniversalityAtEigenvalue_of_isGeneralizedWigner_real`,
  `…_complex`: Erdős–Yau, Corollary 18.2, with the rescaling of the source, the density at the
  eigenvalue, and in the order of its quantifiers: for each test function and each margin, all
  sufficiently small `ξ > 0`.
* `ProbabilityTheory.hasFixedGapUniversality_of_isGeneralizedWigner_real`, `…_complex`:
  Erdős–Yau, Theorem 18.4.

## Main results

* `ProbabilityTheory.integral_localCorrelationMeasure`: the integral of `O` against the local
  correlation measure is `𝔼 ∑ O (x i₁, …, x i_k)` over distinct indices, where
  `x i = N ρ_sc (E) (λ i - E)`.
* `ProbabilityTheory.continuous_integral_localCorrelationMeasure`: it is continuous in `E`.
* `ProbabilityTheory.HasFixedEnergyUniversality.refl`, `.symm`, `.trans`: fixed energy
  universality is an equivalence relation between sequences of laws.
* `ProbabilityTheory.HasAveragedEnergyUniversality.refl`, `.symm`: averaged energy universality
  is reflexive and symmetric.
* `ProbabilityTheory.HasAveragedEnergyUniversality.tendsto_measureReal_univ_sub`: it compares
  the total masses, as fixed energy universality does.
* `ProbabilityTheory.HasAveragedGapUniversality.refl`: averaged gap universality is reflexive.
* `ProbabilityTheory.HasFixedGapUniversality.hasAveragedGapUniversality`: fixed gap universality
  implies averaged gap universality.
* `ProbabilityTheory.hasNondegenerateCovariance_gaussianUnitaryEnsemble`,
  `ProbabilityTheory.not_hasNondegenerateCovariance_of_ae_im_eq_zero`: the GUE is in the complex
  Hermitian class, and a matrix with a real entry off the diagonal is not.
* `Matrix.IsHermitian.rescaledGaps_nonpos`: with the sign convention of this file the rescaled
  gaps of a Hermitian matrix are nonpositive.
* `ProbabilityTheory.posSemidef_sineKernel`, `ProbabilityTheory.det_sineKernel_nonneg`: the
  matrices `S (x i - x j)` of the sine kernel are positive semidefinite, so the density of the
  sine correlation measure is nonnegative and nothing is truncated in its definition.
* `ProbabilityTheory.sineCorrelationMeasure_one`: the one-point measure of the sine process is
  Lebesgue measure, that is, the points have density `1`.
* `ProbabilityTheory.tendsto_integral_localCorrelationMeasure_of_isGeneralizedWigner`: for
  complex Hermitian generalized Wigner matrices the local correlation measures converge to
  those of the sine process. It is derived from the two statements above for the complex class.

## Conventions

* **Comparison is not convergence.** The four predicates say that two sequences of laws have
  asymptotically the same local statistics. They do not say that either has a limit. For the
  two energy predicates and for averaged gaps, every sequence is comparable with itself
  (`HasFixedEnergyUniversality.refl`, `HasAveragedEnergyUniversality.refl`,
  `HasAveragedGapUniversality.refl`), including one whose local statistics oscillate. A limit
  is obtained by comparing with a reference that has one, as in
  `tendsto_integral_localCorrelationMeasure_of_isGeneralizedWigner`.
* **Fixed gap universality says more, and is not reflexive.** It compares the gaps after two
  labels of the bulk that may differ, so `HasFixedGapUniversality μ μ` says that the law of the
  gaps of `μ` is asymptotically the same throughout the bulk. It fails for the deterministic
  matrices with half of the eigenvalues of `A / √N` equal to `0` and half equal to `1`: the gap
  after a label inside the first half is `0`, the gap after the last label of the first half is
  of order `N` (`not_hasFixedGapUniversality_dirac_twoLevelDiagonal` in
  `Dyson/Examples/KnownAnswers.lean`).
* **The predicates are for the bulk and for probability measures.** For `|E| ≥ 2` the density
  `ρ_sc (E)` is `0` and every rescaled eigenvalue is `0`, so any two sequences of probability
  laws carried by Hermitian matrices satisfy `HasFixedEnergyUniversality` at `E`. The same
  happens to `HasAveragedEnergyUniversality` for `|E| > 2` and `ξ < 1`, once the window is
  outside `[-2, 2]`. At `|E| = 2` the window reaches into the bulk and the averaged predicate
  can tell two laws apart, but with the scaling of the bulk, which is not the scaling of the
  edge. The definitions do not ask for `|E| < 2` or for probability measures; the theorems do.
  Edge statistics are not in this file.
* **The predicates are about eigenvalues only for Hermitian matrices.** They are written with
  `Matrix.realSpectralMeasure`. For a complex matrix that is not Hermitian this is the
  distribution of the real parts of its eigenvalues: none of the universality predicates
  distinguishes the law of a GUE matrix `A` from the law of `A + i t`, for any real `t`,
  depending on `N` or not. For a real matrix that is not symmetric it is the distribution of the
  real eigenvalues only, and its mass can be less than `1` (it is `1` for the matrix with rows
  `(1, 1)` and `(0, 1)`, whose two eigenvalues are real): the matrix with rows `(1, -1)` and
  `(1, 1)` has no real eigenvalue, its spectral measure over `ℝ` is `0` and both its ordered
  "eigenvalues" are the junk value `0`, while over `ℂ` they are both `1`
  (`Dyson/Examples/KnownAnswers.lean`). So the same matrix gives different statistics over the
  two fields.
* **The predicates are raw comparisons, meant for Hermitian probability laws.** They are
  statements about eigenvalue statistics when both sequences consist of probability laws
  carried by Hermitian matrices, `ProbabilityTheory.IsHermitianLaw`. The definitions do not ask
  for this: they are comparisons of integrals, defined for all inputs, and the reflexivity
  lemmas that all but one of them have (fixed gap universality is not reflexive, see above)
  hold for all inputs. The hypotheses of the universality theorems for generalized
  Wigner matrices give it for `μ` (`IsGeneralizedWigner.isHermitianLaw`), and the Gaussian
  ensembles satisfy it. Outside that setting a comparison can hold for a reason that has
  nothing to do with eigenvalues: any two sequences of measures of total mass at most
  `exp (-N)` carried by Hermitian matrices satisfy `HasFixedEnergyUniversality` at every energy
  (`hasFixedEnergyUniversality_of_measure_univ_le`), their correlation measures having total
  mass at most `N ^ k exp (-N)`.
* The four notions compare two sequences of laws. Erdős and Yau define them in Section 5.1 with
  the limit `q_GOE` written out for (5.1) and (5.2), and state the theorems in Section 18.1 as
  comparisons with the Gaussian ensemble, as here. The limit for the real symmetric class, a
  quaternion determinant, Erdős–Yau (4.39), is not defined in this library.
* Test functions are continuous with compact support, as in Erdős–Yau, Theorem 18.1. Section 5.1
  of the book takes them smooth.
* The correlation measures are not normalized (see `Dyson/Probability/CorrelationMeasure.lean`),
  so there is no factor `ρ_sc (E) ^ (-k)` and no power of `N`: the points are rescaled, not the
  measure. The quantities here are those of the book multiplied by
  `N (N - 1) ⋯ (N - k + 1) / N ^ k`, which tends to `1`.
* The matrices are not rescaled: the laws `μ N` have entries of size `1`, and the eigenvalues
  are those of `A / √N`. This is the convention of the local law in this library.
* In `Matrix.rescaledGaps` the density is taken at the classical location `γ j`, the quantile
  of the semicircle distribution at `(j + 1) / N`, as in Erdős–Yau (11.31) and (18.6).
  Equations (5.3) and (5.4) use the density at the eigenvalue, as does the convention
  explained after (18.3). We give Corollary 18.2 in this form and a classical-location variant.
  For a fixed exponent, the comparisons agree under bulk eigenvalue convergence
  (`HasBulkEigenvalueConvergence.hasAveragedGapUniversality_iff_atEigenvalue`).
* For the complex Hermitian class Erdős and Yau require, in Definition 2.1, that the covariance
  matrix of the real and imaginary parts of the entries be bounded below. This is
  `HasNondegenerateCovariance`, which asks it of the entries off the diagonal. The book writes
  "for each `i, j`"; read with `i = j` the condition would fail for every Hermitian matrix,
  the GUE included, a diagonal entry being real. Without the condition a real symmetric matrix
  would be in the complex class.

## Unproved statements

The following are stated here and their proofs are `sorry`:
* `ProbabilityTheory.tendsto_integral_localCorrelationMeasure_gaussianUnitaryEnsemble`
* `ProbabilityTheory.hasAveragedEnergyUniversality_of_isGeneralizedWigner_real`
* `ProbabilityTheory.hasAveragedEnergyUniversality_of_isGeneralizedWigner_complex`
* `ProbabilityTheory.hasFixedEnergyUniversality_of_isGeneralizedWigner_real`
* `ProbabilityTheory.hasFixedEnergyUniversality_of_isGeneralizedWigner_complex`
* `ProbabilityTheory.hasAveragedGapUniversality_of_isGeneralizedWigner_real`
* `ProbabilityTheory.hasAveragedGapUniversality_of_isGeneralizedWigner_complex`
* `ProbabilityTheory.exists_hasAveragedGapUniversalityAtEigenvalue_of_isGeneralizedWigner_real`
* `ProbabilityTheory.exists_hasAveragedGapUniversalityAtEigenvalue_of_isGeneralizedWigner_complex`
* `ProbabilityTheory.hasFixedGapUniversality_of_isGeneralizedWigner_real`
* `ProbabilityTheory.hasFixedGapUniversality_of_isGeneralizedWigner_complex`

## References

* Erdős, Yau, *A dynamical approach to random matrix theory*, Sections 4.2, 5.1 and 18.1.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ComplexConjugate Matrix

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}

open ProbabilityTheory in
/-- **The rescaled gaps after the eigenvalue of index `j`**: the vector of the `n` numbers
`N ρ_sc (γ j) (λ j - λ (j + i + 1))` for `i < n`, where `λ 0 ≤ λ 1 ≤ ⋯` are the eigenvalues of
`A / √N` and `γ j` is the classical location of `λ j`, the quantile of the semicircle distribution
at `(j + 1) / N`. For a Hermitian matrix and `j + i + 1 < N` the entry of index `i` is nonpositive,
as in Erdős–Yau (18.6).

The eigenvalue of index `l` is written as a quantile of the spectral measure, which for `l < N` is
`A.orderedEigenvalues ⟨l, _⟩` by definition. For `l ≥ N` it is a junk value. -/
noncomputable def rescaledGaps (A : Matrix (Fin N) (Fin N) 𝕜) (n j : ℕ) : Fin n → ℝ :=
  fun i ↦ N * semicirclePDFReal 0 1 ((semicircle 0 1).quantile ((j + 1 : ℝ) / N)) *
    (A.realSpectralMeasure.quantile ((j + 1 : ℝ) / N) / √N -
      A.realSpectralMeasure.quantile ((j + i + 1 + 1 : ℝ) / N) / √N)

open ProbabilityTheory in
/-- The rescaled gaps in terms of the ordered eigenvalues, for indices in range. -/
theorem rescaledGaps_apply (A : Matrix (Fin N) (Fin N) 𝕜) {n j : ℕ} (i : Fin n)
    (h : j + i + 1 < N) :
    A.rescaledGaps n j i =
      N * semicirclePDFReal 0 1 ((semicircle 0 1).quantile ((j + 1 : ℝ) / N)) *
        (A.orderedEigenvalues ⟨j, by omega⟩ / √N -
          A.orderedEigenvalues ⟨j + i + 1, h⟩ / √N) := by
  simp [rescaledGaps, orderedEigenvalues]

open ProbabilityTheory in
/-- For a Hermitian matrix the rescaled gaps of indices in range are nonpositive: the eigenvalues
are in increasing order, and each gap is the eigenvalue of index `j` minus a later one. -/
theorem IsHermitian.rescaledGaps_nonpos {A : Matrix (Fin N) (Fin N) 𝕜} (hA : A.IsHermitian)
    {n j : ℕ} (i : Fin n) (h : j + i + 1 < N) : A.rescaledGaps n j i ≤ 0 := by
  rw [rescaledGaps_apply A i h, ← sub_div]
  refine mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (Nat.cast_nonneg _) (semicirclePDFReal_nonneg _ _ _))
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hA.monotone_orderedEigenvalues ?_))
      (Real.sqrt_nonneg _))
  exact Fin.mk_le_mk.2 (by omega)

open ProbabilityTheory in
/-- **The gaps after the eigenvalue of index `j`, rescaled by the density at that eigenvalue**:
the vector of the `n` numbers `N ρ_sc (λ j) (λ j - λ (j + i + 1))` for `i < n`, where
`λ 0 ≤ λ 1 ≤ ⋯` are the eigenvalues of `A / √N`. This is the rescaling of Erdős–Yau (18.3), who
write that they omit the factor `ρ (λ j)` for brevity.

`Matrix.rescaledGaps` uses the density at the classical location of `λ j` instead, as in
Erdős–Yau (18.6). The two vectors differ by the factor `ρ_sc (λ j) / ρ_sc (γ j)`. For labels `j`
that stay in the bulk, `α N ≤ j ≤ (1 - α) N`, the density is bounded below near `γ j` and the
factor is close to `1` when `λ j` is close to `γ j`, as rigidity gives with high probability.
Rigidity does not give this at the edge: for the deterministic matrices whose eigenvalues are
the classical locations except that the smallest is moved to `-2`, a displacement of order
`N ^ (-2/3)` that rigidity allows, the factor at the first label is `0` for every `N`.
The density is `0` outside
`[-2, 2]`, so the vector is `0` when `λ j` is outside the support of the semicircle
distribution. As for
`Matrix.rescaledGaps`, indices out of range give junk values. -/
noncomputable def rescaledGapsAtEigenvalue (A : Matrix (Fin N) (Fin N) 𝕜) (n j : ℕ) :
    Fin n → ℝ :=
  fun i ↦ N * semicirclePDFReal 0 1 (A.realSpectralMeasure.quantile ((j + 1 : ℝ) / N) / √N) *
    (A.realSpectralMeasure.quantile ((j + 1 : ℝ) / N) / √N -
      A.realSpectralMeasure.quantile ((j + i + 1 + 1 : ℝ) / N) / √N)

open ProbabilityTheory in
/-- The gaps rescaled by the density at the eigenvalue, in terms of the ordered eigenvalues, for
indices in range. -/
theorem rescaledGapsAtEigenvalue_apply (A : Matrix (Fin N) (Fin N) 𝕜) {n j : ℕ} (i : Fin n)
    (h : j + i + 1 < N) :
    A.rescaledGapsAtEigenvalue n j i =
      N * semicirclePDFReal 0 1 (A.orderedEigenvalues ⟨j, by omega⟩ / √N) *
        (A.orderedEigenvalues ⟨j, by omega⟩ / √N -
          A.orderedEigenvalues ⟨j + i + 1, h⟩ / √N) := by
  simp [rescaledGapsAtEigenvalue, orderedEigenvalues]

end Matrix

namespace ProbabilityTheory

variable {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜'] {N : ℕ}

/-! ### Local correlation measures -/

/-- **The local correlation measure at the energy `E`**: the `k`-point correlation measure of the
points `N ρ_sc (E) (λ i - E)`, where `λ` are the eigenvalues of `A / √N`, the matrix `A` has law
`μ`, and `ρ_sc` is the density of the semicircle distribution. For `E` in `(-2, 2)` this is the
normalization of the mean spacing: the points have spacing of order `1` when the eigenvalues
have the semicircle density near `E`, which is a property of the law and not of the definition.
For `|E| ≥ 2` the density is `0` and all the points are at `0`: this is
the scaling of the bulk, not of the edge. -/
noncomputable def localCorrelationMeasure (μ : Measure (Matrix (Fin N) (Fin N) 𝕜)) (E : ℝ)
    (k : ℕ) : Measure (Fin k → ℝ) :=
  (eigenvalueCorrelationMeasure μ k).map fun y i ↦
    N * semicirclePDFReal 0 1 E * (y i / √N - E)

/-- The defining property of the local correlation measure: the integral of `f` against it is
the mean of the sum of `f` over the `k`-tuples of rescaled eigenvalues with distinct indices. -/
theorem lintegral_localCorrelationMeasure {μ : Measure (Matrix (Fin N) (Fin N) 𝕜)}
    (hμ : ∀ᵐ A ∂μ, A.IsHermitian) (E : ℝ) {k : ℕ} {f : (Fin k → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂localCorrelationMeasure μ E k =
      ∫⁻ A, ∑ e : Fin k ↪ Fin N, f (fun i ↦
        N * semicirclePDFReal 0 1 E * (A.orderedEigenvalues (e i) / √N - E)) ∂μ := by
  have hg : Measurable fun (y : Fin k → ℝ) i ↦ N * semicirclePDFReal 0 1 E * (y i / √N - E) :=
    measurable_pi_iff.2 fun i ↦ by fun_prop
  rw [localCorrelationMeasure, lintegral_map hf hg]
  exact lintegral_eigenvalueCorrelationMeasure hμ (hf.comp hg)

instance {μ : Measure (Matrix (Fin N) (Fin N) 𝕜)} [IsFiniteMeasure μ] (E : ℝ) (k : ℕ) :
    IsFiniteMeasure (localCorrelationMeasure μ E k) := by
  unfold localCorrelationMeasure eigenvalueCorrelationMeasure
  infer_instance

/-- The defining property of the local correlation measure, for bounded continuous functions. -/
theorem integral_localCorrelationMeasure {μ : Measure (Matrix (Fin N) (Fin N) 𝕜)}
    [IsFiniteMeasure μ] (hμ : ∀ᵐ A ∂μ, A.IsHermitian) (E : ℝ) {k : ℕ} {O : (Fin k → ℝ) → ℝ}
    (hO : Continuous O) {C : ℝ} (hC : ∀ y, |O y| ≤ C) :
    ∫ y, O y ∂localCorrelationMeasure μ E k =
      ∫ A, ∑ e : Fin k ↪ Fin N, O (fun i ↦
        N * semicirclePDFReal 0 1 E * (A.orderedEigenvalues (e i) / √N - E)) ∂μ := by
  have hg : Measurable fun (y : Fin k → ℝ) i ↦ N * semicirclePDFReal 0 1 E * (y i / √N - E) :=
    measurable_pi_iff.2 fun i ↦ by fun_prop
  have hOg : Measurable fun y : Fin k → ℝ ↦
      O fun i ↦ N * semicirclePDFReal 0 1 E * (y i / √N - E) := hO.measurable.comp hg
  have hoe := Matrix.aemeasurable_orderedEigenvalues hμ
  have hsum : Measurable fun x : Fin N → ℝ ↦ ∑ e : Fin k ↪ Fin N,
      O fun i ↦ N * semicirclePDFReal 0 1 E * (x (e i) / √N - E) :=
    Finset.measurable_sum _ fun e _ ↦ hOg.comp (measurable_comp_embedding e)
  rw [localCorrelationMeasure, integral_map hg.aemeasurable hO.aestronglyMeasurable,
    eigenvalueCorrelationMeasure, integral_correlationMeasure hOg.stronglyMeasurable,
    integral_map hoe hsum.aestronglyMeasurable]
  intro e
  exact Integrable.of_bound (hOg.comp (measurable_comp_embedding e)).aestronglyMeasurable C
    (ae_of_all _ fun x ↦ hC _)

/-- The integral of a bounded continuous function against the local correlation measure at `E` is
a continuous function of `E`. In particular the average over the energy in
`HasAveragedEnergyUniversality` is the integral of a continuous function. -/
theorem continuous_integral_localCorrelationMeasure {μ : Measure (Matrix (Fin N) (Fin N) 𝕜)}
    [IsFiniteMeasure μ] (hμ : ∀ᵐ A ∂μ, A.IsHermitian) {k : ℕ} {O : (Fin k → ℝ) → ℝ}
    (hO : Continuous O) {C : ℝ} (hC : ∀ y, |O y| ≤ C) :
    Continuous fun E : ℝ ↦ ∫ y, O y ∂localCorrelationMeasure μ E k := by
  simp_rw [integral_localCorrelationMeasure hμ _ hO hC]
  have hoe := Matrix.aemeasurable_orderedEigenvalues hμ
  refine continuous_of_dominated (bound := fun _ ↦ Fintype.card (Fin k ↪ Fin N) * C)
    (fun E ↦ ?_) (fun E ↦ ae_of_all _ fun A ↦ ?_) (integrable_const _) (ae_of_all _ fun A ↦ ?_)
  · have hsum : Measurable fun x : Fin N → ℝ ↦ ∑ e : Fin k ↪ Fin N,
        O fun i ↦ N * semicirclePDFReal 0 1 E * (x (e i) / √N - E) :=
      Finset.measurable_sum _ fun e _ ↦ hO.measurable.comp
        (measurable_pi_iff.2 fun i ↦ by fun_prop)
    exact (hsum.comp_aemeasurable hoe).aestronglyMeasurable
  · refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ C fun e _ ↦ hC _).trans_eq ?_
    simp
  · refine continuous_finsetSum _ fun e _ ↦ hO.comp (continuous_pi fun i ↦ ?_)
    have := continuous_semicirclePDFReal 0 1
    fun_prop

/-! ### The four notions of universality -/

/-- **Fixed energy universality** at the energy `E`, for the laws `μ N` compared with the laws
`ν N`: for every `k` and every continuous function `O` with compact support on `ℝ ^ k`,

`∫ O ∂ρ_k^{μ N, E} - ∫ O ∂ρ_k^{ν N, E} → 0`,

where `ρ_k^{μ, E}` is the local correlation measure at `E`. Erdős–Yau (5.1) and (18.4). -/
def HasFixedEnergyUniversality (μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜))
    (ν : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜')) (E : ℝ) : Prop :=
  ∀ (k : ℕ) (O : (Fin k → ℝ) → ℝ), Continuous O → HasCompactSupport O →
    Tendsto (fun N : ℕ ↦ ∫ y, O y ∂localCorrelationMeasure (μ N) E k -
      ∫ y, O y ∂localCorrelationMeasure (ν N) E k) atTop (𝓝 0)

/-- Fixed energy universality is reflexive. -/
theorem HasFixedEnergyUniversality.refl (μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜))
    (E : ℝ) : HasFixedEnergyUniversality μ μ E :=
  fun k O _ _ ↦ by simp

/-- Fixed energy universality is symmetric. -/
theorem HasFixedEnergyUniversality.symm {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜)}
    {ν : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜')} {E : ℝ}
    (h : HasFixedEnergyUniversality μ ν E) : HasFixedEnergyUniversality ν μ E :=
  fun k O hO hO' ↦ by simpa using (h k O hO hO').neg

/-- Fixed energy universality is transitive. -/
theorem HasFixedEnergyUniversality.trans {𝕜'' : Type*} [RCLike 𝕜'']
    {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜)}
    {ν : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜')}
    {π : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜'')} {E : ℝ}
    (h₁ : HasFixedEnergyUniversality μ ν E) (h₂ : HasFixedEnergyUniversality ν π E) :
    HasFixedEnergyUniversality μ π E :=
  fun k O hO hO' ↦ by simpa using (h₁ k O hO hO').add (h₂ k O hO hO')

/-- **The total mass of a local correlation measure** is `N (N - 1) ⋯ (N - k + 1)` times the
mass of the law, when the ordered eigenvalues are a measurable function for the law.

That hypothesis holds for a law carried by Hermitian matrices
(`Matrix.aemeasurable_orderedEigenvalues`), which is the case proved in this library. It is
expected for every law: over `ℂ` the ordered real parts of the roots of the characteristic
polynomial depend continuously on the matrix. That is not proved here. Without measurability
the image measure in the definition is a junk value of mathlib, a Dirac mass. -/
theorem localCorrelationMeasure_univ {N : ℕ} {μ : Measure (Matrix (Fin N) (Fin N) 𝕜)}
    (h : AEMeasurable Matrix.orderedEigenvalues μ) (E : ℝ) (k : ℕ) :
    localCorrelationMeasure μ E k Set.univ = (N.descFactorial k : ℝ≥0∞) * μ Set.univ := by
  have hg : Measurable fun (y : Fin k → ℝ) i ↦ N * semicirclePDFReal 0 1 E * (y i / √N - E) :=
    measurable_pi_iff.2 fun i ↦ by fun_prop
  rw [localCorrelationMeasure, Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ,
    eigenvalueCorrelationMeasure, correlationMeasure_univ, Fintype.card_fin,
    Measure.map_apply_of_aemeasurable h MeasurableSet.univ, Set.preimage_univ]

/-- The total mass of a local correlation measure is at most `N ^ k` times the mass of the
law, for a law carried by Hermitian matrices. -/
theorem localCorrelationMeasure_univ_le {N : ℕ} {μ : Measure (Matrix (Fin N) (Fin N) 𝕜)}
    (hH : ∀ᵐ A ∂μ, A.IsHermitian) (E : ℝ) (k : ℕ) :
    localCorrelationMeasure μ E k Set.univ ≤ (N : ℝ≥0∞) ^ k * μ Set.univ := by
  rw [localCorrelationMeasure_univ (Matrix.aemeasurable_orderedEigenvalues hH)]
  refine mul_le_mul' ?_ le_rfl
  exact_mod_cast Nat.descFactorial_le_pow N k

/-- The integral of a bounded function against a local correlation measure of a law of mass
at most `exp (-N)` is at most `C N ^ k exp (-N)`. -/
theorem norm_integral_localCorrelationMeasure_le {N : ℕ} {μ : Measure (Matrix (Fin N) (Fin N) 𝕜)}
    (hH : ∀ᵐ A ∂μ, A.IsHermitian)
    (hμ : μ Set.univ ≤ ENNReal.ofReal (Real.exp (-(N : ℝ)))) (E : ℝ) {k : ℕ}
    {O : (Fin k → ℝ) → ℝ} {C : ℝ} (hC : ∀ y, ‖O y‖ ≤ C) :
    ‖∫ y, O y ∂localCorrelationMeasure μ E k‖ ≤ C * ((N : ℝ) ^ k * Real.exp (-(N : ℝ))) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hfin : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.ofReal_lt_top⟩
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hC)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hC0
  have h1 := (localCorrelationMeasure_univ_le hH E k).trans (mul_le_mul' le_rfl hμ)
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top
    (ENNReal.natCast_ne_top N)) ENNReal.ofReal_ne_top) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2

/-- The `0`-point local correlation measure has the mass of the law: the integral of `1`
against it is the total mass, as a real number (`Measure.real`). For a law of infinite mass both
sides are `0`. -/
theorem integral_one_localCorrelationMeasure_zero {N : ℕ}
    {μ : Measure (Matrix (Fin N) (Fin N) 𝕜)} (h : AEMeasurable Matrix.orderedEigenvalues μ)
    (E : ℝ) : ∫ _, (1 : ℝ) ∂localCorrelationMeasure μ E 0 = μ.real Set.univ := by
  rw [integral_const, smul_eq_mul, mul_one, Measure.real, localCorrelationMeasure_univ h]
  simp [Measure.real]

/-- **Fixed energy universality compares the total masses**: for `k = 0` and the test function
`1` the two integrals are the masses of the laws, so the difference of the masses tends to
`0`. For instance `2⁻¹ • dirac 0` and `3⁻¹ • dirac 0` are not comparable at any energy, and
two sequences of probability laws pass this test trivially. The hypothesis is the
measurability of the ordered eigenvalues, as in `localCorrelationMeasure_univ`.

The masses compared are the real numbers `Measure.real`, which are `0` for a measure of infinite
mass: `∞ • dirac 0` and `0` are comparable although their masses differ. Finite measures, and so
all laws, are compared as the statement reads. -/
theorem HasFixedEnergyUniversality.tendsto_measureReal_univ_sub
    {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜)}
    {ν : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜')} {E : ℝ}
    (h : HasFixedEnergyUniversality μ ν E)
    (hμ : ∀ N, AEMeasurable Matrix.orderedEigenvalues (μ N))
    (hν : ∀ N, AEMeasurable Matrix.orderedEigenvalues (ν N)) :
    Tendsto (fun N : ℕ ↦ (μ N).real Set.univ - (ν N).real Set.univ) atTop (𝓝 0) := by
  have h0 := h 0 (fun _ ↦ 1) continuous_const (HasCompactSupport.of_compactSpace _)
  refine h0.congr fun N ↦ ?_
  rw [integral_one_localCorrelationMeasure_zero (hμ N),
    integral_one_localCorrelationMeasure_zero (hν N)]

/-- **A total mass that decays exponentially makes the comparison automatic**: any two sequences
of measures of total mass at most `exp (-N)`, carried by Hermitian matrices, satisfy fixed
energy universality at every energy, whatever those matrices are. Their `k`-point correlation
measures have total mass at most `N ^ k exp (-N)`.

For example `exp (-N) • dirac 0` and `exp (-N) • dirac (√N • 1)` are comparable at every
energy, while `dirac 0` and `dirac (√N • 1)` are not comparable at the energy `0`
(`not_hasFixedEnergyUniversality_dirac_zero_dirac_sqrt_smul_one` in
`Dyson/Examples/KnownAnswers.lean`). The comparison is not indifferent to the masses in
general: it forces their difference to tend to `0`
(`HasFixedEnergyUniversality.tendsto_measureReal_univ_sub`). -/
theorem hasFixedEnergyUniversality_of_measure_univ_le
    {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜)}
    {ν : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜')}
    (hHμ : ∀ N, ∀ᵐ A ∂μ N, A.IsHermitian) (hHν : ∀ N, ∀ᵐ A ∂ν N, A.IsHermitian)
    (hμ : ∀ N : ℕ, μ N Set.univ ≤ ENNReal.ofReal (Real.exp (-(N : ℝ))))
    (hν : ∀ N : ℕ, ν N Set.univ ≤ ENNReal.ofReal (Real.exp (-(N : ℝ)))) (E : ℝ) :
    HasFixedEnergyUniversality μ ν E := by
  intro k O hO hO'
  obtain ⟨C, hC⟩ := hO'.exists_bound_of_continuous hO
  have hlim : Tendsto (fun N : ℕ ↦ 2 * (C * ((N : ℝ) ^ k * Real.exp (-(N : ℝ))))) atTop
      (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      tendsto_natCast_atTop_atTop).const_mul (2 * C)
    simpa [mul_assoc] using h
  refine squeeze_zero_norm (fun N ↦ ?_) hlim
  calc ‖∫ y, O y ∂localCorrelationMeasure (μ N) E k -
        ∫ y, O y ∂localCorrelationMeasure (ν N) E k‖
      ≤ ‖∫ y, O y ∂localCorrelationMeasure (μ N) E k‖ +
        ‖∫ y, O y ∂localCorrelationMeasure (ν N) E k‖ := norm_sub_le _ _
    _ ≤ C * ((N : ℝ) ^ k * Real.exp (-(N : ℝ))) + C * ((N : ℝ) ^ k * Real.exp (-(N : ℝ))) :=
        add_le_add (norm_integral_localCorrelationMeasure_le (hHμ N) (hμ N) E hC)
          (norm_integral_localCorrelationMeasure_le (hHν N) (hν N) E hC)
    _ = 2 * (C * ((N : ℝ) ^ k * Real.exp (-(N : ℝ)))) := by ring

/-- **Averaged energy universality** at the energy `E` on the scale `N ^ (-1 + ξ)`, for the laws
`μ N` compared with the laws `ν N`: for every `k` and every continuous function `O` with compact
support on `ℝ ^ k`, with `b = N ^ (-1 + ξ)`,

`(2 b)⁻¹ ∫_{E - b}^{E + b} (∫ O ∂ρ_k^{μ N, x} - ∫ O ∂ρ_k^{ν N, x}) dx → 0`.

The points are rescaled by the density at the running energy `x`, as in Erdős–Yau (18.2). Their
(5.2) is a different formula: there the density is frozen at the centre `E` while the energy
runs. The two are not interchanged here. -/
def HasAveragedEnergyUniversality (μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜))
    (ν : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜')) (E ξ : ℝ) : Prop :=
  ∀ (k : ℕ) (O : (Fin k → ℝ) → ℝ), Continuous O → HasCompactSupport O →
    Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) ^ (-1 + ξ))⁻¹ *
      ∫ x in (E - (N : ℝ) ^ (-1 + ξ))..(E + (N : ℝ) ^ (-1 + ξ)),
        (∫ y, O y ∂localCorrelationMeasure (μ N) x k -
          ∫ y, O y ∂localCorrelationMeasure (ν N) x k)) atTop (𝓝 0)

/-- Averaged energy universality is reflexive. -/
theorem HasAveragedEnergyUniversality.refl (μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜))
    (E ξ : ℝ) : HasAveragedEnergyUniversality μ μ E ξ :=
  fun k O _ _ ↦ by simp

/-- Averaged energy universality is symmetric. -/
theorem HasAveragedEnergyUniversality.symm {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜)}
    {ν : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜')} {E ξ : ℝ}
    (h : HasAveragedEnergyUniversality μ ν E ξ) : HasAveragedEnergyUniversality ν μ E ξ :=
  fun k O hO hO' ↦ by
    have h1 := (h k O hO hO').neg
    rw [neg_zero] at h1
    refine h1.congr fun N ↦ ?_
    rw [← mul_neg, ← intervalIntegral.integral_neg]
    simp only [neg_sub]

/-- **Averaged energy universality compares the total masses**: for `k = 0` and the test function
`1` the integrand does not depend on the energy and is the difference of the masses of the laws.
Its average over the window is that difference, whatever the window: this is where the
normalization `(2 b)⁻¹` of the definition is used. The hypothesis and the convention for
infinite masses are those of `HasFixedEnergyUniversality.tendsto_measureReal_univ_sub`. -/
theorem HasAveragedEnergyUniversality.tendsto_measureReal_univ_sub
    {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜)}
    {ν : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜')} {E ξ : ℝ}
    (h : HasAveragedEnergyUniversality μ ν E ξ)
    (hμ : ∀ N, AEMeasurable Matrix.orderedEigenvalues (μ N))
    (hν : ∀ N, AEMeasurable Matrix.orderedEigenvalues (ν N)) :
    Tendsto (fun N : ℕ ↦ (μ N).real Set.univ - (ν N).real Set.univ) atTop (𝓝 0) := by
  have h0 := h 0 (fun _ ↦ 1) continuous_const (HasCompactSupport.of_compactSpace _)
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hb : 0 < (N : ℝ) ^ (-1 + ξ) := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  simp_rw [integral_one_localCorrelationMeasure_zero (hμ N),
    integral_one_localCorrelationMeasure_zero (hν N)]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

/-- **Fixed gap universality** in the bulk, for the laws `μ N` compared with the laws `ν N`: for
every `n`, every continuous function `O` with compact support on `ℝ ^ n` and every `α > 0`,

`𝔼^{μ N} O (gaps after λ j) - 𝔼^{ν N} O (gaps after λ m) → 0`

uniformly in the indices `j` and `m` between `α N` and `(1 - α) N`. The gaps are
`Matrix.rescaledGaps`. The two indices may differ: the law of the gaps is the same throughout
the bulk. So the predicate is not reflexive: `HasFixedGapUniversality μ μ` is a condition on `μ`.
Erdős–Yau (18.6), with the density at the classical location; their (5.3) is the same comparison
with the density at the eigenvalue. Indices start at `0`: the classical location of `λ j` is the
quantile of the semicircle distribution at `(j + 1) / N`. -/
def HasFixedGapUniversality (μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜))
    (ν : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜')) : Prop :=
  ∀ (n : ℕ) (O : (Fin n → ℝ) → ℝ), Continuous O → HasCompactSupport O →
    ∀ α : ℝ, 0 < α → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ j m : ℕ,
      α * N ≤ j → j ≤ (1 - α) * N → α * N ≤ m → m ≤ (1 - α) * N →
        |∫ A, O (A.rescaledGaps n j) ∂μ N - ∫ A, O (A.rescaledGaps n m) ∂ν N| < ε

/-- **Averaged gap universality** in the bulk on the scale `N ^ (-1 + ξ)`, for the laws `μ N`
compared with the laws `ν N`: for every `n`, every continuous function `O` with compact support
on `ℝ ^ n` and every `α > 0`,

`(2 N ^ ξ)⁻¹ ∑_{|j - j₀| ≤ N ^ ξ} (𝔼^{μ N} O (gaps after λ j) - 𝔼^{ν N} O (gaps after λ j)) → 0`

uniformly in the index `j₀` between `α N` and `(1 - α) N`. The same label `j` is used for both
laws, as in Erdős–Yau (18.3), and the gaps are rescaled at the classical location, as in their
(18.6). Their (5.4) is a different formula, which compares with a fixed label of the reference.

The exponent is meant to satisfy `0 < ξ < 1`, and the theorems of Erdős and Yau take it
there. The implication from fixed gap universality
(`HasFixedGapUniversality.hasAveragedGapUniversality`) also covers `ξ = 0`, where the window
has the three labels `j₀ - 1`, `j₀`, `j₀ + 1` and the sum is divided by `2`. For `ξ > 1` the
window is longer than the spectrum and the predicate holds for any two sequences of probability
laws: the gaps after a label `j ≥ N` are `0` for every matrix, so these terms cancel, and the at
most `N` others are bounded and are divided by `2 N ^ ξ`. -/
def HasAveragedGapUniversality (μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜))
    (ν : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜')) (ξ : ℝ) : Prop :=
  ∀ (n : ℕ) (O : (Fin n → ℝ) → ℝ), Continuous O → HasCompactSupport O →
    ∀ α : ℝ, 0 < α → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ j₀ : ℕ,
      α * N ≤ j₀ → j₀ ≤ (1 - α) * N →
        |(2 * (N : ℝ) ^ ξ)⁻¹ *
          ∑ j ∈ Finset.Icc (j₀ - ⌊(N : ℝ) ^ ξ⌋₊) (j₀ + ⌊(N : ℝ) ^ ξ⌋₊),
            (∫ A, O (A.rescaledGaps n j) ∂μ N - ∫ A, O (A.rescaledGaps n j) ∂ν N)| < ε

/-- Averaged gap universality is reflexive: the same label is used for both laws. Fixed gap
universality is not reflexive (`not_hasFixedGapUniversality_dirac_twoLevelDiagonal` in
`Dyson/Examples/KnownAnswers.lean`). -/
theorem HasAveragedGapUniversality.refl (μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜))
    (ξ : ℝ) : HasAveragedGapUniversality μ μ ξ :=
  fun n O _ _ α _ ε hε ↦ Eventually.of_forall fun N j₀ _ _ ↦ by simpa using hε

/-- **Averaged gap universality, with the gaps rescaled by the density at the eigenvalue**, for
one test function `O` of `n` gaps and one margin `α`: for labels `j₀` between `α N` and
`(1 - α) N`, the averages over the window of `N ^ ξ` labels around `j₀` of

`𝔼^{μ N} O (gaps after λ j) - 𝔼^{ν N} O (gaps after λ j)`

tend to `0`, uniformly in `j₀`. The gaps are `Matrix.rescaledGapsAtEigenvalue`, rescaled as in
Erdős–Yau (18.3).

`HasAveragedGapUniversality` quantifies over the test functions and the margins. This predicate
takes them as arguments, so that an exponent `ξ` that depends on them can be stated, as in
Corollary 18.2 of the book.

Like the other predicates of this file it compares what `Matrix.realSpectralMeasure` sees: see
the conventions in the header for matrices that are not Hermitian. -/
def HasAveragedGapUniversalityAtEigenvalue (μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜))
    (ν : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜')) {n : ℕ} (O : (Fin n → ℝ) → ℝ)
    (α ξ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ j₀ : ℕ,
    α * N ≤ j₀ → j₀ ≤ (1 - α) * N →
      |(2 * (N : ℝ) ^ ξ)⁻¹ *
        ∑ j ∈ Finset.Icc (j₀ - ⌊(N : ℝ) ^ ξ⌋₊) (j₀ + ⌊(N : ℝ) ^ ξ⌋₊),
          (∫ A, O (A.rescaledGapsAtEigenvalue n j) ∂μ N -
            ∫ A, O (A.rescaledGapsAtEigenvalue n j) ∂ν N)| < ε

/-- Averaged gap universality with the density at the eigenvalue is reflexive: the predicate
compares two sequences of laws and does not say that either has a limit. -/
theorem HasAveragedGapUniversalityAtEigenvalue.refl
    (μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜)) {n : ℕ} (O : (Fin n → ℝ) → ℝ)
    (α ξ : ℝ) : HasAveragedGapUniversalityAtEigenvalue μ μ O α ξ :=
  fun ε hε ↦ Eventually.of_forall fun N j₀ _ _ ↦ by simpa using hε

private theorem gap_window_bound {ξ : ℝ} (hξ : 0 ≤ ξ) (hξ' : ξ < 1)
    (f : ℕ → ℕ → ℝ)
    (h : ∀ α : ℝ, 0 < α → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ j : ℕ,
      α * N ≤ j → j ≤ (1 - α) * N → |f N j| < ε)
    (α : ℝ) (hα : 0 < α) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ j₀ : ℕ, α * N ≤ j₀ → j₀ ≤ (1 - α) * N →
      |(2 * (N : ℝ) ^ ξ)⁻¹ *
        ∑ j ∈ Finset.Icc (j₀ - ⌊(N : ℝ) ^ ξ⌋₊) (j₀ + ⌊(N : ℝ) ^ ξ⌋₊), f N j| < ε := by
  have h1 := h (α / 2) (by positivity) (ε / 2) (by positivity)
  have h2 : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ ξ ≤ α / 2 * N := by
    have ht : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 - ξ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - ξ)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < α / 2)),
      eventually_gt_atTop 0] with N hN hN0
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
    have hsplit : (N : ℝ) ^ ξ = (N : ℝ) ^ (-(1 - ξ)) * N := by
      rw [← Real.rpow_add_one hNpos.ne']
      congr 1
      ring
    rw [hsplit]
    gcongr
  filter_upwards [h1, h2, eventually_ge_atTop 1] with N hN1 hN2 hN3 j₀ hj₀ hj₀'
  have hpow : 1 ≤ (N : ℝ) ^ ξ := Real.one_le_rpow (by exact_mod_cast hN3) hξ
  have hℓ : (⌊(N : ℝ) ^ ξ⌋₊ : ℝ) ≤ (N : ℝ) ^ ξ := Nat.floor_le (by positivity)
  have hterm : ∀ j ∈ Finset.Icc (j₀ - ⌊(N : ℝ) ^ ξ⌋₊) (j₀ + ⌊(N : ℝ) ^ ξ⌋₊),
      |f N j| ≤ ε / 2 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj1 : (j₀ : ℝ) ≤ j + ⌊(N : ℝ) ^ ξ⌋₊ := by
      have : j₀ ≤ j + ⌊(N : ℝ) ^ ξ⌋₊ := by omega
      exact_mod_cast this
    have hj2 : (j : ℝ) ≤ j₀ + ⌊(N : ℝ) ^ ξ⌋₊ := by exact_mod_cast hj.2
    exact (hN1 j (by linarith) (by linarith)).le
  have hcard : ((Finset.Icc (j₀ - ⌊(N : ℝ) ^ ξ⌋₊) (j₀ + ⌊(N : ℝ) ^ ξ⌋₊)).card : ℝ) ≤
      2 * (N : ℝ) ^ ξ + 1 := by
    have : (Finset.Icc (j₀ - ⌊(N : ℝ) ^ ξ⌋₊) (j₀ + ⌊(N : ℝ) ^ ξ⌋₊)).card ≤
        2 * ⌊(N : ℝ) ^ ξ⌋₊ + 1 := by
      rw [Nat.card_Icc]
      omega
    have h' : ((Finset.Icc (j₀ - ⌊(N : ℝ) ^ ξ⌋₊) (j₀ + ⌊(N : ℝ) ^ ξ⌋₊)).card : ℝ) ≤
        2 * (⌊(N : ℝ) ^ ξ⌋₊ : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hsum : |∑ j ∈ Finset.Icc (j₀ - ⌊(N : ℝ) ^ ξ⌋₊) (j₀ + ⌊(N : ℝ) ^ ξ⌋₊),
      (f N j)| ≤
      (2 * (N : ℝ) ^ ξ + 1) * (ε / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul]
    gcongr
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc (2 * (N : ℝ) ^ ξ)⁻¹ * _ ≤ (2 * (N : ℝ) ^ ξ)⁻¹ * ((2 * (N : ℝ) ^ ξ + 1) * (ε / 2)) := by
        gcongr
    _ < ε := by
        rw [inv_mul_lt_iff₀ (by positivity)]
        nlinarith

/-- Fixed gap universality implies averaged gap universality, on every scale `N ^ (-1 + ξ)` with
`0 ≤ ξ < 1`. -/
theorem HasFixedGapUniversality.hasAveragedGapUniversality
    {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜)}
    {ν : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜')} (h : HasFixedGapUniversality μ ν)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (hξ' : ξ < 1) : HasAveragedGapUniversality μ ν ξ := by
  intro n O hO hO'
  refine gap_window_bound hξ hξ' (fun N j ↦
    (∫ A, O (A.rescaledGaps n j) ∂μ N) - ∫ A, O (A.rescaledGaps n j) ∂ν N) ?_
  intro α hα ε hε
  filter_upwards [h n O hO hO' α hα ε hε] with N hN j hj hj'
  exact hN j j hj hj' hj hj'

/-- A compactly supported continuous test changes uniformly little under a dilation
close to the identity. The vector being tested need not be bounded. -/
theorem _root_.HasCompactSupport.uniform_dilation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {O : E → ℝ} (hs : HasCompactSupport O) (hc : Continuous O)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, |r - 1| < δ → ∀ x : E, |O (r • x) - O x| < ε := by
  obtain ⟨B, hB⟩ := hs.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨d, hd, hu⟩ := Metric.uniformContinuous_iff.mp
    (hs.uniformContinuous_of_continuous hc) ε hε
  let R := |B| + 1
  have hR : 0 < R := by unfold R; positivity
  refine ⟨min (1 / 2) (d / (2 * R)), by positivity, fun r hr x ↦ ?_⟩
  obtain ⟨hr1, hr2⟩ := lt_min_iff.mp hr
  by_cases hx : ‖x‖ ≤ 2 * R
  · rw [← Real.dist_eq]
    apply hu
    rw [dist_eq_norm, show r • x - x = (r - 1) • x by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans_lt
      ((lt_div_iff₀ (by positivity : 0 < 2 * R)).mp hr2)
  have hz (y : E) (hy : R < ‖y‖) : O y = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have : ‖y‖ ≤ B := hB y h
    unfold R at hy
    linarith [le_abs_self B]
  have hr' : 1 / 2 < |r| := by linarith [(abs_lt.mp hr1).1, le_abs_self r]
  have hy : R < ‖r • x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [norm_nonneg x]
  rw [hz _ hy, hz x (by linarith), sub_zero, abs_zero]
  exact hε

private theorem integral_test_close {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    {C ε : ℝ} (hc : 0 < C) (hε : 0 < ε) (bf : ∀ x, ‖f x‖ ≤ C) (bg : ∀ x, ‖g x‖ ≤ C)
    {s : Set Ω} (hs : P s ≤ ENNReal.ofReal (ε / (8 * C)))
    (good : ∀ x, x ∉ s → |f x - g x| ≤ ε / 2) :
    |(∫ x, f x ∂P) - ∫ x, g x ∂P| < ε := by
  have hfi := (integrable_const C (μ := P)).mono' hf.aestronglyMeasurable
    (Eventually.of_forall bf)
  have hgi := (integrable_const C (μ := P)).mono' hg.aestronglyMeasurable
    (Eventually.of_forall bg)
  let t := toMeasurable P s
  have ht : MeasurableSet t := measurableSet_toMeasurable _ _
  have hm : P.real t ≤ ε / (8 * C) := by
    rw [measureReal_def, show t = toMeasurable P s from rfl, measure_toMeasurable]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hs)
  have hi := (integrable_const (2 * C) (μ := P)).indicator ht
  rw [← integral_sub hfi hgi, ← Real.norm_eq_abs]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le
    ((integrable_const (ε / 2)).add hi) (Eventually.of_forall fun x ↦ ?_)) ?_
  · change ‖f x - g x‖ ≤ ε / 2 + t.indicator (fun _ ↦ 2 * C) x
    by_cases hx : x ∈ t
    · rw [Set.indicator_of_mem hx]
      linarith [norm_sub_le (f x) (g x), bf x, bg x]
    · rw [Set.indicator_of_notMem hx, add_zero, Real.norm_eq_abs]
      exact good x fun hh ↦ hx (subset_toMeasurable P s hh)
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hi, integral_const, integral_indicator_const _ ht,
      probReal_univ, one_smul, smul_eq_mul]
    linarith [(le_div_iff₀ (by positivity : 0 < 8 * C)).mp hm]

private theorem gap_integrals_close
    {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℂ)}
    (h : HasBulkEigenvalueConvergence μ) {n : ℕ} {O : (Fin n → ℝ) → ℝ}
    (hO : Continuous O) (hs : HasCompactSupport O) (α : ℝ) (hα : 0 < α)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, α * N ≤ j → j ≤ (1 - α) * N →
      |(∫ A, O (A.rescaledGapsAtEigenvalue n j) ∂μ N) -
        ∫ A, O (A.rescaledGaps n j) ∂μ N| < ε := by
  let a := min (α / 2) (1 / 2)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨c, hc, hρ⟩ := exists_pos_le_semicirclePDFReal_quantile ha (min_le_right _ _)
  obtain ⟨d, hd, hdil⟩ := hs.uniform_dilation hO (half_pos hε)
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hO
  let C := |B| + 1
  have hC : 0 < C := by unfold C; positivity
  have hb (x) : ‖O x‖ ≤ C := (hB x).trans (by unfold C; linarith [le_abs_self B])
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Set.Icc (-3 : ℝ) 3) (continuous_semicirclePDFReal 0 1).continuousOn
  obtain ⟨η, hη, heta⟩ := Metric.uniformContinuousOn_iff.mp hu (d * c) (by positivity)
  let b := min (η / 2) 1
  have hb' : 0 < b := by unfold b; positivity
  have hbig : ∀ᶠ N : ℕ in atTop, (n : ℝ) + 1 ≤ α / 2 * N := by
    exact ((tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hα)).eventually
      (eventually_ge_atTop _))
  filter_upwards [h.2.2 α hα b hb' (ε / (8 * C)) (by positivity), hbig,
    eventually_gt_atTop 0] with N hN hlarge hpos j hj hj'
  have hp : (0 : ℝ) < N := by exact_mod_cast hpos
  have hjn : j + n < N := by
    have : (j : ℝ) + n < N := by nlinarith
    exact_mod_cast this
  let k : Fin N := ⟨j, by omega⟩
  let q := (semicircle 0 1).quantile ((j + 1 : ℝ) / N)
  have hqa : a ≤ ((j + 1 : ℝ) / N) := by
    rw [le_div_iff₀ hp]
    nlinarith [show a ≤ α / 2 from min_le_left _ _]
  have hqb : (j + 1 : ℝ) / N ≤ 1 - a := by
    rw [div_le_iff₀ hp]
    nlinarith [show a ≤ α / 2 from min_le_left _ _]
  have hqc : c ≤ semicirclePDFReal 0 1 q := hρ _ hqa hqb
  have hqp := hc.trans_le hqc
  have hq : |q| ≤ 2 :=
    (abs_quantile_semicircle_le_of_margin ha hqa hqb).trans (sub_le_self _ (by positivity))
  have : IsProbabilityMeasure (μ N) := h.1 N
  have hm (l : Fin N) : AEMeasurable
      (fun A : Matrix (Fin N) (Fin N) ℂ ↦ A.orderedEigenvalues l / √N) (μ N) :=
    ((measurable_pi_apply l).comp_aemeasurable
      (Matrix.aemeasurable_orderedEigenvalues (h.2.1 N))).div_const _
  refine integral_test_close (C := C) ?_ ?_ hC hε (fun _ ↦ hb _) (fun _ ↦ hb _)
    (hN k hj hj') ?_
  · apply hO.measurable.comp_aemeasurable
    apply AEMeasurable.of_eval
    intro i
    simp_rw [Matrix.rescaledGapsAtEigenvalue_apply _ i (show j + i.val + 1 < N by omega)]
    exact (aemeasurable_const.mul
      ((continuous_semicirclePDFReal 0 1).measurable.comp_aemeasurable (hm k))).mul
        ((hm k).sub (hm ⟨j + i + 1, by omega⟩))
  · apply hO.measurable.comp_aemeasurable
    apply AEMeasurable.of_eval
    intro i
    simp_rw [Matrix.rescaledGaps_apply _ i (show j + i.val + 1 < N by omega)]
    exact aemeasurable_const.mul ((hm k).sub (hm ⟨j + i + 1, by omega⟩))
  · intro A hA
    let x := A.orderedEigenvalues k / √N
    have hx : |x - q| ≤ b := le_of_not_gt hA
    have hx1 := abs_le.mp (hx.trans (show b ≤ 1 from min_le_right _ _))
    have hq1 := abs_le.mp hq
    have hx' : x ∈ Set.Icc (-3 : ℝ) 3 := ⟨by linarith, by linarith⟩
    have hq' : q ∈ Set.Icc (-3 : ℝ) 3 := ⟨by linarith, by linarith⟩
    have hdist : dist x q < η := by
      rw [Real.dist_eq]
      exact hx.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hη))
    have hdens := heta x hx' q hq' hdist
    rw [Real.dist_eq] at hdens
    let r := semicirclePDFReal 0 1 x / semicirclePDFReal 0 1 q
    have hr : |r - 1| < d := by
      unfold r
      rw [div_sub_one hqp.ne', abs_div, abs_of_pos hqp, div_lt_iff₀ hqp]
      exact hdens.trans_le (mul_le_mul_of_nonneg_left hqc hd.le)
    have he : A.rescaledGapsAtEigenvalue n j = r • A.rescaledGaps n j := by
      funext i
      rw [Pi.smul_apply, smul_eq_mul,
        Matrix.rescaledGaps_apply _ i (show j + i.val + 1 < N by omega),
        Matrix.rescaledGapsAtEigenvalue_apply _ i (show j + i.val + 1 < N by omega)]
      change ↑N * semicirclePDFReal 0 1 x * _ = r * (↑N * semicirclePDFReal 0 1 q * _)
      unfold r
      field_simp
    rw [he]
    exact (hdil r hr _).le

/-- The two averaged gap comparisons agree if bulk eigenvalues converge to their
classical locations in probability uniformly in the label. No moment bound on gaps is used. -/
theorem HasBulkEigenvalueConvergence.hasAveragedGapUniversality_iff_atEigenvalue
    {μ ν : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℂ)}
    (hμ : HasBulkEigenvalueConvergence μ) (hν : HasBulkEigenvalueConvergence ν)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (hξ1 : ξ < 1) :
    HasAveragedGapUniversality μ ν ξ ↔
      ∀ (n : ℕ) (O : (Fin n → ℝ) → ℝ), Continuous O → HasCompactSupport O →
        ∀ α : ℝ, 0 < α → HasAveragedGapUniversalityAtEigenvalue μ ν O α ξ := by
  have aux (n : ℕ) (O : (Fin n → ℝ) → ℝ) (hO : Continuous O) (hs : HasCompactSupport O)
      (α : ℝ) (hα : 0 < α) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ N : ℕ in atTop, ∀ j₀ : ℕ, α * N ≤ j₀ → j₀ ≤ (1 - α) * N →
        let w := Finset.Icc (j₀ - ⌊(N : ℝ) ^ ξ⌋₊) (j₀ + ⌊(N : ℝ) ^ ξ⌋₊)
        |(2 * (N : ℝ) ^ ξ)⁻¹ * ∑ j ∈ w,
            ((∫ A, O (A.rescaledGapsAtEigenvalue n j) ∂μ N) -
              ∫ A, O (A.rescaledGapsAtEigenvalue n j) ∂ν N) -
          (2 * (N : ℝ) ^ ξ)⁻¹ * ∑ j ∈ w,
            ((∫ A, O (A.rescaledGaps n j) ∂μ N) - ∫ A, O (A.rescaledGaps n j) ∂ν N)| < ε := by
    let f (N j : ℕ) := ((∫ A, O (A.rescaledGapsAtEigenvalue n j) ∂μ N) -
      ∫ A, O (A.rescaledGapsAtEigenvalue n j) ∂ν N) -
      ((∫ A, O (A.rescaledGaps n j) ∂μ N) - ∫ A, O (A.rescaledGaps n j) ∂ν N)
    have hf (a : ℝ) (ha : 0 < a) (e : ℝ) (he : 0 < e) :
        ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, a * N ≤ j → j ≤ (1 - a) * N → |f N j| < e := by
      filter_upwards [gap_integrals_close hμ hO hs a ha _ (half_pos he),
        gap_integrals_close hν hO hs a ha _ (half_pos he)] with N h1 h2 j hj hj'
      unfold f
      rw [abs_lt]
      constructor <;> linarith [abs_lt.mp (h1 j hj hj'), abs_lt.mp (h2 j hj hj')]
    filter_upwards [gap_window_bound hξ hξ1 f hf α hα ε hε] with N hN j hj hj'
    simpa only [f, Finset.sum_sub_distrib, mul_sub] using hN j hj hj'
  constructor
  · intro h n O hO hs α hα ε hε
    filter_upwards [aux n O hO hs α hα _ (half_pos hε),
      h n O hO hs α hα _ (half_pos hε)] with N h1 h2 j hj hj'
    have hd := abs_lt.mp (h1 j hj hj')
    have hb := abs_lt.mp (h2 j hj hj')
    rw [abs_lt]
    constructor <;> linarith only [hd, hb]
  · intro h n O hO hs α hα ε hε
    filter_upwards [aux n O hO hs α hα _ (half_pos hε),
      h n O hO hs α hα _ (half_pos hε)] with N h1 h2 j hj hj'
    have hd := abs_lt.mp (h1 j hj hj')
    have hb := abs_lt.mp (h2 j hj hj')
    rw [abs_lt]
    constructor <;> linarith only [hd, hb]

/-- Under rigidity, averaged gap universality is independent of the rescaling convention. -/
theorem hasAveragedGapUniversality_iff_atEigenvalue
    {μ ν : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℂ)}
    (hμ : HasRigidity μ) (hν : HasRigidity ν) {ξ : ℝ} (hξ : 0 ≤ ξ) (hξ1 : ξ < 1) :
    HasAveragedGapUniversality μ ν ξ ↔
      ∀ (n : ℕ) (O : (Fin n → ℝ) → ℝ), Continuous O → HasCompactSupport O →
        ∀ α : ℝ, 0 < α → HasAveragedGapUniversalityAtEigenvalue μ ν O α ξ :=
  hμ.hasBulkEigenvalueConvergence.hasAveragedGapUniversality_iff_atEigenvalue
    hν.hasBulkEigenvalueConvergence hξ hξ1

/-! ### The sine process -/

/-- The **sine kernel** `S (x) = sin (π x) / (π x)`, with `S (0) = 1`. -/
noncomputable def sineKernel (x : ℝ) : ℝ :=
  Real.sinc (Real.pi * x)

@[simp]
theorem sineKernel_zero : sineKernel 0 = 1 := by
  simp [sineKernel]

theorem sineKernel_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    sineKernel x = Real.sin (Real.pi * x) / (Real.pi * x) :=
  Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx)

theorem sineKernel_neg (x : ℝ) : sineKernel (-x) = sineKernel x := by
  simp [sineKernel, Real.sinc_neg]

/-- The sine kernel is the Fourier transform of the indicator of `[-1/2, 1/2]`. -/
theorem sineKernel_eq_integral_cos (u : ℝ) :
    sineKernel u = ∫ t in (-(1 / 2 : ℝ))..(1 / 2), Real.cos (2 * Real.pi * u * t) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
    norm_num
  · have hc : 2 * Real.pi * u ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hu
    rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) hc, integral_cos,
      sineKernel_of_ne_zero hu, smul_eq_mul]
    have h1 : 2 * Real.pi * u * (1 / 2) = Real.pi * u := by ring
    have h2 : 2 * Real.pi * u * -(1 / 2) = -(Real.pi * u) := by ring
    rw [h1, h2, Real.sin_neg]
    field_simp
    ring

/-- **The matrices of the sine kernel are positive semidefinite**: `S (x i - x j)` is the Gram
matrix of the functions `t ↦ exp (2 π i t x i)` in `L² [-1/2, 1/2]`. -/
theorem posSemidef_sineKernel {k : ℕ} (x : Fin k → ℝ) :
    (Matrix.of fun i j ↦ sineKernel (x i - x j)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [← sineKernel_neg, neg_sub]
  · have hint : ∀ i j, IntervalIntegrable
        (fun t : ℝ ↦ v i * v j * Real.cos (2 * Real.pi * (x i - x j) * t)) volume
          (-(1 / 2)) (1 / 2) :=
      fun i j ↦ (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h1 : star v ⬝ᵥ (Matrix.of (fun i j ↦ sineKernel (x i - x j)) *ᵥ v) =
        ∫ t in (-(1 / 2 : ℝ))..(1 / 2),
          ((∑ i, v i * Real.cos (2 * Real.pi * x i * t)) ^ 2 +
            (∑ i, v i * Real.sin (2 * Real.pi * x i * t)) ^ 2) := by
      have h2 : star v ⬝ᵥ (Matrix.of (fun i j ↦ sineKernel (x i - x j)) *ᵥ v) =
          ∑ i, ∑ j, ∫ t in (-(1 / 2 : ℝ))..(1 / 2),
            v i * v j * Real.cos (2 * Real.pi * (x i - x j) * t) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum,
          Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, sineKernel_eq_integral_cos]
        ring
      rw [h2]
      simp_rw [← intervalIntegral.integral_finsetSum (fun j _ ↦ hint _ j)]
      rw [← intervalIntegral.integral_finsetSum fun i _ ↦ by
        exact (Continuous.intervalIntegrable (by fun_prop) _ _)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hc : 2 * Real.pi * (x i - x j) * t =
          2 * Real.pi * x i * t - 2 * Real.pi * x j * t := by ring
      rw [hc, Real.cos_sub]
      ring
    rw [h1]
    exact intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ by positivity

/-- The determinants in the correlation functions of the sine process are nonnegative. -/
theorem det_sineKernel_nonneg {k : ℕ} (x : Fin k → ℝ) :
    0 ≤ (Matrix.of fun i j ↦ sineKernel (x i - x j)).det :=
  (posSemidef_sineKernel x).det_nonneg

/-- **The `k`-point correlation measure of the sine process**: the measure on `ℝ ^ k` with density
`det (S (x i - x j))`, where `S` is the sine kernel. It is the limit of the local correlation
measures of the GUE in the bulk. Erdős–Yau (4.38).

The kernel is normalized so that the points have density `1` (`sineCorrelationMeasure_one`); it
is `π K (π x)` for the kernel `K (x) = sin x / (π x)`. The determinant is nonnegative
(`det_sineKernel_nonneg`), so `ENNReal.ofReal` does not truncate the density: the kernel is the
Fourier transform of the indicator of `[-1/2, 1/2]` and the matrix is a Gram matrix. -/
noncomputable def sineCorrelationMeasure (k : ℕ) : Measure (Fin k → ℝ) :=
  volume.withDensity fun x ↦
    ENNReal.ofReal (Matrix.det (Matrix.of fun i j ↦ sineKernel (x i - x j)))

/-- The sine kernel vanishes at `1`: two points of the sine process at distance `1` are
uncorrelated to second order, see `det_sineKernel_fin_two`. This fixes the scale of the kernel. -/
theorem sineKernel_one : sineKernel 1 = 0 := by
  rw [sineKernel_of_ne_zero one_ne_zero, mul_one, Real.sin_pi, zero_div]

/-- **The two-point density of the sine process** is `1 - S (x - y) ^ 2`: it vanishes when the
two points coincide and is `1` when they are at distance `1`. -/
theorem det_sineKernel_fin_two (x : Fin 2 → ℝ) :
    Matrix.det (Matrix.of fun i j ↦ sineKernel (x i - x j)) =
      1 - sineKernel (x 0 - x 1) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, sub_self, sineKernel_zero]
  rw [← neg_sub (x 0) (x 1), sineKernel_neg]
  ring

/-- The points of the sine process have density `1`. -/
theorem sineCorrelationMeasure_one : sineCorrelationMeasure 1 = volume := by
  simp [sineCorrelationMeasure]

/-- **The local statistics of the GUE in the bulk are those of the sine process**: for `E` in
`(-2, 2)` the local correlation measures of the GUE at `E` converge to the correlation measures
of the sine process, tested against continuous functions with compact support.
Erdős–Yau (4.38). -/
theorem tendsto_integral_localCorrelationMeasure_gaussianUnitaryEnsemble {E : ℝ} (hE : |E| < 2)
    (k : ℕ) {O : (Fin k → ℝ) → ℝ} (hO : Continuous O) (hO' : HasCompactSupport O) :
    Tendsto (fun N : ℕ ↦ ∫ y, O y ∂localCorrelationMeasure (gaussianUnitaryEnsemble (Fin N)) E k)
      atTop (𝓝 (∫ y, O y ∂sineCorrelationMeasure k)) := by
  sorry

/-! ### Universality for generalized Wigner matrices -/

/-- **Nondegenerate covariance**: the covariance matrix of the real and imaginary parts of every
entry off the diagonal is at least `c` times the identity, that is, `Var (re (w * a)) ≥ c` for
every entry `a` off the diagonal and every complex number `w` of modulus `1`. Erdős–Yau,
Definition 2.1, require this of complex Hermitian generalized Wigner matrices. They write "for
each `i, j`"; the diagonal is left out here because a diagonal entry of a Hermitian matrix is
real, so that the variance in the direction `w = I` is `0` and the condition with `i = j` and
`c > 0` holds for no Hermitian law.

This reading is for a probability measure `μ` whose entries have a finite second moment. For a
measure of another mass, mathlib's variance centres at the integral without dividing by the mass,
and the condition no longer says anything about the covariance of the normalized law: the sum
of the Dirac masses at two matrices with entries `1 + I` and `1 - I` off the diagonal satisfies
it with `c = 2`, and for the normalized law the real part of those entries is constant. For a
probability measure and an entry that is not square integrable, mathlib's variance is `0`, and
the condition with `c > 0` fails.

For a centred entry the variance is the second moment, see
`variance_re_mul_apply_of_integral_eq_zero`. With `c > 0` the condition fails as soon as one entry
off the diagonal is real, see `not_hasNondegenerateCovariance_of_ae_im_eq_zero`. -/
def HasNondegenerateCovariance {n : Type*} (c : ℝ) (μ : Measure (Matrix n n ℂ)) : Prop :=
  ∀ i j, i ≠ j → ∀ w : ℂ, ‖w‖ = 1 → c ≤ Var[fun A ↦ (w * A i j).re; μ]

/-- For a centred entry `a`, the variance of `re (w * a)` is its second moment. -/
theorem variance_re_mul_apply_of_integral_eq_zero {n : Type*} {μ : Measure (Matrix n n ℂ)}
    {i j : n} (hint : Integrable (fun A : Matrix n n ℂ ↦ A i j) μ) (h0 : ∫ A, A i j ∂μ = 0)
    (w : ℂ) :
    Var[fun A ↦ (w * A i j).re; μ] = ∫ A, (w * A i j).re ^ 2 ∂μ := by
  have hm : Measurable fun A : Matrix n n ℂ ↦ (w * A i j).re :=
    Complex.measurable_re.comp (Matrix.measurable_apply.const_mul w)
  refine variance_of_integral_eq_zero hm.aemeasurable ?_
  have h := integral_re (hint.const_mul w)
  simp only [RCLike.re_to_complex] at h
  rw [h, integral_const_mul, h0, mul_zero, Complex.zero_re]

/-- The GUE has nondegenerate covariance, with constant `1 / 2`. -/
theorem hasNondegenerateCovariance_gaussianUnitaryEnsemble {n : Type*} [Fintype n]
    [LinearOrder n] : HasNondegenerateCovariance (1 / 2) (gaussianUnitaryEnsemble n) := by
  intro i j hij w hw
  have hV := hasVarianceProfile_gaussianUnitaryEnsemble (n := n)
  rw [variance_re_mul_apply_of_integral_eq_zero (hV.integrable_apply i j)
    (hV.integral_eq_zero i j)]
  have hm : ∀ v : ℂ, Measurable fun z : ℂ ↦ (v * z).re ^ 2 := fun v ↦ by fun_prop
  rcases lt_or_gt_of_ne hij with h | h
  · rw [← integral_re_mul_sq_stdComplexGaussian hw, ← gaussianUnitaryEnsemble_map_apply_of_lt h,
      integral_map Matrix.measurable_apply.aemeasurable (hm w).aestronglyMeasurable]
  · have hw' : ‖conj w‖ = 1 := by rw [RCLike.norm_conj, hw]
    have hconj : ∀ z : ℂ, (w * conj z).re = (conj w * z).re := fun z ↦ by
      rw [← Complex.conj_re (conj w * z), map_mul, Complex.conj_conj]
    rw [← integral_re_mul_sq_stdComplexGaussian hw']
    have h1 : ∫ A, (w * A i j).re ^ 2 ∂gaussianUnitaryEnsemble n =
        ∫ z, (w * z).re ^ 2 ∂(gaussianUnitaryEnsemble n).map (fun A ↦ A i j) :=
      (integral_map Matrix.measurable_apply.aemeasurable (hm w).aestronglyMeasurable).symm
    rw [h1, gaussianUnitaryEnsemble_map_apply_of_gt h,
      integral_map (by fun_prop) (hm w).aestronglyMeasurable]
    simp_rw [hconj]
    exact le_rfl

/-- A law on matrices with a real entry off the diagonal does not have nondegenerate covariance
with a positive constant. In particular real symmetric matrices are not in the complex Hermitian
class. -/
theorem not_hasNondegenerateCovariance_of_ae_im_eq_zero {n : Type*}
    {μ : Measure (Matrix n n ℂ)} {c : ℝ} (hc : 0 < c) {i j : n} (hij : i ≠ j)
    (h : ∀ᵐ A ∂μ, (A i j).im = 0) : ¬HasNondegenerateCovariance c μ := by
  intro H
  have h1 := H i j hij Complex.I (by simp)
  have h0 : (fun A : Matrix n n ℂ ↦ (Complex.I * A i j).re) =ᵐ[μ] 0 := by
    filter_upwards [h] with A hA
    simp [hA]
  rw [variance_congr h0, variance_zero] at h1
  linarith

/-- **The second moment is not enough**: an entry with a nonzero mean can have second moments
bounded below in every direction and a degenerate covariance. Here the entry is `1 + ε I` with
`ε` a fair sign, for which `𝔼 (re (w * a)) ^ 2 = 1` for every `w` of modulus `1` while `re a` is
constant. This is why the definition is written with the variance. -/
theorem variance_re_one_mul_eq_zero_of_ae_re_eq_one {n : Type*} {μ : Measure (Matrix n n ℂ)}
    [IsProbabilityMeasure μ] {i j : n} (h : ∀ᵐ A ∂μ, (A i j).re = 1) :
    Var[fun A ↦ ((1 : ℂ) * A i j).re; μ] = 0 := by
  have h0 : (fun A : Matrix n n ℂ ↦ ((1 : ℂ) * A i j).re) =ᵐ[μ] fun _ ↦ 1 := by
    filter_upwards [h] with A hA
    simp [hA]
  have h1 := variance_add_const (μ := μ) (X := (0 : Matrix n n ℂ → ℝ))
    aestronglyMeasurable_zero 1
  rw [variance_zero] at h1
  rw [variance_congr h0, ← h1]
  simp

/-! ### A bound on one moment of the entries -/

/-- `HasMomentBound q K μ`: under `μ`, every entry `a` of the matrix satisfies `𝔼 |a| ^ q ≤ K`.
With the same `q` and `K` for a whole sequence of laws, and `q = 4 + ε`, this is the moment
condition of the universality theorems of Erdős and Yau.

The moment is an integral in `ℝ≥0∞`, so that an entry whose `q`-th power is not integrable does
not satisfy the condition, and the bound `K` is a nonnegative real number. With a real `K`
turned into `ENNReal.ofReal K`, a negative bound would be read as `0` and the predicate would
hold for the zero matrix with `K = -1`.

Compare `HasMomentBounds`, the condition of the local law, which bounds the moments of every
natural order. For a probability law it gives a bound on the moment of every order `q ≥ 0`, in
particular of the order `4 + ε` used in this file (`HasMomentBounds.hasMomentBound`), so it is
the stronger hypothesis there, and it is not what the universality theorems ask for. It says
nothing of the orders `q < 0`, which this definition allows. -/
def HasMomentBound {n : Type*} {𝕜 : Type*} [RCLike 𝕜] (q : ℝ) (K : ℝ≥0)
    (μ : Measure (Matrix n n 𝕜)) : Prop :=
  ∀ i j : n, ∫⁻ A, ‖A i j‖ₑ ^ q ∂μ ≤ K

theorem hasMomentBound_iff {n : Type*} {𝕜 : Type*} [RCLike 𝕜] {q : ℝ} {K : ℝ≥0}
    {μ : Measure (Matrix n n 𝕜)} :
    HasMomentBound q K μ ↔ ∀ i j : n, ∫⁻ A, ‖A i j‖ₑ ^ q ∂μ ≤ K :=
  Iff.rfl

/-- Under `HasMomentBound q K μ` with `q ≥ 0`, the usual inequality between real numbers holds:
`𝔼 |a| ^ q ≤ K` for every entry `a`. -/
theorem HasMomentBound.integral_le {n : Type*} {𝕜 : Type*} [RCLike 𝕜] {q : ℝ} {K : ℝ≥0}
    {μ : Measure (Matrix n n 𝕜)} (h : HasMomentBound q K μ) (hq : 0 ≤ q) (i j : n) :
    ∫ A, ‖A i j‖ ^ q ∂μ ≤ K := by
  have hm : Measurable fun A : Matrix n n 𝕜 ↦ ‖A i j‖ ^ q :=
    (Matrix.measurable_apply.norm).pow_const q
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun A ↦ by positivity)
    hm.aestronglyMeasurable]
  have hpow : ∀ A : Matrix n n 𝕜, ENNReal.ofReal (‖A i j‖ ^ q) = ‖A i j‖ₑ ^ q := fun A ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq]
  simp_rw [hpow]
  exact ENNReal.toReal_le_coe_of_le_coe (h i j)

/-- **Bounds on all moments of natural order bound every moment of nonnegative order**, for a
probability law: `𝔼 |a| ^ q ≤ 1 + 𝔼 |a| ^ m` with `m = ⌈q⌉`. In particular `HasMomentBounds`,
the hypothesis of the local law, gives `HasMomentBound (4 + ε) K`, the hypothesis of the
universality theorems, with a `K` that depends only on the bounds. For `q < 0` there is no such
implication: an entry uniform on `(0, 1)` has all its moments of natural order at most `1` and
an infinite moment of order `-1`. -/
theorem HasMomentBounds.hasMomentBound {n : Type*} {𝕜 : Type*} [RCLike 𝕜] {M : ℕ → ℝ}
    {μ : Measure (Matrix n n 𝕜)} [IsProbabilityMeasure μ] (h : HasMomentBounds M μ) {q : ℝ}
    (hq : 0 ≤ q) : HasMomentBound q (1 + (M ⌈q⌉₊).toNNReal) μ := by
  intro i j
  set m : ℕ := ⌈q⌉₊ with hm
  have hqm : q ≤ m := Nat.le_ceil q
  have hmeas : Measurable fun A : Matrix n n 𝕜 ↦ ‖A i j‖ := Matrix.measurable_apply.norm
  have hpt : ∀ A : Matrix n n 𝕜, ‖A i j‖ₑ ^ q ≤ 1 + ‖A i j‖ₑ ^ (m : ℝ) := fun A ↦ by
    rcases le_total ‖A i j‖ₑ 1 with h1 | h1
    · exact (ENNReal.rpow_le_one h1 hq).trans le_self_add
    · exact (ENNReal.rpow_le_rpow_of_exponent_le h1 hqm).trans le_add_self
  have hint : Integrable (fun A : Matrix n n 𝕜 ↦ ‖A i j‖ ^ m) μ := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · simp [h0]
    · exact (h m i j).1.integrable_norm_pow h0.ne'
  have hpow : ∫⁻ A, ‖A i j‖ₑ ^ (m : ℝ) ∂μ = ENNReal.ofReal (∫ A, ‖A i j‖ ^ m ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun A ↦ by positivity)]
    refine lintegral_congr fun A ↦ ?_
    rw [ENNReal.rpow_natCast, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  calc ∫⁻ A, ‖A i j‖ₑ ^ q ∂μ ≤ ∫⁻ A, (1 + ‖A i j‖ₑ ^ (m : ℝ)) ∂μ := lintegral_mono hpt
    _ = 1 + ∫⁻ A, ‖A i j‖ₑ ^ (m : ℝ) ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
    _ ≤ 1 + ENNReal.ofReal (M m) := by
        rw [hpow]
        gcongr
        exact (h m i j).2
    _ = ((1 + (M m).toNNReal : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_add, ENNReal.coe_one]
        rfl

/-- A probability law on matrices whose entries have absolute value `1` has every moment of
every entry bounded by `1`. -/
theorem hasMomentBound_one_of_ae_norm_eq_one {n : Type*} {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure (Matrix n n 𝕜)} [IsProbabilityMeasure μ] (h : ∀ i j, ∀ᵐ A ∂μ, ‖A i j‖ = 1)
    (q : ℝ) : HasMomentBound q 1 μ := fun i j ↦ by
  have h1 : (fun A : Matrix n n 𝕜 ↦ ‖A i j‖ₑ ^ q) =ᵐ[μ] fun _ ↦ 1 := by
    filter_upwards [h i j] with A hA
    rw [← ofReal_norm, hA, ENNReal.ofReal_one, ENNReal.one_rpow]
  rw [lintegral_congr_ae h1]
  simp

section Wigner

variable {c C c' ε : ℝ} {K : ℝ≥0}

/-- **Averaged energy universality for real symmetric generalized Wigner matrices** with
bounded moments of order `4 + ε`: at every energy of the bulk and on every scale `N ^ (-1 + ξ)`,
the local statistics are those of the GOE. Erdős–Yau, Theorem 18.1. -/
theorem hasAveragedEnergyUniversality_of_isGeneralizedWigner_real
    {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℝ)} (hc : 0 < c)
    (hμ : ∀ N, IsGeneralizedWigner c C (μ N)) (hε : 0 < ε)
    (hK : ∀ N, HasMomentBound (4 + ε) K (μ N))
    {E : ℝ} (hE : |E| < 2) {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 1) :
    HasAveragedEnergyUniversality μ (fun N ↦ gaussianOrthogonalEnsemble (Fin N)) E ξ := by
  sorry

/-- **Averaged energy universality for complex Hermitian generalized Wigner matrices** with
bounded moments of order `4 + ε`: at every energy of the bulk and on every scale `N ^ (-1 + ξ)`,
the local statistics are those of the GUE. Erdős–Yau, Theorem 18.1. -/
theorem hasAveragedEnergyUniversality_of_isGeneralizedWigner_complex
    {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℂ)} (hc : 0 < c)
    (hμ : ∀ N, IsGeneralizedWigner c C (μ N)) (hc' : 0 < c')
    (hμ' : ∀ N, HasNondegenerateCovariance c' (μ N)) (hε : 0 < ε)
    (hK : ∀ N, HasMomentBound (4 + ε) K (μ N))
    {E : ℝ} (hE : |E| < 2) {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 1) :
    HasAveragedEnergyUniversality μ (fun N ↦ gaussianUnitaryEnsemble (Fin N)) E ξ := by
  sorry

/-- **Fixed energy universality for real symmetric generalized Wigner matrices** with bounded
moments of order `4 + ε`: at every energy of the bulk the local statistics are those of the GOE.
Erdős–Yau, Theorem 18.3. -/
theorem hasFixedEnergyUniversality_of_isGeneralizedWigner_real
    {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℝ)} (hc : 0 < c)
    (hμ : ∀ N, IsGeneralizedWigner c C (μ N)) (hε : 0 < ε)
    (hK : ∀ N, HasMomentBound (4 + ε) K (μ N))
    {E : ℝ} (hE : |E| < 2) :
    HasFixedEnergyUniversality μ (fun N ↦ gaussianOrthogonalEnsemble (Fin N)) E := by
  sorry

/-- **Fixed energy universality for complex Hermitian generalized Wigner matrices** with bounded
moments of order `4 + ε`: at every energy of the bulk the local statistics are those of the GUE.
Erdős–Yau, Theorem 18.3. -/
theorem hasFixedEnergyUniversality_of_isGeneralizedWigner_complex
    {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℂ)} (hc : 0 < c)
    (hμ : ∀ N, IsGeneralizedWigner c C (μ N)) (hc' : 0 < c')
    (hμ' : ∀ N, HasNondegenerateCovariance c' (μ N)) (hε : 0 < ε)
    (hK : ∀ N, HasMomentBound (4 + ε) K (μ N))
    {E : ℝ} (hE : |E| < 2) :
    HasFixedEnergyUniversality μ (fun N ↦ gaussianUnitaryEnsemble (Fin N)) E := by
  sorry

/-- **Averaged gap universality for real symmetric generalized Wigner matrices** with bounded
moments of order `4 + ε`: the gaps between eigenvalues in the bulk, averaged over `N ^ ξ`
consecutive indices, have the law they have for the GOE. Erdős–Yau, Corollary 18.2.

The statement here differs from the corollary as printed in two ways. The book rescales the gaps
by the density at the eigenvalue itself; here it is the density at the classical location (see
`Matrix.rescaledGaps`). And the book takes `ξ` small; here `0 < ξ < 1`. Neither change is in the
book. The transfer theorem here needs bulk eigenvalue convergence and compares the same
exponent on both sides. It does not establish this statement from the printed one. -/
theorem hasAveragedGapUniversality_of_isGeneralizedWigner_real
    {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℝ)} (hc : 0 < c)
    (hμ : ∀ N, IsGeneralizedWigner c C (μ N)) (hε : 0 < ε)
    (hK : ∀ N, HasMomentBound (4 + ε) K (μ N))
    {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 1) :
    HasAveragedGapUniversality μ (fun N ↦ gaussianOrthogonalEnsemble (Fin N)) ξ := by
  sorry

/-- **Averaged gap universality for complex Hermitian generalized Wigner matrices** with bounded
moments of order `4 + ε`: the gaps between eigenvalues in the bulk, averaged over `N ^ ξ`
consecutive indices, have the law they have for the GUE. Erdős–Yau, Corollary 18.2.

The statement here differs from the corollary as printed in two ways. The book rescales the gaps
by the density at the eigenvalue itself; here it is the density at the classical location (see
`Matrix.rescaledGaps`). And the book takes `ξ` small; here `0 < ξ < 1`. Neither change is in the
book. The transfer theorem here needs bulk eigenvalue convergence and compares the same
exponent on both sides. It does not establish this statement from the printed one. -/
theorem hasAveragedGapUniversality_of_isGeneralizedWigner_complex
    {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℂ)} (hc : 0 < c)
    (hμ : ∀ N, IsGeneralizedWigner c C (μ N)) (hc' : 0 < c')
    (hμ' : ∀ N, HasNondegenerateCovariance c' (μ N)) (hε : 0 < ε)
    (hK : ∀ N, HasMomentBound (4 + ε) K (μ N))
    {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 1) :
    HasAveragedGapUniversality μ (fun N ↦ gaussianUnitaryEnsemble (Fin N)) ξ := by
  sorry

/-- **Averaged gap universality for real symmetric generalized Wigner matrices, with the
rescaling of the source**, Erdős–Yau, Corollary 18.2: the gaps are rescaled by the density at
the eigenvalue, and the exponent `ξ > 0` is small.

The quantifiers are in the order of the book: "let `O` be a test function of `n` variables; fix
small positive constants `ξ`, `α`; then for any integer `j₀` between `α N` and `(1 - α) N`".
For every test function and every margin `α > 0` there is `ξ₀ > 0` such that the comparison
holds for `0 < ξ < ξ₀`. The threshold may depend on the test function, on `α` and on the
sequence of laws.

A larger exponent follows from a smaller one, for the same rescaling: cut the window of
`N ^ η` labels into windows of `N ^ ξ` labels, each controlled uniformly in its centre for a
slightly smaller margin, with a remainder of at most `2 N ^ ξ` labels, each contributing at
most `2 sup |O|`. This is not formalized.

`hasAveragedGapUniversality_of_isGeneralizedWigner_real` is the variant with the density at the
classical location and every `0 < ξ < 1`. -/
theorem exists_hasAveragedGapUniversalityAtEigenvalue_of_isGeneralizedWigner_real
    {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℝ)} (hc : 0 < c)
    (hμ : ∀ N, IsGeneralizedWigner c C (μ N)) (hε : 0 < ε)
    (hK : ∀ N, HasMomentBound (4 + ε) K (μ N)) {n : ℕ} {O : (Fin n → ℝ) → ℝ}
    (hO : Continuous O) (hO' : HasCompactSupport O) {α : ℝ} (hα : 0 < α) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ < ξ₀ →
      HasAveragedGapUniversalityAtEigenvalue μ (fun N ↦ gaussianOrthogonalEnsemble (Fin N))
        O α ξ := by
  sorry

/-- **Averaged gap universality for complex Hermitian generalized Wigner matrices, with the
rescaling of the source**, Erdős–Yau, Corollary 18.2: the gaps are rescaled by the density at
the eigenvalue, and the exponent `ξ > 0` is small, with the quantifiers in the order of the
book, as in the real case.

`hasAveragedGapUniversality_of_isGeneralizedWigner_complex` is the variant with the density at
the classical location and every `0 < ξ < 1`. -/
theorem exists_hasAveragedGapUniversalityAtEigenvalue_of_isGeneralizedWigner_complex
    {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℂ)} (hc : 0 < c)
    (hμ : ∀ N, IsGeneralizedWigner c C (μ N)) (hc' : 0 < c')
    (hμ' : ∀ N, HasNondegenerateCovariance c' (μ N)) (hε : 0 < ε)
    (hK : ∀ N, HasMomentBound (4 + ε) K (μ N)) {n : ℕ} {O : (Fin n → ℝ) → ℝ}
    (hO : Continuous O) (hO' : HasCompactSupport O) {α : ℝ} (hα : 0 < α) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ < ξ₀ →
      HasAveragedGapUniversalityAtEigenvalue μ (fun N ↦ gaussianUnitaryEnsemble (Fin N))
        O α ξ := by
  sorry

/-- **Fixed gap universality for real symmetric generalized Wigner matrices** with
subexponential tails: every gap between eigenvalues in the bulk has the law it has for the GOE,
and that law is the same throughout the bulk. Erdős–Yau, Theorem 18.4. -/
theorem hasFixedGapUniversality_of_isGeneralizedWigner_real
    {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℝ)} (hc : 0 < c)
    (hμ : ∀ N, IsGeneralizedWigner c C (μ N)) {ϑ : ℝ} (hϑ : 0 < ϑ)
    (hμ'' : ∀ N, HasSubexponentialTails ϑ (μ N)) :
    HasFixedGapUniversality μ (fun N ↦ gaussianOrthogonalEnsemble (Fin N)) := by
  sorry

/-- **Fixed gap universality for complex Hermitian generalized Wigner matrices** with
subexponential tails: every gap between eigenvalues in the bulk has the law it has for the GUE,
and that law is the same throughout the bulk. Erdős–Yau, Theorem 18.4. -/
theorem hasFixedGapUniversality_of_isGeneralizedWigner_complex
    {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℂ)} (hc : 0 < c)
    (hμ : ∀ N, IsGeneralizedWigner c C (μ N)) (hc' : 0 < c')
    (hμ' : ∀ N, HasNondegenerateCovariance c' (μ N)) {ϑ : ℝ} (hϑ : 0 < ϑ)
    (hμ'' : ∀ N, HasSubexponentialTails ϑ (μ N)) :
    HasFixedGapUniversality μ (fun N ↦ gaussianUnitaryEnsemble (Fin N)) := by
  sorry

/-- **The Wigner–Dyson–Mehta conjecture in the bulk, for the complex Hermitian class, at fixed
energy**: for complex Hermitian generalized Wigner matrices with bounded moments of order `4 + ε`
and every energy `E` in `(-2, 2)`, the local correlation measures at `E` converge to those of the
sine process. -/
theorem tendsto_integral_localCorrelationMeasure_of_isGeneralizedWigner
    {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℂ)} (hc : 0 < c)
    (hμ : ∀ N, IsGeneralizedWigner c C (μ N)) (hc' : 0 < c')
    (hμ' : ∀ N, HasNondegenerateCovariance c' (μ N)) (hε : 0 < ε)
    (hK : ∀ N, HasMomentBound (4 + ε) K (μ N))
    {E : ℝ} (hE : |E| < 2) (k : ℕ) {O : (Fin k → ℝ) → ℝ} (hO : Continuous O)
    (hO' : HasCompactSupport O) :
    Tendsto (fun N : ℕ ↦ ∫ y, O y ∂localCorrelationMeasure (μ N) E k) atTop
      (𝓝 (∫ y, O y ∂sineCorrelationMeasure k)) := by
  have h1 := hasFixedEnergyUniversality_of_isGeneralizedWigner_complex hc hμ hc' hμ' hε hK hE
    k O hO hO'
  have h2 := tendsto_integral_localCorrelationMeasure_gaussianUnitaryEnsemble hE k hO hO'
  simpa using h1.add h2

end Wigner

end ProbabilityTheory
