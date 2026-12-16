/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.Ensemble.Beta
public import Dyson.Ensemble.Gaussian
public import Dyson.Universality.EigenvalueCorrelation

/-!
# The joint law of the eigenvalues of the Gaussian ensembles

The eigenvalues of `A / √N`, for `A` in the Gaussian orthogonal or unitary ensemble of size `N`,
have joint density proportional to

`∏ i < j, |λ j - λ i| ^ β * exp (-(β N / 4) ∑ i, λ i ^ 2)`

with `β = 1` for the GOE and `β = 2` for the GUE. This is the Gaussian β-ensemble of
`Dyson/Ensemble/Beta.lean`. The β-ensemble is a law on labelled configurations and the eigenvalues
of a matrix have no labels, so the statement is: the eigenvalues in increasing order have the law
of the points of the β-ensemble in increasing order.

**The two theorems are stated and not proved.** They are classical (the Weyl integration
formula); what is proved here is what follows from them.

## Main statements

* `ProbabilityTheory.gaussianOrthogonalEnsemble_map_orderedEigenvalues`,
  `ProbabilityTheory.gaussianUnitaryEnsemble_map_orderedEigenvalues`: the joint law of the
  eigenvalues of the GOE and of the GUE. Erdős–Yau (4.4); Anderson–Guionnet–Zeitouni,
  Theorem 2.5.2.

## Main results

* `ProbabilityTheory.map_eigenvalueCorrelationMeasure_of_map_orderedEigenvalues_eq`: if the ordered
  eigenvalues of `A / √N` have the law of the ordered points of `P`, then the correlation measures
  of the eigenvalues of `A / √N` are those of `P`.
* `ProbabilityTheory.lintegral_of_map_orderedEigenvalues_eq`: and the mean of a symmetric function
  of the eigenvalues is its integral against `P`.
* `ProbabilityTheory.map_eigenvalueCorrelationMeasure_gaussianOrthogonalEnsemble`,
  `ProbabilityTheory.map_eigenvalueCorrelationMeasure_gaussianUnitaryEnsemble`: the correlation
  measures of the eigenvalues of the GOE and of the GUE are those of the Gaussian β-ensembles.
  They depend on the two statements above.

## Conventions

* The GOE and GUE have variance `1` off the diagonal as in Anderson–Guionnet–Zeitouni,
  Section 2.5.1. Their Theorem 2.5.2 gives the density of the ordered eigenvalues of `A`.
  Scaling by `1 / √N` changes the Gaussian factor to `exp (-(β N / 4) ∑ i, λ i ^ 2)` for
  the eigenvalues of `A / √N`, as in Erdős–Yau (4.4).
* Invariant ensembles with a general potential, Erdős–Yau (4.2), are not defined in this library:
  they need the flat measure on Hermitian matrices.

## Unproved statements

The following are stated here and their proofs are `sorry`:
* `ProbabilityTheory.gaussianOrthogonalEnsemble_map_orderedEigenvalues`
* `ProbabilityTheory.gaussianUnitaryEnsemble_map_orderedEigenvalues`

## References

* Erdős, Yau, *A dynamical approach to random matrix theory*, Section 4.1.
* Anderson, Guionnet, Zeitouni, *An introduction to random matrices*, Section 2.5.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-! ### From the law of the ordered eigenvalues to symmetric statistics -/

/-- If the eigenvalues of `A / √N` in increasing order have the law of the points of `P` in
increasing order, then the correlation measures of the eigenvalues of `A / √N` are the correlation
measures of `P`. -/
theorem map_eigenvalueCorrelationMeasure_of_map_orderedEigenvalues_eq {𝕜 : Type*} [RCLike 𝕜]
    {N : ℕ} {μ : Measure (Matrix (Fin N) (Fin N) 𝕜)} (hμ : ∀ᵐ A ∂μ, A.IsHermitian)
    {P : Measure (Fin N → ℝ)}
    (h : μ.map (fun A i ↦ A.orderedEigenvalues i / √N) = P.map fun x ↦ x ∘ Tuple.sort x)
    (k : ℕ) :
    (eigenvalueCorrelationMeasure μ k).map (fun y i ↦ y i / √N) = correlationMeasure P k := by
  have hg : Measurable fun t : ℝ ↦ t / √(N : ℝ) := by fun_prop
  have hgι : Measurable fun (x : Fin N → ℝ) i ↦ x i / √(N : ℝ) :=
    measurable_pi_iff.2 fun i ↦ hg.comp (measurable_pi_apply i)
  rw [eigenvalueCorrelationMeasure, ← correlationMeasure_map hg,
    AEMeasurable.map_map_of_aemeasurable hgι.aemeasurable
      (Matrix.aemeasurable_orderedEigenvalues hμ)]
  have h' : μ.map ((fun (x : Fin N → ℝ) i ↦ x i / √(N : ℝ)) ∘ Matrix.orderedEigenvalues) =
      P.map fun x ↦ x ∘ Tuple.sort x := h
  rw [h']
  exact correlationMeasure_map_of_forall_exists_perm measurable_comp_sort
    fun x ↦ ⟨Tuple.sort x, rfl⟩

/-- If the eigenvalues of `A / √N` in increasing order have the law of the points of `P` in
increasing order, then the mean of a symmetric function of the eigenvalues is its integral
against `P`. -/
theorem lintegral_of_map_orderedEigenvalues_eq {𝕜 : Type*} [RCLike 𝕜]
    {N : ℕ} {μ : Measure (Matrix (Fin N) (Fin N) 𝕜)} (hμ : ∀ᵐ A ∂μ, A.IsHermitian)
    {P : Measure (Fin N → ℝ)}
    (h : μ.map (fun A i ↦ A.orderedEigenvalues i / √N) = P.map fun x ↦ x ∘ Tuple.sort x)
    {f : (Fin N → ℝ) → ℝ≥0∞} (hf : Measurable f)
    (hsymm : ∀ x (σ : Equiv.Perm (Fin N)), f (x ∘ σ) = f x) :
    ∫⁻ A, f (fun i ↦ A.orderedEigenvalues i / √N) ∂μ = ∫⁻ x, f x ∂P := by
  have hgι : Measurable fun (x : Fin N → ℝ) i ↦ x i / √(N : ℝ) :=
    measurable_pi_iff.2 fun i ↦ by fun_prop
  have hae : AEMeasurable
      (fun (A : Matrix (Fin N) (Fin N) 𝕜) i ↦ A.orderedEigenvalues i / √N) μ :=
    hgι.comp_aemeasurable (Matrix.aemeasurable_orderedEigenvalues hμ)
  rw [← lintegral_map' hf.aemeasurable hae, h, lintegral_map hf measurable_comp_sort]
  exact lintegral_congr fun x ↦ hsymm x _

/-! ### The Gaussian ensembles -/

/-- **The joint law of the eigenvalues of the GOE**: the eigenvalues of `A / √N` in increasing
order have the law of the points of the Gaussian β-ensemble with `β = 1` in increasing order.
Erdős–Yau (4.4); Anderson–Guionnet–Zeitouni, Theorem 2.5.2. -/
theorem gaussianOrthogonalEnsemble_map_orderedEigenvalues (N : ℕ) :
    (gaussianOrthogonalEnsemble (Fin N)).map (fun A i ↦ A.orderedEigenvalues i / √N) =
      (gaussianBetaEnsemble 1 N).map fun x ↦ x ∘ Tuple.sort x := by
  sorry

/-- **The joint law of the eigenvalues of the GUE**: the eigenvalues of `A / √N` in increasing
order have the law of the points of the Gaussian β-ensemble with `β = 2` in increasing order.
Erdős–Yau (4.4); Anderson–Guionnet–Zeitouni, Theorem 2.5.2. -/
theorem gaussianUnitaryEnsemble_map_orderedEigenvalues (N : ℕ) :
    (gaussianUnitaryEnsemble (Fin N)).map (fun A i ↦ A.orderedEigenvalues i / √N) =
      (gaussianBetaEnsemble 2 N).map fun x ↦ x ∘ Tuple.sort x := by
  sorry

/-- The correlation measures of the eigenvalues of the GOE divided by `√N` are those of the
Gaussian β-ensemble with `β = 1`. -/
theorem map_eigenvalueCorrelationMeasure_gaussianOrthogonalEnsemble (N k : ℕ) :
    (eigenvalueCorrelationMeasure (gaussianOrthogonalEnsemble (Fin N)) k).map
      (fun y i ↦ y i / √N) = correlationMeasure (gaussianBetaEnsemble 1 N) k :=
  map_eigenvalueCorrelationMeasure_of_map_orderedEigenvalues_eq
    hasVarianceProfile_gaussianOrthogonalEnsemble.isHermitian
    (gaussianOrthogonalEnsemble_map_orderedEigenvalues N) k

/-- The correlation measures of the eigenvalues of the GUE divided by `√N` are those of the
Gaussian β-ensemble with `β = 2`. -/
theorem map_eigenvalueCorrelationMeasure_gaussianUnitaryEnsemble (N k : ℕ) :
    (eigenvalueCorrelationMeasure (gaussianUnitaryEnsemble (Fin N)) k).map
      (fun y i ↦ y i / √N) = correlationMeasure (gaussianBetaEnsemble 2 N) k :=
  map_eigenvalueCorrelationMeasure_of_map_orderedEigenvalues_eq
    hasVarianceProfile_gaussianUnitaryEnsemble.isHermitian
    (gaussianUnitaryEnsemble_map_orderedEigenvalues N) k

end ProbabilityTheory
