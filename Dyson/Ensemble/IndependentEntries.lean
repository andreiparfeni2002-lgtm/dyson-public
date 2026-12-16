/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.Ensemble.Gaussian

/-!
# Random matrices with independent entries

This file is about random matrices, square or rectangular, all of whose entries are independent,
with no symmetry. They are the data matrices of sample covariance matrices and the matrices of
the circular law.

## Main definitions

* `ProbabilityTheory.HasIndependentStandardizedEntries μ`: under `μ` the entries of the matrix are
  independent and centred with variance `1`.
* `ProbabilityTheory.independentEnsemble ν`: the law of the matrix whose entries are independent
  with laws `ν (i, j)`.
* `ProbabilityTheory.realGinibreEnsemble m n`, `ProbabilityTheory.complexGinibreEnsemble m n`:
  independent standard real, respectively complex, Gaussian entries.

## Main results

* `ProbabilityTheory.hasIndependentStandardizedEntries_independentEnsemble`: the construction has
  independent entries, when the laws `ν p` are centred with variance `1`.
* `ProbabilityTheory.hasIndependentStandardizedEntries_realGinibreEnsemble`,
  `ProbabilityTheory.hasIndependentStandardizedEntries_complexGinibreEnsemble`.

## Conventions

The entries have variance `1`, as for Wigner matrices. They need not be identically
distributed, and no moment beyond the second is assumed.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {m n : Type*} {𝕜 : Type*} [RCLike 𝕜]

/-- `HasIndependentStandardizedEntries μ` says that `μ` is the law of a random matrix whose
entries are independent and standardized: square integrable, of mean `0` and variance `1`.

The name carries all three requirements on purpose. Independence alone does not give the
theorems that take this predicate as a hypothesis: the Marchenko–Pastur law needs the centring
and the normalization of the variance as much as the independence. -/
structure HasIndependentStandardizedEntries (μ : Measure (Matrix m n 𝕜)) : Prop where
  /-- The entries are independent. -/
  iIndepFun : iIndepFun (fun (p : m × n) (A : Matrix m n 𝕜) ↦ A p.1 p.2) μ
  /-- The entries are square integrable. -/
  memLp : ∀ i j, MemLp (fun A : Matrix m n 𝕜 ↦ A i j) 2 μ
  /-- The entries are centred. -/
  integral_eq_zero : ∀ i j, ∫ A, A i j ∂μ = 0
  /-- The entries have variance `1`. -/
  integral_norm_sq : ∀ i j, ∫ A, ‖A i j‖ ^ 2 ∂μ = 1

theorem HasIndependentStandardizedEntries.isProbabilityMeasure {μ : Measure (Matrix m n 𝕜)}
    (h : HasIndependentStandardizedEntries μ) : IsProbabilityMeasure μ :=
  h.iIndepFun.isProbabilityMeasure

variable [Fintype m] [Fintype n]

/-- The law of the random matrix whose entries are independent, the entry `(i, j)` having law
`ν (i, j)`. -/
noncomputable def independentEnsemble (ν : m × n → Measure 𝕜) [∀ p, SigmaFinite (ν p)] :
    Measure (Matrix m n 𝕜) :=
  (Measure.pi ν).map fun g ↦ Matrix.of fun i j ↦ g (i, j)

omit [Fintype m] [Fintype n] in
theorem measurable_of_uncurry :
    Measurable fun g : m × n → 𝕜 ↦ (Matrix.of fun i j ↦ g (i, j) : Matrix m n 𝕜) :=
  Measurable.of_eval_matrix _ fun _ _ ↦ measurable_pi_apply _

variable {ν : m × n → Measure 𝕜}

instance [∀ p, IsProbabilityMeasure (ν p)] : IsProbabilityMeasure (independentEnsemble ν) := by
  unfold independentEnsemble
  infer_instance

/-- The entry `(i, j)` of the ensemble has law `ν (i, j)`. -/
theorem independentEnsemble_map_apply [∀ p, IsProbabilityMeasure (ν p)] (i : m) (j : n) :
    (independentEnsemble ν).map (fun A ↦ A i j) = ν (i, j) := by
  rw [independentEnsemble, Measure.map_map Matrix.measurable_apply measurable_of_uncurry]
  exact (measurePreserving_eval ν (i, j)).map_eq

/-- Independent centred entries of variance `1` give a law with independent standardized
entries. -/
theorem hasIndependentStandardizedEntries_independentEnsemble [∀ p, IsProbabilityMeasure (ν p)]
    (hν : ∀ p, MemLp id 2 (ν p)) (hmean : ∀ p, ∫ x, x ∂ν p = 0)
    (hvar : ∀ p, ∫ x, ‖x‖ ^ 2 ∂ν p = 1) :
    HasIndependentStandardizedEntries (independentEnsemble ν) := by
  have hmeas := measurable_of_uncurry (m := m) (n := n) (𝕜 := 𝕜)
  refine ⟨?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · refine iIndepFun.map ?_ hmeas.aemeasurable fun p ↦ Matrix.measurable_apply
    exact iIndepFun_pi (μ := ν) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  · refine (memLp_map_measure_iff Matrix.measurable_apply.aestronglyMeasurable
      hmeas.aemeasurable).2 ?_
    exact (hν (i, j)).comp_measurePreserving (measurePreserving_eval ν (i, j))
  · rw [independentEnsemble, integral_map hmeas.aemeasurable
      Matrix.measurable_apply.aestronglyMeasurable]
    exact (integral_comp_eval (μ := ν) (i := (i, j)) (f := fun x ↦ x)
      aestronglyMeasurable_id).trans (hmean _)
  · rw [independentEnsemble, integral_map hmeas.aemeasurable
      (Matrix.measurable_apply.norm.pow_const 2).aestronglyMeasurable]
    exact (integral_comp_eval (μ := ν) (i := (i, j)) (f := fun x ↦ ‖x‖ ^ 2)
      (measurable_norm.pow_const 2).aestronglyMeasurable).trans (hvar _)

/-- The entries of the ensemble are as integrable as their laws. -/
theorem memLp_apply_independentEnsemble [∀ p, IsProbabilityMeasure (ν p)] (i : m) (j : n)
    {q : ENNReal} (hν : MemLp id q (ν (i, j))) :
    MemLp (fun A : Matrix m n 𝕜 ↦ A i j) q (independentEnsemble ν) :=
  (memLp_map_measure_iff Matrix.measurable_apply.aestronglyMeasurable
    (measurable_of_uncurry (m := m) (n := n) (𝕜 := 𝕜)).aemeasurable).2
    (hν.comp_measurePreserving (measurePreserving_eval ν (i, j)))

/-- The absolute moments of the entry `(i, j)` of the ensemble are those of `ν (i, j)`. -/
theorem integral_norm_pow_apply_independentEnsemble [∀ p, IsProbabilityMeasure (ν p)] (i : m)
    (j : n) (k : ℕ) :
    ∫ A, ‖A i j‖ ^ k ∂independentEnsemble ν = ∫ x, ‖x‖ ^ k ∂ν (i, j) := by
  rw [independentEnsemble, integral_map
    (measurable_of_uncurry (m := m) (n := n) (𝕜 := 𝕜)).aemeasurable
    (Matrix.measurable_apply.norm.pow_const k).aestronglyMeasurable]
  exact integral_comp_eval (μ := ν) (i := (i, j)) (f := fun x ↦ ‖x‖ ^ k)
    (measurable_norm.pow_const k).aestronglyMeasurable

/-! ### The Ginibre ensembles -/

variable (m n)

/-- The **real Ginibre ensemble**: independent standard Gaussian entries. -/
noncomputable def realGinibreEnsemble : Measure (Matrix m n ℝ) :=
  independentEnsemble fun _ ↦ gaussianReal 0 1

/-- The **complex Ginibre ensemble**: independent standard complex Gaussian entries. -/
noncomputable def complexGinibreEnsemble : Measure (Matrix m n ℂ) :=
  independentEnsemble fun _ ↦ stdComplexGaussian

variable {m n}

theorem hasIndependentStandardizedEntries_realGinibreEnsemble :
    HasIndependentStandardizedEntries (realGinibreEnsemble m n) :=
  hasIndependentStandardizedEntries_independentEnsemble (fun _ ↦ memLp_id_gaussianReal' 2 (by simp))
    (fun _ ↦ integral_id_gaussianReal) fun _ ↦ by
      simpa [sq_abs] using integral_sq_gaussianReal_zero 1

theorem hasIndependentStandardizedEntries_complexGinibreEnsemble :
    HasIndependentStandardizedEntries (complexGinibreEnsemble m n) :=
  hasIndependentStandardizedEntries_independentEnsemble (fun _ ↦ memLp_two_id_stdComplexGaussian)
    (fun _ ↦ integral_id_stdComplexGaussian) fun _ ↦ integral_norm_sq_stdComplexGaussian

end ProbabilityTheory
