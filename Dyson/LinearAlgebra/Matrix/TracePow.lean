/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Mathlib.Algebra.DirectSum.LinearMap
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# The trace of a power of a matrix

Over an algebraically closed field, the trace of the `k`-th power of a square matrix is the sum
of the `k`-th powers of the roots of its characteristic polynomial, counted with multiplicity.
For `k = 1` this is `Matrix.trace_eq_sum_roots_charpoly` of mathlib.

The usual proof puts the matrix in triangular form. Mathlib has no triangular form at the commit
this library is pinned to, and the proof here goes through the generalized eigenspaces: the
space is their direct sum, each is stable under the endomorphism `f`, and on the generalized
eigenspace of `μ` the endomorphism `f - μ` is nilpotent, so that the trace of `f ^ k` there is
`μ ^ k` times the dimension, which is the multiplicity of `μ` as a root of the characteristic
polynomial.

## Main results

* `LinearMap.trace_pow_eq_sum_roots_charpoly`: for an endomorphism of a finite-dimensional vector
  space over an algebraically closed field.
* `Matrix.trace_pow_eq_sum_roots_charpoly`: for a square matrix over an algebraically closed
  field.
-/

@[expose] public section

open Module Set

namespace LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- On the generalized eigenspace of `μ`, the trace of `f ^ k` is `μ ^ k` times the dimension. -/
theorem trace_pow_restrict_maxGenEigenspace (f : Module.End K V) (μ : K) (k : ℕ)
    (h : MapsTo (f ^ k) (f.maxGenEigenspace μ) (f.maxGenEigenspace μ)) :
    trace K _ ((f ^ k).restrict h) = (finrank K (f.maxGenEigenspace μ) : K) * μ ^ k := by
  induction k with
  | zero =>
    have : (f ^ 0).restrict h = LinearMap.id := by
      ext x
      simp
    rw [this, trace_id, pow_zero, mul_one]
  | succ k ih =>
    have hk : MapsTo (f ^ k) (f.maxGenEigenspace μ) (f.maxGenEigenspace μ) :=
      f.mapsTo_maxGenEigenspace_of_comm ((Commute.refl f).pow_right k) μ
    have h1 : MapsTo f (f.maxGenEigenspace μ) (f.maxGenEigenspace μ) :=
      f.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ
    have hsplit : (f ^ (k + 1)).restrict h = (f ^ k).restrict hk ∘ₗ f.restrict h1 := by
      ext x
      change (f ^ (k + 1)) x = (f ^ k) (f x)
      rw [pow_succ]
      rfl
    have hcomm : Commute ((f ^ k).restrict hk) (f.restrict h1) :=
      restrict_commute ((Commute.refl f).pow_left k) _ _
    have hnil := f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ
    have hnil' : IsNilpotent (f.restrict h1 - algebraMap K _ μ) := by
      convert hnil using 1
      ext x
      have e : ((f.restrict h1) x : V) = f x := rfl
      change ((f.restrict h1 - algebraMap K _ μ) x : V) = (f - algebraMap K (End K V) μ) x
      simp [e]
    rw [hsplit, trace_comp_eq_mul_of_commute_of_isNilpotent μ hcomm hnil', ih hk]
    ring

/-- **The trace of a power of an endomorphism** of a finite-dimensional vector space over an
algebraically closed field is the sum of the powers of the roots of its characteristic
polynomial, counted with multiplicity. -/
theorem trace_pow_eq_sum_roots_charpoly [IsAlgClosed K] (f : Module.End K V) (k : ℕ) :
    trace K V (f ^ k) = (f.charpoly.roots.map (· ^ k)).sum := by
  classical
  have hmaps : ∀ μ, MapsTo (f ^ k) (f.maxGenEigenspace μ) (f.maxGenEigenspace μ) := fun μ ↦
    f.mapsTo_maxGenEigenspace_of_comm ((Commute.refl f).pow_right k) μ
  have hds := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    f.independent_maxGenEigenspace f.iSup_maxGenEigenspace_eq_top
  have h_fin : {μ | f.maxGenEigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep f.independent_maxGenEigenspace
  rw [trace_eq_sum_trace_restrict' hds h_fin hmaps, Finset.sum_multiset_map_count]
  simp_rw [trace_pow_restrict_maxGenEigenspace, finrank_maxGenEigenspace_eq,
    Polynomial.count_roots, nsmul_eq_mul]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext μ
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Multiset.mem_toFinset,
    Polynomial.mem_roots f.charpoly_monic.ne_zero, ← Polynomial.rootMultiplicity_pos
      f.charpoly_monic.ne_zero, ← finrank_maxGenEigenspace_eq, Module.finrank_pos_iff,
    Submodule.nontrivial_iff_ne_bot]

end LinearMap

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The trace of a power of a square matrix** over an algebraically closed field is the sum of
the powers of the roots of its characteristic polynomial, counted with multiplicity. -/
theorem trace_pow_eq_sum_roots_charpoly {K : Type*} [Field K] [IsAlgClosed K] (A : Matrix n n K)
    (k : ℕ) : (A ^ k).trace = (A.charpoly.roots.map (· ^ k)).sum := by
  rw [← charpoly_toLin', ← LinearMap.trace_pow_eq_sum_roots_charpoly, ← toLin'_pow,
    trace_toLin'_eq]

end Matrix
