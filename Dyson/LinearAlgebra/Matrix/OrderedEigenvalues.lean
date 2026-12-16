/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.LinearAlgebra.Matrix.SpectralMeasure
public import Dyson.MeasureTheory.Measure.Quantile

/-!
# The eigenvalues of a matrix in increasing order

For a matrix `A` of size `N`, `A.orderedEigenvalues : Fin N → ℝ` lists the eigenvalues of `A` in
increasing order, with multiplicity, when `A` is Hermitian. It is defined for every matrix, with no
proof of hermiticity as an argument, so that it can be composed with a random matrix.

## Main definitions

* `Matrix.orderedEigenvalues A`: the eigenvalues in increasing order.

## Main results

* `Matrix.IsHermitian.quantile_realSpectralMeasure`: the quantile function of the spectral measure
  of a Hermitian matrix lists its eigenvalues.
* `Matrix.IsHermitian.orderedEigenvalues_apply`: the relation with mathlib's
  `Matrix.IsHermitian.eigenvalues₀`, which is in decreasing order.
* `Matrix.IsHermitian.monotone_orderedEigenvalues`: they are in increasing order.
* `Matrix.IsHermitian.empirical_orderedEigenvalues`: their empirical measure is the spectral
  measure, so no eigenvalue is lost or repeated.
* `Matrix.IsHermitian.orderedEigenvalues_le_iff`: the eigenvalue of index `k` is at most `y` if
  and only if at least `k + 1` eigenvalues are.

## Implementation notes

`A.orderedEigenvalues k` is the quantile of the spectral measure of `A` at `(k + 1) / N`. For a
matrix that is not Hermitian this is a junk value, which depends on the field. Over `ℂ` it is
the same recipe applied to the real parts of the eigenvalues. Over `ℝ` the spectral measure
only sees the real eigenvalues and can have mass less than `1`; the vector lists them in
increasing order and is completed by `0`, the value of the quantile function above the total
mass. For the direct sum of the scalar `2` and a rotation by a quarter turn, the spectral
measure over `ℝ` is `3⁻¹ • dirac 2` and the vector is `(2, 0, 0)`: the last two coordinates are
defaults, and `0` is not an eigenvalue.

The definition is for matrices indexed by `Fin N`. For a general index type the ordered eigenvalues
would be indexed by `Fin (Fintype.card n)`, as `Matrix.IsHermitian.eigenvalues₀` is.
-/

@[expose] public section

open MeasureTheory

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The quantile function of the spectral measure of a Hermitian matrix lists its eigenvalues in
increasing order: for `k : Fin (card n)`, the quantile at `(k + 1) / card n` is the `(k + 1)`-th
smallest eigenvalue. Mathlib's `eigenvalues₀` is in decreasing order, hence the reversal of the
index. -/
theorem IsHermitian.quantile_realSpectralMeasure {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (k : Fin (Fintype.card n)) :
    A.realSpectralMeasure.quantile ((k + 1 : ℝ) / Fintype.card n) = hA.eigenvalues₀ k.rev := by
  have h1 : A.realSpectralMeasure = Measure.empirical (hA.eigenvalues₀ ∘ Fin.rev) := by
    rw [hA.realSpectralMeasure_eq,
      ← Measure.empirical_comp_equiv (hA.eigenvalues₀ ∘ Fin.rev) Fin.revPerm,
      ← Measure.empirical_comp_equiv _ (Fintype.equivOfCardEq (Fintype.card_fin _)).symm]
    congr 1
    funext i
    simp [Matrix.IsHermitian.eigenvalues]
  rw [h1]
  exact Measure.quantile_empirical_of_monotone
    (hA.eigenvalues₀_antitone.comp Fin.rev_anti) k

variable {N : ℕ} {A : Matrix (Fin N) (Fin N) 𝕜}

/-- **The eigenvalues of a matrix in increasing order**: `A.orderedEigenvalues k` is the
`(k + 1)`-th smallest eigenvalue of `A`, with multiplicity, when `A` is Hermitian. -/
noncomputable def orderedEigenvalues (A : Matrix (Fin N) (Fin N) 𝕜) : Fin N → ℝ :=
  fun k ↦ A.realSpectralMeasure.quantile ((k + 1 : ℝ) / N)

/-- The ordered eigenvalues of a diagonal matrix with real entries in increasing order are those
entries. -/
theorem orderedEigenvalues_diagonal_of_monotone {d : Fin N → ℝ} (hd : Monotone d) (k : Fin N) :
    (diagonal fun i ↦ (d i : 𝕜)).orderedEigenvalues k = d k := by
  rw [orderedEigenvalues, realSpectralMeasure_diagonal_ofReal,
    Measure.quantile_empirical_of_monotone hd]

/-- The ordered eigenvalues in terms of mathlib's `eigenvalues₀`, which are in decreasing
order. -/
theorem IsHermitian.orderedEigenvalues_apply (hA : A.IsHermitian) (k : Fin N) :
    A.orderedEigenvalues k = hA.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm k).rev := by
  have h := hA.quantile_realSpectralMeasure (Fin.cast (Fintype.card_fin N).symm k)
  simp only [Fin.val_cast, Fintype.card_fin] at h
  exact h

/-- The ordered eigenvalues of a Hermitian matrix are in increasing order. -/
theorem IsHermitian.monotone_orderedEigenvalues (hA : A.IsHermitian) :
    Monotone A.orderedEigenvalues := by
  intro k l hkl
  rw [hA.orderedEigenvalues_apply, hA.orderedEigenvalues_apply]
  exact hA.eigenvalues₀_antitone (Fin.rev_le_rev.2 (by simpa using hkl))

/-- The empirical measure of the ordered eigenvalues of a Hermitian matrix is its spectral
measure: the ordered eigenvalues are the eigenvalues, with multiplicity. -/
theorem IsHermitian.empirical_orderedEigenvalues (hA : A.IsHermitian) :
    Measure.empirical A.orderedEigenvalues = A.realSpectralMeasure := by
  have h : A.orderedEigenvalues = hA.eigenvalues ∘
      ((finCongr (Fintype.card_fin N).symm).trans
        (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin _)))) := by
    funext k
    rw [hA.orderedEigenvalues_apply]
    simp [Matrix.IsHermitian.eigenvalues]
  rw [hA.realSpectralMeasure_eq, h, Measure.empirical_comp_equiv]

/-- **The ordered eigenvalues by counting**: the eigenvalue of index `k` is at most `y` if and
only if at least `k + 1` eigenvalues are. -/
theorem IsHermitian.orderedEigenvalues_le_iff (hA : A.IsHermitian) (k : Fin N) (y : ℝ) :
    A.orderedEigenvalues k ≤ y ↔ (k + 1 : ℝ) / N ≤ A.realSpectralMeasure.real (Set.Iic y) := by
  rw [← hA.empirical_orderedEigenvalues]
  exact (Measure.le_real_Iic_empirical_iff_of_monotone hA.monotone_orderedEigenvalues k y).symm


end Matrix
