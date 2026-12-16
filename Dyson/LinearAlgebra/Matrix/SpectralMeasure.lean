/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.LinearAlgebra.Matrix.TracePow
public import Dyson.MeasureTheory.Measure.StieltjesTransform
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike

/-!
# The empirical spectral measure of a matrix

The empirical spectral measure of an `n × n` matrix is the probability measure that gives mass
`1 / n` to each of its eigenvalues, counted with multiplicity. It is the central object of random
matrix theory: the semicircle law, the Marchenko–Pastur law and the circular law are statements
about its limit.

## Main definitions

* `Matrix.spectralMeasure A`: the measure on the field of scalars that gives mass
  `(card n)⁻¹` to each root of the characteristic polynomial of `A`, with multiplicity.
* `Matrix.realSpectralMeasure A`: for real or complex scalars, its image under the real part. For
  a Hermitian matrix this is the empirical spectral measure as a measure on `ℝ`.

## Main results

* `Matrix.IsHermitian.realSpectralMeasure_eq`: for a Hermitian matrix, `realSpectralMeasure` is
  the empirical measure of mathlib's `Matrix.IsHermitian.eigenvalues`.
* `Matrix.IsHermitian.integral_pow_realSpectralMeasure`: its moments are the normalized traces
  of the powers of the matrix.
* `Matrix.IsHermitian.resolventTransform_realSpectralMeasure_eq_trace`: its Stieltjes transform
  is the normalized trace of the resolvent.

## Design

The definition goes through the characteristic polynomial, not through
`Matrix.IsHermitian.eigenvalues`, so that it is a function of the matrix alone. A random matrix
then has a random spectral measure with no proof of hermiticity attached to each sample.

## Conventions and junk values

* Over `ℂ`, or any algebraically closed field, `spectralMeasure A` is a probability measure for
  every matrix of positive size. Over other fields it only sees the roots of the characteristic
  polynomial that lie in the field, and its total mass can be less than one. For a real matrix
  that is not symmetric, map the matrix to `ℂ` first.
* For a Hermitian matrix of positive size over `ℝ` or `ℂ` all the roots are real and lie in the
  field, and both measures are probability measures.
* The spectral measure of a `0 × 0` matrix is the zero measure.
* Both measures are finite, of total mass at most `1`, for every matrix
  (`spectralMeasure_univ`, `spectralMeasure_univ_le_one`).
* For a matrix that is not Hermitian, `realSpectralMeasure` is the distribution of the real parts
  of the eigenvalues that lie in the field of scalars. Over `ℝ` the rotation by a quarter turn
  has no such eigenvalue and its `realSpectralMeasure` is `0`; over `ℂ` it is `dirac 0`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The spectral measure over a field -/

section Field

variable {K : Type*} [Field K] [MeasurableSpace K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The empirical spectral measure of a square matrix: the measure giving mass `(card n)⁻¹` to
each root of its characteristic polynomial, counted with multiplicity.

Over an algebraically closed field and for a matrix of positive size it is a probability measure.
In general it only sees the eigenvalues that lie in the field. It is the zero measure for a
`0 × 0` matrix. -/
noncomputable def spectralMeasure (A : Matrix n n K) : Measure K :=
  (Fintype.card n : ℝ≥0∞)⁻¹ • (A.charpoly.roots.map Measure.dirac).sum

omit [Fintype n] [DecidableEq n] [Field K] in
/-- The total mass of a sum of Dirac masses is the number of points. -/
theorem _root_.MeasureTheory.Measure.sum_map_dirac_apply_univ (s : Multiset K) :
    (s.map Measure.dirac).sum Set.univ = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, add_comm]

/-- **The total mass of the spectral measure** is the number of roots of the characteristic
polynomial in the field, counted with multiplicity, divided by the size of the matrix. -/
theorem spectralMeasure_univ (A : Matrix n n K) :
    A.spectralMeasure Set.univ = (Fintype.card n : ℝ≥0∞)⁻¹ * A.charpoly.roots.card := by
  rw [spectralMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.sum_map_dirac_apply_univ]

/-- The spectral measure has total mass at most `1`, for every matrix over every field. -/
theorem spectralMeasure_univ_le_one (A : Matrix n n K) : A.spectralMeasure Set.univ ≤ 1 := by
  rw [spectralMeasure_univ]
  have h : (A.charpoly.roots.card : ℝ≥0∞) ≤ Fintype.card n := by
    exact_mod_cast (Polynomial.card_roots' _).trans_eq A.charpoly_natDegree_eq_dim
  rcases Nat.eq_zero_or_pos (Fintype.card n) with h0 | h0
  · have : A.charpoly.roots.card = 0 := by
      have := (Polynomial.card_roots' A.charpoly).trans_eq A.charpoly_natDegree_eq_dim
      omega
    simp [this]
  · calc (Fintype.card n : ℝ≥0∞)⁻¹ * A.charpoly.roots.card
        ≤ (Fintype.card n : ℝ≥0∞)⁻¹ * Fintype.card n := by gcongr
      _ = 1 := ENNReal.inv_mul_cancel (by exact_mod_cast h0.ne') (ENNReal.natCast_ne_top _)

instance (A : Matrix n n K) : IsFiniteMeasure A.spectralMeasure :=
  ⟨(spectralMeasure_univ_le_one A).trans_lt ENNReal.one_lt_top⟩

/-- The spectral measure of a diagonal matrix is the empirical measure of its diagonal. -/
theorem spectralMeasure_diagonal (d : n → K) :
    (diagonal d).spectralMeasure = Measure.empirical d := by
  have hroots : (∏ i, (Polynomial.X - Polynomial.C (d i))).roots = univ.val.map d := by
    rw [Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [spectralMeasure, charpoly_diagonal, hroots, Multiset.map_map]
  rfl

/-- The spectral measure of the identity matrix is the Dirac mass at `1`. -/
theorem spectralMeasure_one [Nonempty n] :
    (1 : Matrix n n K).spectralMeasure = Measure.dirac 1 := by
  rw [← diagonal_one, spectralMeasure_diagonal]
  exact Measure.empirical_const 1

/-- When the characteristic polynomial splits, the spectral measure of a matrix of positive size
is a probability measure. -/
theorem isProbabilityMeasure_spectralMeasure_of_splits [Nonempty n] {A : Matrix n n K}
    (hA : A.charpoly.Splits) : IsProbabilityMeasure A.spectralMeasure := by
  refine ⟨?_⟩
  have hcard : A.charpoly.roots.card = Fintype.card n := by
    rw [Polynomial.splits_iff_card_roots.mp hA, charpoly_natDegree_eq_dim]
  have hsum : ∀ s : Multiset K, (s.map Measure.dirac).sum Set.univ = s.card := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, add_comm]
  rw [spectralMeasure, smul_apply, hsum, hcard, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- Integrating against the spectral measure is averaging over the roots of the characteristic
polynomial. -/
theorem integral_spectralMeasure [MeasurableSingletonClass K] [CompleteSpace E]
    (A : Matrix n n K) (f : K → E) :
    ∫ x, f x ∂A.spectralMeasure = (Fintype.card n : ℝ)⁻¹ • (A.charpoly.roots.map f).sum := by
  have hint : ∀ s : Multiset K, Integrable f (s.map Measure.dirac).sum := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons]
      exact (integrable_dirac (by simp)).add_measure ih
  have hsum : ∀ s : Multiset K, ∫ x, f x ∂(s.map Measure.dirac).sum = (s.map f).sum := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons,
        integral_add_measure (integrable_dirac (by simp)) (hint s), integral_dirac, ih,
        Multiset.map_cons, Multiset.sum_cons]
  rw [spectralMeasure, integral_smul_measure, hsum]
  simp

end Field

/-- **The moments of the spectral measure of a complex matrix are the normalized traces of its
powers.** The matrix need not be Hermitian: the trace of `A ^ k` is the sum of the `k`-th powers
of the roots of the characteristic polynomial (`Matrix.trace_pow_eq_sum_roots_charpoly`). -/
theorem integral_pow_spectralMeasure (A : Matrix n n ℂ) (k : ℕ) :
    ∫ x, x ^ k ∂A.spectralMeasure = (Fintype.card n : ℂ)⁻¹ * (A ^ k).trace := by
  rw [integral_spectralMeasure, trace_pow_eq_sum_roots_charpoly]
  simp

/-! ### The real spectral measure -/

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The real spectral measure of a square matrix over `ℝ` or `ℂ`: the image of its spectral
measure under the real part.

For a Hermitian matrix this is the empirical spectral measure, as a measure on `ℝ`. -/
noncomputable def realSpectralMeasure (A : Matrix n n 𝕜) : Measure ℝ :=
  A.spectralMeasure.map RCLike.re

/-- The real spectral measure is a finite measure, for every matrix. In particular a bounded
continuous function is integrable against it, whether or not the matrix is Hermitian. -/
instance (A : Matrix n n 𝕜) : IsFiniteMeasure A.realSpectralMeasure := by
  unfold realSpectralMeasure
  infer_instance

/-- The real spectral measure of a diagonal matrix with real entries is the empirical measure of
its diagonal. -/
theorem realSpectralMeasure_diagonal_ofReal (d : n → ℝ) :
    (diagonal fun i ↦ (d i : 𝕜)).realSpectralMeasure = Measure.empirical d := by
  rw [realSpectralMeasure, spectralMeasure_diagonal, Measure.empirical_map _ RCLike.measurable_re]
  congr 1
  funext i
  simp

namespace IsHermitian

/-- The spectral measure of a Hermitian matrix is the empirical measure of its eigenvalues. -/
theorem spectralMeasure_eq (hA : A.IsHermitian) :
    A.spectralMeasure = Measure.empirical fun i ↦ (hA.eigenvalues i : 𝕜) := by
  rw [spectralMeasure, hA.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  rfl

/-- **The real spectral measure of a Hermitian matrix is the empirical measure of its
eigenvalues.** -/
theorem realSpectralMeasure_eq (hA : A.IsHermitian) :
    A.realSpectralMeasure = Measure.empirical hA.eigenvalues := by
  rw [realSpectralMeasure, hA.spectralMeasure_eq, Measure.empirical_map _ RCLike.measurable_re]
  congr 1
  funext i
  simp

/-- The real spectral measure of a Hermitian matrix of positive size is a probability measure. -/
theorem isProbabilityMeasure_realSpectralMeasure [Nonempty n] (hA : A.IsHermitian) :
    IsProbabilityMeasure A.realSpectralMeasure := by
  rw [hA.realSpectralMeasure_eq]
  infer_instance

/-- Integrating against the real spectral measure of a Hermitian matrix is averaging over its
eigenvalues. -/
theorem integral_realSpectralMeasure [CompleteSpace E] (hA : A.IsHermitian) (f : ℝ → E) :
    ∫ x, f x ∂A.realSpectralMeasure = (Fintype.card n : ℝ)⁻¹ • ∑ i, f (hA.eigenvalues i) := by
  rw [hA.realSpectralMeasure_eq, Measure.integral_empirical]

/-- The trace of a power of a Hermitian matrix is the sum of the powers of its eigenvalues. -/
theorem trace_pow_eq_sum_eigenvalues (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i, (hA.eigenvalues i : 𝕜) ^ k := by
  conv_lhs => rw [hA.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    trace_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul, diagonal_pow,
    trace_diagonal]
  rfl

/-- **The moments of the spectral measure of a Hermitian matrix are the normalized traces of its
powers.** -/
theorem integral_pow_realSpectralMeasure (hA : A.IsHermitian) (k : ℕ) :
    ∫ x, x ^ k ∂A.realSpectralMeasure = (Fintype.card n : ℝ)⁻¹ * RCLike.re (A ^ k).trace := by
  rw [hA.integral_realSpectralMeasure, hA.trace_pow_eq_sum_eigenvalues, smul_eq_mul]
  congr 1
  rw [map_sum]
  exact sum_congr rfl fun i _ ↦ by rw [← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- The Stieltjes transform of the spectral measure of a Hermitian matrix, in terms of its
eigenvalues. This holds for every `z`. -/
theorem resolventTransform_realSpectralMeasure (hA : A.IsHermitian) (z : ℂ) :
    resolventTransform A.realSpectralMeasure z =
      (Fintype.card n : ℂ)⁻¹ * ∑ i, ((hA.eigenvalues i : ℂ) - z)⁻¹ := by
  rw [hA.realSpectralMeasure_eq, resolventTransform_empirical]

/-- The Stieltjes transform of the spectral measure of a Hermitian matrix is at most
`1 / |im z|`. -/
theorem norm_resolventTransform_realSpectralMeasure_le (hA : A.IsHermitian) {z : ℂ}
    (hz : z.im ≠ 0) : ‖resolventTransform A.realSpectralMeasure z‖ ≤ |z.im|⁻¹ := by
  rcases isEmpty_or_nonempty n with h | h
  · rw [hA.resolventTransform_realSpectralMeasure]
    simp
  · have := hA.isProbabilityMeasure_realSpectralMeasure
    refine (norm_resolventTransform_le _ hz).trans (le_of_eq ?_)
    rw [probReal_univ, one_div]

/-- Scaling a Hermitian matrix by a real number scales its spectral measure. -/
theorem realSpectralMeasure_smul (hA : A.IsHermitian) (r : ℝ) :
    ((r : 𝕜) • A).realSpectralMeasure = A.realSpectralMeasure.map (r * ·) := by
  have hchar : ((r : 𝕜) • A).charpoly =
      (diagonal fun i ↦ (r : 𝕜) * (hA.eigenvalues i : 𝕜)).charpoly := by
    conv_lhs =>
      enter [1, 2]
      rw [hA.spectral_theorem]
    rw [← map_smul, Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← mul_assoc,
      Unitary.coe_star_mul_self, one_mul, ← diagonal_smul]
    rfl
  have hsm : ((r : 𝕜) • A).spectralMeasure =
      Measure.empirical fun i ↦ (r : 𝕜) * (hA.eigenvalues i : 𝕜) := by
    rw [spectralMeasure, hchar, ← spectralMeasure, spectralMeasure_diagonal]
  rw [realSpectralMeasure, hsm, Measure.empirical_map _ RCLike.measurable_re,
    hA.realSpectralMeasure_eq, Measure.empirical_map _ (measurable_const_mul r)]
  congr 1
  funext i
  simp

end IsHermitian

end RCLike

/-- **The Stieltjes transform of the spectral measure of a complex Hermitian matrix is the
normalized trace of its resolvent.** -/
theorem IsHermitian.resolventTransform_realSpectralMeasure_eq_trace {A : Matrix n n ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform A.realSpectralMeasure z =
      (Fintype.card n : ℂ)⁻¹ * ((A - z • (1 : Matrix n n ℂ))⁻¹).trace := by
  rw [hA.resolventTransform_realSpectralMeasure]
  congr 1
  -- The resolvent is diagonal in the eigenbasis of `A`.
  have hne : ∀ i, (hA.eigenvalues i : ℂ) - z ≠ 0 := fun i ↦ Complex.ofReal_sub_ne_zero hz _
  have hinv : (A - z • (1 : Matrix n n ℂ))⁻¹ = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
      (diagonal fun i ↦ ((hA.eigenvalues i : ℂ) - z)⁻¹) := by
    refine inv_eq_left_inv ?_
    conv_lhs =>
      enter [2, 1]
      rw [hA.spectral_theorem]
    have h1 : z • (1 : Matrix n n ℂ) =
        Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary (diagonal fun _ ↦ z) := by
      rw [← smul_one_eq_diagonal, map_smul, map_one]
    rw [h1, ← map_sub, ← map_mul, diagonal_sub, diagonal_mul_diagonal]
    have h2 : (fun i ↦ ((hA.eigenvalues i : ℂ) - z)⁻¹ *
        ((RCLike.ofReal ∘ hA.eigenvalues) i - z)) = fun _ ↦ (1 : ℂ) :=
      funext fun i ↦ inv_mul_cancel₀ (hne i)
    rw [h2, diagonal_one, map_one]
  rw [hinv, Unitary.conjStarAlgAut_apply, trace_mul_comm, ← mul_assoc,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal]

end Matrix
