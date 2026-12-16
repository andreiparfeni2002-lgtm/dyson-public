/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.LinearAlgebra.Matrix.Resolvent
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Perturbation of the eigenvalues of Hermitian matrices

This file proves the inequalities that control how the eigenvalues, and the spectral measure, of
a Hermitian matrix move when the matrix is perturbed. They are the deterministic input to the
usual proofs of global laws by truncation and comparison: truncation, centring and the removal
of the diagonal are each justified by one of them. The proofs of the global laws in
`Dyson/GlobalLaw` do not use this file: the proof of the semicircle law truncates inside a
quadratic form and does not perturb the matrix. One example does:
`Dyson/Examples/Lindeberg.lean` uses the bound on the mass of an eigenvalue,
`Matrix.IsHermitian.le_realSpectralMeasure_real_singleton_of_forall_ne_apply_eq`.

## The proof of Weyl's inequality

Mathlib has the spectral theorem for Hermitian matrices and not the min-max characterization of
eigenvalues. The proof here goes around it. Let `λ_0 ≥ λ_1 ≥ ⋯` be the eigenvalues of `A` and
`μ_0 ≥ μ_1 ≥ ⋯` those of `B`. The eigenvectors of `A` for `λ_0, …, λ_k` and the eigenvectors of
`B` for `μ_k, …, μ_{N-1}` are `N + 1` vectors in a space of dimension `N`, so some `x ≠ 0` is a
combination of the first and of the second. Then
`λ_k ‖x‖ ^ 2 ≤ ⟪x, A x⟫ = ⟪x, B x⟫ + ⟪x, (A - B) x⟫ ≤ μ_k ‖x‖ ^ 2 + ‖A - B‖ ‖x‖ ^ 2`.

## The proof of the Hoffman–Wielandt inequality

Expanding the squares, the inequality is `re (tr (A B)) ≤ ∑ k, λ_k (A) λ_k (B)`, von Neumann's
trace inequality for Hermitian matrices. With `W` the unitary matrix between the eigenbases,
`tr (A B) = ∑ i j, λ_i (A) λ_j (B) |W i j| ^ 2`, and `|W i j| ^ 2` is doubly stochastic. By
Birkhoff's theorem, which is in mathlib, it is enough to bound the sum when the matrix is a
permutation matrix, and that is the rearrangement inequality.

## The proof of the rank inequality

Mathlib has no interlacing theorem, and the proof counts dimensions as for Weyl's inequality. If
`A` had more than `q + r` eigenvalues at most `x`, with `q` the number for `B` and `r` the rank
of `A - B`, the map sending a combination `y` of the corresponding eigenvectors of `A` to its
`q` components along the eigenvectors of `B` for eigenvalues at most `x`, and to `(A - B) y`,
would have a kernel. A vector `y ≠ 0` of the kernel has `⟪y, A y⟫ ≤ x ‖y‖ ^ 2 < ⟪y, B y⟫`, and
`A y = B y`.

For Stieltjes transforms, `s (z) = ∫ F (t) (t - z)⁻² dt` with `F` the distribution function of the
spectral measure, and `∫ |t - z|⁻² dt = π / |im z|`.

## Main results

* `Matrix.IsHermitian.abs_eigenvalues₀_sub_eigenvalues₀_le`: Weyl's inequality. The ordered
  eigenvalues are `1`-Lipschitz in the operator norm.
* `Matrix.IsHermitian.sum_sq_eigenvalues₀_sub_eigenvalues₀_le`: the Hoffman–Wielandt inequality.
  The ordered eigenvalues are `1`-Lipschitz from the Hilbert–Schmidt norm to the `ℓ²` norm.
* `Matrix.IsHermitian.abs_integral_realSpectralMeasure_sub_le`: linear statistics of a Lipschitz
  function are Lipschitz in the normalized Hilbert–Schmidt norm.
* `Matrix.IsHermitian.abs_realSpectralMeasure_Iic_sub_le`: the rank inequality. The distribution
  functions of two spectral measures differ by at most `rank (A - B) / N`.
* `Matrix.IsHermitian.norm_resolventTransform_realSpectralMeasure_sub_le`: its consequence for
  Stieltjes transforms.
* `Matrix.IsHermitian.re_trace_mul_le_sum_eigenvalues_mul`: von Neumann's trace inequality for
  Hermitian matrices.
* `Matrix.IsHermitian.card_eigenvalues_le_le_add_rank`: the rank inequality as a count of
  eigenvalues.
* `Matrix.IsHermitian.resolventTransform_realSpectralMeasure_eq_integral_Iic`: the Stieltjes
  transform of the spectral measure as an integral of its distribution function.
* `Matrix.continuous_eigenvalues₀`, `Matrix.continuous_integral_realSpectralMeasure`: the ordered
  eigenvalues, and the linear statistics of a continuous function, depend continuously on the
  Hermitian matrix.

## Conventions

The ordered eigenvalues are mathlib's `Matrix.IsHermitian.eigenvalues₀`, indexed by
`Fin (Fintype.card n)` in *decreasing* order.

The Hilbert–Schmidt norm is not used as a norm: `‖A - B‖_HS ^ 2` is written
`re (tr ((A - B) * (A - B)))`, which is what it is for a Hermitian difference. The operator norm
is mathlib's `Matrix.Norms.L2Operator`, opened locally in the one statement that uses it.

## References

* Tao, *Topics in random matrix theory*, Section 1.3, for Weyl's eigenvalue stability inequality.
* Anderson, Guionnet, Zeitouni, *An introduction to random matrices*, Lemma 2.1.19 and
  Remark 2.1.20, for the Hoffman–Wielandt inequality and its Hermitian version.
* Bai, Silverstein, *Spectral analysis of large dimensional random matrices*, Theorem A.37(i)
  for normal matrices up to a permutation and Theorem A.43 for the rank inequality.
-/

@[expose] public section

open MeasureTheory Filter

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜] {A B : Matrix n n 𝕜}

omit [DecidableEq n] in
/-- A matrix and its opposite have the same rank. -/
theorem rank_neg (M : Matrix n n 𝕜) : (-M).rank = M.rank := by
  classical
  have h : -M = M * (-1 : Matrix n n 𝕜) := by simp
  rw [h, rank_mul_eq_left_of_isUnit_det]
  rw [Matrix.det_neg, Matrix.det_one, mul_one]
  exact (isUnit_one.neg).pow _

omit [DecidableEq n] in
/-- The rank of a sum of matrices is at most the sum of the ranks. -/
theorem rank_add_le {K : Type*} [Field K] {m : Type*} (A B : Matrix m n K) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [rank, rank, rank, mulVecLin_add]
  refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨x, rfl⟩
  exact Submodule.mem_sup.2 ⟨_, ⟨x, rfl⟩, _, ⟨x, rfl⟩, rfl⟩

/-- **Vertices with a constant row force an eigenvalue.** Let `A` be a square matrix with zero
diagonal and call a row constant if all its entries off the diagonal are equal to `b`. Then the
rank of `A + b` is at most the number of rows that are not constant, plus one. -/
theorem rank_add_smul_one_add_card_le {K : Type*} [Field K] {A : Matrix n n K}
    (hdiag : ∀ i, A i i = 0) (b : K) [DecidablePred fun i ↦ ∀ j, j ≠ i → A i j = b] :
    (A + b • (1 : Matrix n n K)).rank + Fintype.card {i // ∀ j, j ≠ i → A i j = b} ≤
      Fintype.card n + 1 := by
  set J : Matrix n n K := vecMulVec (fun _ ↦ b) (fun _ ↦ 1) with hJ
  set M : Matrix n n K := A + b • (1 : Matrix n n K) - J with hM
  have hsum : A + b • (1 : Matrix n n K) = M + J := by rw [hM, sub_add_cancel]
  have hrow : ∀ i, (∀ j, j ≠ i → A i j = b) → M.row i = 0 := fun i hi ↦ by
    funext j
    rcases eq_or_ne j i with rfl | hji
    · simp [hM, hJ, vecMulVec_apply, hdiag]
    · simp [hM, hJ, vecMulVec_apply, hi j hji, Matrix.one_apply_ne hji.symm]
  have hMrank : M.rank ≤ (Finset.univ.filter fun i ↦ ¬∀ j, j ≠ i → A i j = b).card := by
    refine rank_le_card_of_support_subset M _ fun i hi ↦ ?_
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact fun h ↦ hi (hrow i h)
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset n))
    (fun i ↦ ∀ j, j ≠ i → A i j = b)
  rw [Finset.card_univ, ← Fintype.card_subtype] at hcard
  have h1 : (A + b • (1 : Matrix n n K)).rank ≤ M.rank + 1 := by
    rw [hsum]
    exact (rank_add_le M J).trans (Nat.add_le_add_left (rank_vecMulVec_le _ _) _)
  omega

/-- The rank of `A - x` for a Hermitian matrix `A` is the number of eigenvalues different from
`x`. -/
theorem IsHermitian.rank_sub_smul_one (hA : A.IsHermitian) (x : ℝ) :
    (A - (x : 𝕜) • (1 : Matrix n n 𝕜)).rank = Fintype.card {i // hA.eigenvalues i ≠ x} := by
  have h1 : A - (x : 𝕜) • (1 : Matrix n n 𝕜) =
      (hA.eigenvectorUnitary : Matrix n n 𝕜) *
        diagonal (fun i ↦ ((hA.eigenvalues i : 𝕜) - x)) *
        star (hA.eigenvectorUnitary : Matrix n n 𝕜) := by
    have hd : diagonal (fun i ↦ ((hA.eigenvalues i : 𝕜) - x)) =
        diagonal (RCLike.ofReal ∘ hA.eigenvalues) - (x : 𝕜) • (1 : Matrix n n 𝕜) := by
      rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
      rfl
    have hU : (hA.eigenvectorUnitary : Matrix n n 𝕜) *
        star (hA.eigenvectorUnitary : Matrix n n 𝕜) = 1 :=
      Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [hd, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hU]
  rw [h1, ← Unitary.coe_star]
  simp only [rank_diagonal, rank_mul_eq_left_of_isUnit_det, rank_mul_eq_right_of_isUnit_det,
    UnitaryGroup.det_isUnit]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
  rw [Ne, sub_eq_zero, RCLike.ofReal_inj]

/-- **The mass of the spectral measure of a Hermitian matrix at a point**, in terms of a rank:
the multiplicity of `x` as an eigenvalue of `A` is `card n - rank (A - x)`. -/
theorem IsHermitian.realSpectralMeasure_real_singleton (hA : A.IsHermitian) (x : ℝ) :
    A.realSpectralMeasure.real {x} = (Fintype.card n : ℝ)⁻¹ *
      ((Fintype.card n : ℝ) - (A - (x : 𝕜) • (1 : Matrix n n 𝕜)).rank) := by
  classical
  rw [hA.realSpectralMeasure_eq, Measure.empirical_real_apply _ (measurableSet_singleton x),
    hA.rank_sub_smul_one x]
  congr 1
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset n))
    (fun i ↦ hA.eigenvalues i = x)
  rw [Finset.card_univ] at h1
  rw [Fintype.card_subtype]
  simp only [Set.mem_singleton_iff]
  refine eq_sub_of_add_eq ?_
  exact_mod_cast h1

/-- **Rows that are constant off the diagonal give an eigenvalue of high multiplicity.** Let `A`
be a real symmetric matrix with zero diagonal, and call a row constant if all its entries off
the diagonal are equal to `b`. Then `-c b` is an eigenvalue of `c A` of multiplicity at least the
number of constant rows minus one: the mass of the spectral measure of `c A` at `-c b` is at
least `(k - 1) / card n`, with `k` the number of constant rows.

On the vectors supported on the constant rows whose coordinates sum to `0`, the matrix `A + b`
vanishes. -/
theorem IsHermitian.le_realSpectralMeasure_real_singleton_of_forall_ne_apply_eq
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (hdiag : ∀ i, A i i = 0) (c b : ℝ)
    [DecidablePred fun i ↦ ∀ j, j ≠ i → A i j = b] :
    (Fintype.card n : ℝ)⁻¹ * ((Fintype.card {i // ∀ j, j ≠ i → A i j = b} : ℝ) - 1) ≤
      (c • A).realSpectralMeasure.real {-(c * b)} := by
  have hcA : (c • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq, star_trivial]
  have hrank : (c • A - ((-(c * b) : ℝ) : ℝ) • (1 : Matrix n n ℝ)).rank ≤
      (A + b • (1 : Matrix n n ℝ)).rank := by
    have h : c • A - ((-(c * b) : ℝ) : ℝ) • (1 : Matrix n n ℝ) =
        diagonal (fun _ ↦ c) * (A + b • (1 : Matrix n n ℝ)) := by
      rw [← smul_eq_diagonal_mul, smul_add, smul_smul, neg_smul, sub_neg_eq_add]
    rw [h]
    exact rank_mul_le_right _ _
  have hcount := rank_add_smul_one_add_card_le hdiag b
  have h1 := hcA.realSpectralMeasure_real_singleton (-(c * b))
  simp only [RCLike.ofReal_real_eq_id, id] at h1
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 : ((c • A - (-(c * b)) • (1 : Matrix n n ℝ)).rank : ℝ) +
      (Fintype.card {i // ∀ j, j ≠ i → A i j = b} : ℝ) ≤ (Fintype.card n : ℝ) + 1 := by
    exact_mod_cast (Nat.add_le_add_right hrank _).trans hcount
  linarith

/-- For a doubly stochastic matrix `P` and two families that vary together,
`∑ i j, a i * b j * P i j ≤ ∑ i, a i * b i`: by Birkhoff's theorem it is enough to check
permutation matrices, for which this is the rearrangement inequality. -/
theorem sum_sum_mul_mul_le_of_mem_doublyStochastic {a b : n → ℝ} (hab : Monovary a b)
    {P : Matrix n n ℝ} (hP : P ∈ doublyStochastic ℝ n) :
    ∑ i, ∑ j, a i * b j * P i j ≤ ∑ i, a i * b i := by
  have hP' : P ∈ convexHull ℝ {σ.permMatrix ℝ | σ : Equiv.Perm n} := by
    rw [← doublyStochastic_eq_convexHull_permMatrix]
    exact hP
  have hlin : IsLinearMap ℝ fun P : Matrix n n ℝ ↦ ∑ i, ∑ j, a i * b j * P i j := by
    refine ⟨fun P Q ↦ ?_, fun c P ↦ ?_⟩
    · simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    · simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  refine convexHull_min ?_ (convex_halfSpace_le hlin (∑ i, a i * b i)) hP'
  rintro _ ⟨σ, rfl⟩
  change ∑ i, ∑ j, a i * b j * σ.permMatrix ℝ i j ≤ ∑ i, a i * b i
  have h : ∀ i, ∑ j, a i * b j * σ.permMatrix ℝ i j = a i * b (σ i) := fun i ↦ by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  simp_rw [h]
  exact hab.sum_mul_comp_perm_le_sum_mul

namespace IsHermitian

/-- The eigenvectors of a Hermitian matrix, as vectors of Euclidean space. -/
theorem toEuclideanLin_eigenvectorBasis (hA : A.IsHermitian) (j : n) :
    Matrix.toEuclideanLin A (hA.eigenvectorBasis j) =
      (hA.eigenvalues j : 𝕜) • hA.eigenvectorBasis j := by
  ext i
  have h := congrFun (hA.mulVec_eigenvectorBasis j) i
  rw [Pi.smul_apply, RCLike.real_smul_eq_coe_mul] at h
  rw [PiLp.smul_apply, smul_eq_mul]
  exact h

/-- The norm of a combination of distinct eigenvectors of a Hermitian matrix. -/
theorem norm_sq_sum_smul_eigenvectorBasis (hA : A.IsHermitian) {s : Type*}
    [Fintype s] {f : s → n} (hf : Function.Injective f) (c : s → 𝕜) :
    ‖∑ i, c i • hA.eigenvectorBasis (f i)‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  have hon : Orthonormal 𝕜 fun i : s ↦ hA.eigenvectorBasis (f i) :=
    hA.eigenvectorBasis.orthonormal.comp f hf
  have h := hon.inner_sum c c Finset.univ
  have h2 : (‖∑ i, c i • hA.eigenvectorBasis (f i)‖ ^ 2 : ℝ) =
      RCLike.re (inner 𝕜 (∑ i, c i • hA.eigenvectorBasis (f i))
        (∑ i, c i • hA.eigenvectorBasis (f i))) := (inner_self_eq_norm_sq (𝕜 := 𝕜) _).symm
  rw [h2, h, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- The quadratic form of a Hermitian matrix on a combination of distinct eigenvectors:
`⟪x, A x⟫ = ∑ i, λ i * ‖c i‖ ^ 2` for `x = ∑ i, c i • v i`. -/
theorem re_inner_toEuclideanLin_sum_smul_eigenvectorBasis (hA : A.IsHermitian)
    {s : Type*} [Fintype s] {f : s → n} (hf : Function.Injective f) (c : s → 𝕜) :
    RCLike.re (inner 𝕜 (∑ i, c i • hA.eigenvectorBasis (f i))
      (Matrix.toEuclideanLin A (∑ i, c i • hA.eigenvectorBasis (f i)))) =
      ∑ i, hA.eigenvalues (f i) * ‖c i‖ ^ 2 := by
  have hon : Orthonormal 𝕜 fun i : s ↦ hA.eigenvectorBasis (f i) :=
    hA.eigenvectorBasis.orthonormal.comp f hf
  have hT : Matrix.toEuclideanLin A (∑ i, c i • hA.eigenvectorBasis (f i)) =
      ∑ i, (c i * (hA.eigenvalues (f i) : 𝕜)) • hA.eigenvectorBasis (f i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hA.toEuclideanLin_eigenvectorBasis, smul_smul]
  rw [hT, hon.inner_sum c _ Finset.univ, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re,
    mul_comm]

open scoped Matrix.Norms.L2Operator in
/-- One half of Weyl's inequality. The eigenvectors of `A` for its `k + 1` largest eigenvalues and
the eigenvectors of `B` for its `N - k` smallest span subspaces whose dimensions add up to
`N + 1`, so they share a vector `x ≠ 0`. On it `⟪x, A x⟫ ≥ λ_k (A) ‖x‖ ^ 2` and
`⟪x, B x⟫ ≤ λ_k (B) ‖x‖ ^ 2`, and the two quadratic forms differ by at most `‖A - B‖ ‖x‖ ^ 2`. -/
theorem eigenvalues₀_sub_eigenvalues₀_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    (k : Fin (Fintype.card n)) : hA.eigenvalues₀ k - hB.eigenvalues₀ k ≤ ‖A - B‖ := by
  classical
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  have heA : ∀ m, hA.eigenvalues (e m) = hA.eigenvalues₀ m := fun m ↦ by
    simp [IsHermitian.eigenvalues, e]
  have heB : ∀ m, hB.eigenvalues (e m) = hB.eigenvalues₀ m := fun m ↦ by
    simp [IsHermitian.eigenvalues, e]
  let SA := {i : n // hA.eigenvalues₀ k ≤ hA.eigenvalues i}
  let SB := {j : n // hB.eigenvalues j ≤ hB.eigenvalues₀ k}
  have hk := k.isLt
  -- at least `k + 1` eigenvalues of `A` are at least the one of index `k`
  have hcA : (k : ℕ) + 1 ≤ Fintype.card SA := by
    let g : Fin ((k : ℕ) + 1) → SA := fun m ↦ ⟨e ⟨m, by omega⟩, by
      rw [heA]
      exact hA.eigenvalues₀_antitone (Fin.mk_le_of_le_val (by omega))⟩
    have hg : Function.Injective g := fun m m' h ↦ by
      have h1 := e.injective (congrArg Subtype.val h)
      exact Fin.ext (by simpa using congrArg Fin.val h1)
    simpa using Fintype.card_le_of_injective g hg
  -- at least `N - k` eigenvalues of `B` are at most the one of index `k`
  have hcB : Fintype.card n - (k : ℕ) ≤ Fintype.card SB := by
    let g : Fin (Fintype.card n - (k : ℕ)) → SB := fun m ↦ ⟨e ⟨(k : ℕ) + m, by omega⟩, by
      rw [heB]
      exact hB.eigenvalues₀_antitone (Fin.le_def.2 (by simp))⟩
    have hg : Function.Injective g := fun m m' h ↦ by
      have h1 := e.injective (congrArg Subtype.val h)
      exact Fin.ext (by simpa using congrArg Fin.val h1)
    simpa using Fintype.card_le_of_injective g hg
  -- so the two spans of eigenvectors meet
  let Φ : ((SA → 𝕜) × (SB → 𝕜)) →ₗ[𝕜] EuclideanSpace 𝕜 n :=
    (Fintype.linearCombination 𝕜 fun i : SA ↦ hA.eigenvectorBasis i).coprod
      (-(Fintype.linearCombination 𝕜 fun j : SB ↦ hB.eigenvectorBasis j))
  have hker : LinearMap.ker Φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [finrank_euclideanSpace, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card]
    omega)
  obtain ⟨⟨c, d⟩, hmem, hne⟩ := (Submodule.ne_bot_iff _).1 hker
  have hx : ∑ i, c i • hA.eigenvectorBasis (i : n) = ∑ j, d j • hB.eigenvectorBasis (j : n) := by
    have h := LinearMap.mem_ker.1 hmem
    simp only [Φ, LinearMap.coprod_apply, LinearMap.neg_apply, Fintype.linearCombination_apply] at h
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h)
  set x : EuclideanSpace 𝕜 n := ∑ i, c i • hA.eigenvectorBasis (i : n) with hxdef
  have hnA : ‖x‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 :=
    hA.norm_sq_sum_smul_eigenvectorBasis Subtype.val_injective c
  have hnB : ‖x‖ ^ 2 = ∑ j, ‖d j‖ ^ 2 := by
    rw [hx]
    exact hB.norm_sq_sum_smul_eigenvectorBasis Subtype.val_injective d
  have hqA : hA.eigenvalues₀ k * ‖x‖ ^ 2 ≤
      RCLike.re (inner 𝕜 x (Matrix.toEuclideanLin A x)) := by
    rw [hxdef, hA.re_inner_toEuclideanLin_sum_smul_eigenvectorBasis Subtype.val_injective c,
      ← hxdef, hnA, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right i.2 (by positivity)
  have hqB : RCLike.re (inner 𝕜 x (Matrix.toEuclideanLin B x)) ≤
      hB.eigenvalues₀ k * ‖x‖ ^ 2 := by
    rw [hnB, hx, hB.re_inner_toEuclideanLin_sum_smul_eigenvectorBasis Subtype.val_injective d,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right j.2 (by positivity)
  -- the vector is not zero
  have hx0 : 0 < ‖x‖ ^ 2 := by
    by_contra hcon
    have h0 : ‖x‖ ^ 2 = 0 := le_antisymm (not_lt.1 hcon) (by positivity)
    have hc : c = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by positivity).1 (hnA.symm.trans h0) i
        (Finset.mem_univ i)
      simpa using this
    have hd : d = 0 := by
      funext j
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by positivity).1 (hnB.symm.trans h0) j
        (Finset.mem_univ j)
      simpa using this
    exact hne (by rw [hc, hd]; rfl)
  -- the difference of the two quadratic forms is at most `‖A - B‖ * ‖x‖ ^ 2`
  have hdiff : RCLike.re (inner 𝕜 x (Matrix.toEuclideanLin A x)) -
      RCLike.re (inner 𝕜 x (Matrix.toEuclideanLin B x)) ≤ ‖A - B‖ * ‖x‖ ^ 2 := by
    rw [← map_sub, ← inner_sub_right, ← LinearMap.sub_apply, ← map_sub]
    refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have h := (A - B).l2_opNorm_mulVec x
    calc ‖x‖ * ‖Matrix.toEuclideanLin (A - B) x‖ ≤ ‖x‖ * (‖A - B‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = ‖A - B‖ * ‖x‖ ^ 2 := by ring
  have hfin : (hA.eigenvalues₀ k - hB.eigenvalues₀ k) * ‖x‖ ^ 2 ≤ ‖A - B‖ * ‖x‖ ^ 2 := by
    linarith
  exact le_of_mul_le_mul_right hfin hx0

open scoped Matrix.Norms.L2Operator in
/-- **Weyl's inequality**: the ordered eigenvalues of Hermitian matrices are `1`-Lipschitz in the
operator norm. Tao, Section 1.3. -/
theorem abs_eigenvalues₀_sub_eigenvalues₀_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    (k : Fin (Fintype.card n)) : |hA.eigenvalues₀ k - hB.eigenvalues₀ k| ≤ ‖A - B‖ := by
  refine abs_sub_le_iff.2 ⟨hA.eigenvalues₀_sub_eigenvalues₀_le hB k, ?_⟩
  rw [← norm_neg, neg_sub]
  exact hB.eigenvalues₀_sub_eigenvalues₀_le hA k

/-- The eigenvalues of two Hermitian matrices, indexed in the same way, vary together. -/
theorem monovary_eigenvalues (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Monovary hA.eigenvalues hB.eigenvalues := by
  intro i j hlt
  let e : n ≃ Fin (Fintype.card n) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  change hB.eigenvalues₀ (e i) < hB.eigenvalues₀ (e j) at hlt
  change hA.eigenvalues₀ (e i) ≤ hA.eigenvalues₀ (e j)
  refine hA.eigenvalues₀_antitone (le_of_lt ?_)
  by_contra hcon
  exact absurd (hB.eigenvalues₀_antitone (not_lt.1 hcon)) (not_le.2 hlt)

/-- The trace of a product of Hermitian matrices in terms of their eigenvalues and of the unitary
matrix between their eigenvectors. -/
theorem trace_mul_eq_sum (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace = ∑ i, ∑ j, (hA.eigenvalues i : 𝕜) * (hB.eigenvalues j : 𝕜) *
      ((‖(star (hA.eigenvectorUnitary : Matrix n n 𝕜) *
        (hB.eigenvectorUnitary : Matrix n n 𝕜)) i j‖ ^ 2 : ℝ) : 𝕜) := by
  set U : Matrix n n 𝕜 := (hA.eigenvectorUnitary : Matrix n n 𝕜) with hU
  set V : Matrix n n 𝕜 := (hB.eigenvectorUnitary : Matrix n n 𝕜) with hV
  set DA : Matrix n n 𝕜 := diagonal (RCLike.ofReal ∘ hA.eigenvalues) with hDA
  set DB : Matrix n n 𝕜 := diagonal (RCLike.ofReal ∘ hB.eigenvalues) with hDB
  have hAe : A = U * DA * star U := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  have hBe : B = V * DB * star V := by
    conv_lhs => rw [hB.spectral_theorem, Unitary.conjStarAlgAut_apply]
  set W : Matrix n n 𝕜 := star U * V with hW
  have hWs : star W = star V * U := by rw [hW, star_mul, star_star]
  have h1 : (A * B).trace = (DA * W * DB * star W).trace := by
    rw [hAe, hBe, hWs, hW, Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hDB, Matrix.mul_diagonal, hDA, Matrix.diagonal_mul, Matrix.star_apply, RCLike.star_def]
  simp only [Function.comp_apply]
  rw [RCLike.ofReal_pow, ← RCLike.mul_conj]
  ring

/-- The squared moduli of the entries of the unitary matrix between two eigenbases form a doubly
stochastic matrix. -/
theorem of_norm_sq_mem_doublyStochastic (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.of fun i j ↦ ‖(star (hA.eigenvectorUnitary : Matrix n n 𝕜) *
      (hB.eigenvectorUnitary : Matrix n n 𝕜)) i j‖ ^ 2) ∈ doublyStochastic ℝ n := by
  set U : Matrix n n 𝕜 := (hA.eigenvectorUnitary : Matrix n n 𝕜) with hU
  set V : Matrix n n 𝕜 := (hB.eigenvectorUnitary : Matrix n n 𝕜) with hV
  set W : Matrix n n 𝕜 := star U * V with hW
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hVV : V * star V = 1 := Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hUU' : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hVV' : star V * V = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have h1 : W * star W = 1 := by
    rw [hW, star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc V, hVV, Matrix.one_mul, hUU']
  have h2 : star W * W = 1 := by
    rw [hW, star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU, Matrix.one_mul, hVV']
  refine mem_doublyStochastic_iff_sum.2 ⟨fun i j ↦ sq_nonneg _, fun i ↦ ?_, fun j ↦ ?_⟩
  · have h := congrFun (congrFun h1 i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have h' : ((∑ j, ‖W i j‖ ^ 2 : ℝ) : 𝕜) = 1 := by
      rw [← h, RCLike.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.star_apply, RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]
    simpa using congrArg RCLike.re h'
  · have h := congrFun (congrFun h2 j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have h' : ((∑ i, ‖W i j‖ ^ 2 : ℝ) : 𝕜) = 1 := by
      rw [← h, RCLike.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.star_apply, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
    simpa using congrArg RCLike.re h'

/-- **Von Neumann's trace inequality** for Hermitian matrices: `tr (A B) ≤ ∑ i, λ i (A) λ i (B)`,
both families of eigenvalues being in the same order. -/
theorem re_trace_mul_le_sum_eigenvalues_mul (hA : A.IsHermitian) (hB : B.IsHermitian) :
    RCLike.re (A * B).trace ≤ ∑ i, hA.eigenvalues i * hB.eigenvalues i := by
  rw [hA.trace_mul_eq_sum hB, map_sum]
  simp_rw [map_sum, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  exact sum_sum_mul_mul_le_of_mem_doublyStochastic (hA.monovary_eigenvalues hB)
    (hA.of_norm_sq_mem_doublyStochastic hB)

/-- The Hoffman–Wielandt inequality, the eigenvalues being indexed by the index type. -/
theorem sum_sq_eigenvalues_sub_eigenvalues_le (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑ i, (hA.eigenvalues i - hB.eigenvalues i) ^ 2 ≤ RCLike.re ((A - B) * (A - B)).trace := by
  have hsq : ∀ {C : Matrix n n 𝕜} (hC : C.IsHermitian),
      RCLike.re (C * C).trace = ∑ i, hC.eigenvalues i ^ 2 := fun {C} hC ↦ by
    rw [← pow_two, hC.trace_pow_eq_sum_eigenvalues, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hexp : RCLike.re ((A - B) * (A - B)).trace =
      RCLike.re (A * A).trace + RCLike.re (B * B).trace - 2 * RCLike.re (A * B).trace := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub,
      Matrix.trace_mul_comm B A]
    simp only [map_sub]
    ring
  rw [hexp, hsq hA, hsq hB]
  have h := hA.re_trace_mul_le_sum_eigenvalues_mul hB
  have e : ∑ i, (hA.eigenvalues i - hB.eigenvalues i) ^ 2 =
      ∑ i, hA.eigenvalues i ^ 2 + ∑ i, hB.eigenvalues i ^ 2 -
        2 * ∑ i, hA.eigenvalues i * hB.eigenvalues i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e]
  linarith

/-- The number of eigenvalues of `A` at most `x` exceeds the number for `B` by at most the rank
of `A - B`. Otherwise some `y ≠ 0` would be a combination of eigenvectors of `A` for eigenvalues
at most `x`, orthogonal to the eigenvectors of `B` for eigenvalues at most `x`, and in the kernel
of `A - B`: then `⟪y, A y⟫ ≤ x ‖y‖ ^ 2 < ⟪y, B y⟫ = ⟪y, A y⟫`. -/
theorem card_eigenvalues_le_le_add_rank (hA : A.IsHermitian) (hB : B.IsHermitian) (x : ℝ) :
    Fintype.card {i // hA.eigenvalues i ≤ x} ≤
      Fintype.card {j // hB.eigenvalues j ≤ x} + (A - B).rank := by
  classical
  by_contra hcon
  rw [not_le] at hcon
  let SA := {i : n // hA.eigenvalues i ≤ x}
  let SB := {j : n // hB.eigenvalues j ≤ x}
  let Y : (SA → 𝕜) →ₗ[𝕜] EuclideanSpace 𝕜 n :=
    Fintype.linearCombination 𝕜 fun i : SA ↦ hA.eigenvectorBasis i
  let Ψ₁ : EuclideanSpace 𝕜 n →ₗ[𝕜] (SB → 𝕜) :=
    LinearMap.pi fun j : SB ↦ innerₛₗ 𝕜 (hB.eigenvectorBasis (j : n))
  let Ψ₂ : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n := Matrix.toEuclideanLin (A - B)
  let Φ : (SA → 𝕜) →ₗ[𝕜] (SB → 𝕜) × LinearMap.range Ψ₂ :=
    (Ψ₁.comp Y).prod (Ψ₂.rangeRestrict.comp Y)
  have hrank : Module.finrank 𝕜 (LinearMap.range Ψ₂) = (A - B).rank := by
    exact (rank_eq_finrank_range_toLin (A - B) (EuclideanSpace.basisFun n 𝕜).toBasis
      (EuclideanSpace.basisFun n 𝕜).toBasis).symm
  have hker : LinearMap.ker Φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, hrank]
    exact hcon)
  obtain ⟨c, hmem, hne⟩ := (Submodule.ne_bot_iff _).1 hker
  have hΦ := LinearMap.mem_ker.1 hmem
  set y : EuclideanSpace 𝕜 n := ∑ i, c i • hA.eigenvectorBasis (i : n) with hydef
  have hYc : Y c = y := by
    simp only [Y, Fintype.linearCombination_apply, hydef]
  have h1 : ∀ j : SB, inner 𝕜 (hB.eigenvectorBasis (j : n)) y = 0 := fun j ↦ by
    have h := congrFun (congrArg Prod.fst hΦ) j
    simpa [Φ, Ψ₁, hYc] using h
  have h2 : Matrix.toEuclideanLin A y = Matrix.toEuclideanLin B y := by
    have h := congrArg Subtype.val (congrArg Prod.snd hΦ)
    change Matrix.toEuclideanLin (A - B) (Y c) = 0 at h
    rw [hYc, map_sub, LinearMap.sub_apply] at h
    exact sub_eq_zero.1 h
  -- the coefficients of `y` in the eigenbasis of `B`
  let d : n → 𝕜 := fun j ↦ inner 𝕜 (hB.eigenvectorBasis j) y
  have hy' : ∑ j, d j • hB.eigenvectorBasis j = y := hB.eigenvectorBasis.sum_repr' y
  have hnA : ‖y‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 :=
    hA.norm_sq_sum_smul_eigenvectorBasis Subtype.val_injective c
  have hnB : ‖y‖ ^ 2 = ∑ j, ‖d j‖ ^ 2 := by
    have h := hB.norm_sq_sum_smul_eigenvectorBasis Function.injective_id d
    simp only [id] at h
    rwa [hy'] at h
  have hqA : RCLike.re (inner 𝕜 y (Matrix.toEuclideanLin A y)) ≤ x * ‖y‖ ^ 2 := by
    rw [hydef, hA.re_inner_toEuclideanLin_sum_smul_eigenvectorBasis Subtype.val_injective c,
      ← hydef, hnA, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right i.2 (by positivity)
  have hqB : RCLike.re (inner 𝕜 y (Matrix.toEuclideanLin B y)) =
      ∑ j, hB.eigenvalues j * ‖d j‖ ^ 2 := by
    have h := hB.re_inner_toEuclideanLin_sum_smul_eigenvectorBasis Function.injective_id d
    simp only [id] at h
    rwa [hy'] at h
  have hy0 : 0 < ‖y‖ ^ 2 := by
    by_contra hc0
    have h0 : ‖y‖ ^ 2 = 0 := le_antisymm (not_lt.1 hc0) (by positivity)
    have hc : c = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by positivity).1 (hnA.symm.trans h0) i
        (Finset.mem_univ i)
      simpa using this
    exact hne hc
  have hterm : ∀ j, 0 ≤ (hB.eigenvalues j - x) * ‖d j‖ ^ 2 := fun j ↦ by
    by_cases hj : hB.eigenvalues j ≤ x
    · have hd : d j = 0 := h1 ⟨j, hj⟩
      simp [hd]
    · exact mul_nonneg (sub_nonneg.2 (not_le.1 hj).le) (sq_nonneg _)
  have hpos : 0 < ∑ j, (hB.eigenvalues j - x) * ‖d j‖ ^ 2 := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hterm j) fun h0 ↦ ?_
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm j).1 h0.symm
    have hd : ∀ j, ‖d j‖ ^ 2 = 0 := fun j ↦ by
      by_cases hj : hB.eigenvalues j ≤ x
      · have hd : d j = 0 := h1 ⟨j, hj⟩
        simp [hd]
      · rcases mul_eq_zero.1 (hz j (Finset.mem_univ j)) with h | h
        · exact absurd (sub_eq_zero.1 h) (ne_of_gt (not_le.1 hj))
        · exact h
    rw [hnB, Finset.sum_congr rfl fun j _ ↦ hd j, Finset.sum_const_zero] at hy0
    exact lt_irrefl _ hy0
  have hsum : ∑ j, (hB.eigenvalues j - x) * ‖d j‖ ^ 2 =
      RCLike.re (inner 𝕜 y (Matrix.toEuclideanLin B y)) - x * ‖y‖ ^ 2 := by
    rw [hqB, hnB, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h2] at hqA
  linarith

/-- The Stieltjes transform of the spectral measure of a Hermitian matrix as an integral of its
distribution function, `s (z) = ∫ F (t) (t - z)⁻² dt`, with the integrability of the integrand. -/
private theorem resolventTransform_realSpectralMeasure_eq_integral_Iic_aux (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun t : ℝ ↦
      (A.realSpectralMeasure.real (Set.Iic t) : ℂ) * (((t : ℂ) - z)⁻¹) ^ 2) ∧
    resolventTransform A.realSpectralMeasure z =
      ∫ t : ℝ, (A.realSpectralMeasure.real (Set.Iic t) : ℂ) * (((t : ℂ) - z)⁻¹) ^ 2 := by
  classical
  set g : ℝ → ℂ := fun t ↦ (((t : ℂ) - z)⁻¹) ^ 2 with hg
  have hgint : Integrable g := Complex.integrable_inv_ofReal_sub_sq hz
  have hF : (fun t : ℝ ↦ (A.realSpectralMeasure.real (Set.Iic t) : ℂ) * g t) =
      fun t ↦ (Fintype.card n : ℂ)⁻¹ * ∑ i, (Set.Ici (hA.eigenvalues i)).indicator g t := by
    funext t
    rw [hA.realSpectralMeasure_eq, Measure.empirical_real_apply _ measurableSet_Iic,
      Finset.card_filter]
    push_cast
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : hA.eigenvalues i ≤ t <;> simp [h]
  have hind : ∀ i, Integrable ((Set.Ici (hA.eigenvalues i)).indicator g) := fun i ↦
    hgint.indicator measurableSet_Ici
  change Integrable (fun t : ℝ ↦ (A.realSpectralMeasure.real (Set.Iic t) : ℂ) * g t) ∧
    resolventTransform A.realSpectralMeasure z =
      ∫ t : ℝ, (A.realSpectralMeasure.real (Set.Iic t) : ℂ) * g t
  rw [hF]
  refine ⟨(integrable_finsetSum _ fun i _ ↦ hind i).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hind i,
    hA.resolventTransform_realSpectralMeasure]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    Complex.integral_Ioi_inv_ofReal_sub_sq hz]

/-- **The Stieltjes transform of the spectral measure of a Hermitian matrix in terms of its
distribution function**: `s (z) = ∫ F (t) (t - z)⁻² dt`, where `F (t)` is the proportion of
eigenvalues at most `t`. -/
theorem resolventTransform_realSpectralMeasure_eq_integral_Iic (hA : A.IsHermitian) {z : ℂ}
    (hz : z.im ≠ 0) :
    resolventTransform A.realSpectralMeasure z =
      ∫ t : ℝ, (A.realSpectralMeasure.real (Set.Iic t) : ℂ) * (((t : ℂ) - z)⁻¹) ^ 2 :=
  (hA.resolventTransform_realSpectralMeasure_eq_integral_Iic_aux hz).2

/-- **The Hoffman–Wielandt inequality**: `∑ k, (λ_k (A) - λ_k (B)) ^ 2 ≤ tr ((A - B) ^ 2)` for
Hermitian matrices, with both families of eigenvalues in decreasing order.
Anderson–Guionnet–Zeitouni, Lemma 2.1.19 and Remark 2.1.20. -/
theorem sum_sq_eigenvalues₀_sub_eigenvalues₀_le (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑ k, (hA.eigenvalues₀ k - hB.eigenvalues₀ k) ^ 2 ≤ RCLike.re ((A - B) * (A - B)).trace := by
  refine le_of_eq_of_le ?_ (hA.sum_sq_eigenvalues_sub_eigenvalues_le hB)
  exact ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm.sum_comp
    fun k ↦ (hA.eigenvalues₀ k - hB.eigenvalues₀ k) ^ 2).symm

/-- Linear statistics of a Lipschitz function are Lipschitz in the normalized Hilbert–Schmidt
norm: `|∫ f dμ_A - ∫ f dμ_B| ≤ K * √(N⁻¹ tr ((A - B) ^ 2))`. -/
theorem abs_integral_realSpectralMeasure_sub_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    {f : ℝ → ℝ} {K : NNReal} (hf : LipschitzWith K f) :
    |∫ x, f x ∂A.realSpectralMeasure - ∫ x, f x ∂B.realSpectralMeasure| ≤
      K * √((Fintype.card n : ℝ)⁻¹ * RCLike.re ((A - B) * (A - B)).trace) := by
  rw [hA.integral_realSpectralMeasure, hB.integral_realSpectralMeasure, ← smul_sub,
    ← Finset.sum_sub_distrib, smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast]
  set N : ℝ := (Fintype.card n : ℝ) with hN
  set S : ℝ := ∑ i, (hA.eigenvalues i - hB.eigenvalues i) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hHW : S ≤ RCLike.re ((A - B) * (A - B)).trace :=
    hA.sum_sq_eigenvalues_sub_eigenvalues_le hB
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have h1 : |∑ i, (f (hA.eigenvalues i) - f (hB.eigenvalues i))| ≤
      K * ∑ i, |hA.eigenvalues i - hB.eigenvalues i| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have := hf.dist_le_mul (hA.eigenvalues i) (hB.eigenvalues i)
    rwa [Real.dist_eq, Real.dist_eq] at this
  have h2 : ∑ i, |hA.eigenvalues i - hB.eigenvalues i| ≤ √(N * S) := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset n))
      (f := fun i ↦ |hA.eigenvalues i - hB.eigenvalues i|)
    simp only [sq_abs, Finset.card_univ] at h
    exact (le_abs_self _).trans (Real.abs_le_sqrt h)
  have h3 : N⁻¹ * √(N * S) ≤ √(N⁻¹ * RCLike.re ((A - B) * (A - B)).trace) := by
    rcases eq_or_lt_of_le hN0 with h0 | hpos
    · rw [← h0]
      simp
    · have e : N⁻¹ * S = N⁻¹ ^ 2 * (N * S) := by
        field_simp
      have e' : N⁻¹ * √(N * S) = √(N⁻¹ * S) := by
        rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 hN0)]
      rw [e']
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hHW (inv_nonneg.2 hN0))
  calc N⁻¹ * |∑ i, (f (hA.eigenvalues i) - f (hB.eigenvalues i))|
      ≤ N⁻¹ * (K * √(N * S)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg))
          (inv_nonneg.2 hN0)
    _ = K * (N⁻¹ * √(N * S)) := by ring
    _ ≤ K * √(N⁻¹ * RCLike.re ((A - B) * (A - B)).trace) :=
        mul_le_mul_of_nonneg_left h3 K.coe_nonneg

/-- **The rank inequality**: the distribution functions of the spectral measures of two
Hermitian matrices differ by at most `rank (A - B) / N`. Bai–Silverstein, Theorem A.43. -/
theorem abs_realSpectralMeasure_Iic_sub_le (hA : A.IsHermitian) (hB : B.IsHermitian) (x : ℝ) :
    |A.realSpectralMeasure.real (Set.Iic x) - B.realSpectralMeasure.real (Set.Iic x)| ≤
      (A - B).rank / Fintype.card n := by
  classical
  have hF : ∀ {C : Matrix n n 𝕜} (hC : C.IsHermitian), C.realSpectralMeasure.real (Set.Iic x) =
      (Fintype.card {i // hC.eigenvalues i ≤ x} : ℝ) / Fintype.card n := fun {C} hC ↦ by
    rw [hC.realSpectralMeasure_eq, Measure.empirical_real_apply _ measurableSet_Iic,
      Fintype.card_subtype, inv_mul_eq_div]
    rfl
  rw [hF hA, hF hB, ← sub_div, abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [abs_sub_le_iff]
  have h1 := hA.card_eigenvalues_le_le_add_rank hB x
  have h2 := hB.card_eigenvalues_le_le_add_rank hA x
  rw [show B - A = -(A - B) by abel, rank_neg] at h2
  have h1' : (Fintype.card {i // hA.eigenvalues i ≤ x} : ℝ) ≤
      Fintype.card {j // hB.eigenvalues j ≤ x} + (A - B).rank := by exact_mod_cast h1
  have h2' : (Fintype.card {i // hB.eigenvalues i ≤ x} : ℝ) ≤
      Fintype.card {j // hA.eigenvalues j ≤ x} + (A - B).rank := by exact_mod_cast h2
  constructor <;> linarith

/-- The Stieltjes transforms of the spectral measures of two Hermitian matrices differ by at
most `π * rank (A - B) / (N * |im z|)`. -/
theorem norm_resolventTransform_realSpectralMeasure_sub_le (hA : A.IsHermitian)
    (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    ‖resolventTransform A.realSpectralMeasure z - resolventTransform B.realSpectralMeasure z‖ ≤
      Real.pi * (A - B).rank / (Fintype.card n * |z.im|) := by
  obtain ⟨hiA, hsA⟩ := hA.resolventTransform_realSpectralMeasure_eq_integral_Iic_aux hz
  obtain ⟨hiB, hsB⟩ := hB.resolventTransform_realSpectralMeasure_eq_integral_Iic_aux hz
  rw [hsA, hsB, ← integral_sub hiA hiB]
  refine (norm_integral_le_of_norm_le
    (g := fun t : ℝ ↦ ((A - B).rank / Fintype.card n : ℝ) * ‖(((t : ℂ) - z)⁻¹) ^ 2‖)
    ((Complex.integrable_inv_ofReal_sub_sq hz).norm.const_mul _)
    (Eventually.of_forall fun t ↦ ?_)).trans (le_of_eq ?_)
  · rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hA.abs_realSpectralMeasure_Iic_sub_le hB t)
      (norm_nonneg _)
  · rw [integral_const_mul, Complex.integral_norm_inv_ofReal_sub_sq hz, div_mul_div_comm]
    ring

end IsHermitian

/-- The ordered eigenvalues depend continuously on the Hermitian matrix. -/
theorem continuous_eigenvalues₀ :
    Continuous fun A : {A : Matrix n n 𝕜 // A.IsHermitian} ↦ A.2.eigenvalues₀ := by
  refine continuous_pi fun k ↦ ?_
  open scoped Matrix.Norms.L2Operator in
  exact (LipschitzWith.of_dist_le_mul (K := 1) fun A B ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
    exact A.2.abs_eigenvalues₀_sub_eigenvalues₀_le B.2 k).continuous

/-- A linear statistic of a continuous function depends continuously on the Hermitian matrix. -/
theorem continuous_integral_realSpectralMeasure {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun A : {A : Matrix n n 𝕜 // A.IsHermitian} ↦
      ∫ x, f x ∂A.1.realSpectralMeasure := by
  have h : (fun A : {A : Matrix n n 𝕜 // A.IsHermitian} ↦ ∫ x, f x ∂A.1.realSpectralMeasure) =
      fun A ↦ (Fintype.card n : ℝ)⁻¹ * ∑ i, f (A.2.eigenvalues₀
        ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)) := by
    funext A
    rw [A.2.integral_realSpectralMeasure]
    rfl
  rw [h]
  exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦
    hf.comp ((continuous_apply _).comp continuous_eigenvalues₀))

end Matrix
