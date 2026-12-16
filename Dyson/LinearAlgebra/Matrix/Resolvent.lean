/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.LinearAlgebra.Matrix.SpectralMeasure
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The resolvent of a Hermitian matrix

The resolvent, or Green function, of a square matrix `A` at a complex number `z` is the matrix
`(A - z)⁻¹`. For a Hermitian matrix it is defined for every `z` off the real axis, and it is the
object through which the Stieltjes transform of the spectral measure is studied: the transform
is its normalized trace.

## Main definitions

* `Matrix.greenFunction A z`: the matrix `(A - z • 1)⁻¹`.

## Main results

* `Matrix.IsHermitian.greenFunction_eq`: the resolvent in the eigenbasis of `A`.
* `Matrix.IsHermitian.sub_smul_mul_greenFunction`, `Matrix.IsHermitian.greenFunction_mul_sub_smul`:
  it is the inverse of `A - z`.
* `Matrix.IsHermitian.greenFunction_sub_greenFunction`: the first resolvent identity,
  `G z - G w = (z - w) • (G z * G w)`.
* `Matrix.IsHermitian.greenFunction_sub_greenFunction_of_isHermitian`: the second resolvent
  identity, `G_A z - G_B z = G_A z * (B - A) * G_B z`.
* `Matrix.IsHermitian.sum_normSq_greenFunction_apply`: the Ward identity,
  `∑ j, ‖G i j‖ ^ 2 = im (G i i) / im z`.
* `Matrix.IsHermitian.norm_greenFunction_apply_le`, `Matrix.IsHermitian.l2_opNorm_greenFunction_le`:
  the entries and the operator norm of the resolvent are at most `1 / |im z|`.
* `Matrix.IsHermitian.greenFunction_apply_self`: the Schur complement formula for a diagonal
  entry.
* `Matrix.IsHermitian.normSq_apply_le_of_mulVec_eq`: an entry of an eigenvector is controlled by
  a diagonal entry of the resolvent.

## Conventions and junk values

The sign convention is `(A - z)⁻¹`, that of random matrix theory, so that the trace is the
Stieltjes transform with kernel `(x - z)⁻¹`. Mathlib's `resolvent A z` is `(z - A)⁻¹`, the
opposite sign; see `Matrix.greenFunction_eq_neg_resolvent`.

`Matrix.greenFunction A z` is defined for every matrix and every `z`. Where `A - z` is not
invertible it is the zero matrix, as for mathlib's matrix inverse. Results that need a meaningful
value assume that `A` is Hermitian and `z.im ≠ 0`.

## References

* Bourgade, *The local semicircle law* (chapter draft, January 2026), Section 2.3, for real
  symmetric matrices. Lemma 2.2 gives the entry bound (2.5), Ward identity (2.6) and resolvent
  expansion (2.7). Lemma 2.4 gives the Schur complement formula (2.15).
* Anderson, Guionnet, Zeitouni, *An introduction to random matrices*, Section 2.4.
-/

@[expose] public section

open scoped ComplexConjugate
open Filter Topology

theorem Ring.inverse_neg {R : Type*} [Ring R] (a : R) : Ring.inverse (-a) = -Ring.inverse a := by
  by_cases h : IsUnit a
  · obtain ⟨u, rfl⟩ := h
    rw [← Units.val_neg, Ring.inverse_unit, Ring.inverse_unit, inv_neg, Units.val_neg]
  · rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ (by simpa using h), neg_zero]

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **resolvent**, or **Green function**, of a square matrix: `(A - z)⁻¹`. -/
noncomputable def greenFunction (A : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  (A - z • (1 : Matrix n n ℂ))⁻¹

/-- The relation with mathlib's `resolvent`, which has the opposite sign. -/
theorem greenFunction_eq_neg_resolvent (A : Matrix n n ℂ) (z : ℂ) :
    A.greenFunction z = -resolvent A z := by
  rw [greenFunction, resolvent, nonsing_inv_eq_ringInverse, ← Ring.inverse_neg,
    Algebra.algebraMap_eq_smul_one, neg_sub]

/-- The quadratic form of the Schur complement formula: for the row `a = (A i k)` of `A` with
its diagonal entry removed, and the resolvent `G⁽ⁱ⁾` of the minor of `A` obtained by removing row
and column `i`,

`schurForm A z i = ∑ k l ≠ i, A i k * G⁽ⁱ⁾ k l * A l i`.

For a Hermitian matrix this is `a * G⁽ⁱ⁾ * aᴴ`, and `G i i = (A i i - z - schurForm A z i)⁻¹`. -/
noncomputable def schurForm (A : Matrix n n ℂ) (z : ℂ) (i : n) : ℂ :=
  ∑ k : {k // k ≠ i}, ∑ l : {l // l ≠ i},
    A i k * (A.submatrix (↑) (↑) : Matrix {k // k ≠ i} {k // k ≠ i} ℂ).greenFunction z k l * A l i

/-- The resolvent is a measurable function of the matrix. -/
theorem measurable_greenFunction (z : ℂ) :
    Measurable fun A : Matrix n n ℂ ↦ A.greenFunction z := by
  refine Matrix.measurable_iff.2 fun i j ↦ ?_
  have hsub : Continuous fun A : Matrix n n ℂ ↦ A - z • (1 : Matrix n n ℂ) :=
    continuous_id.sub continuous_const
  have hdet : Measurable fun A : Matrix n n ℂ ↦ (A - z • (1 : Matrix n n ℂ)).det :=
    hsub.matrix_det.measurable
  have hadj : Measurable fun A : Matrix n n ℂ ↦ (A - z • (1 : Matrix n n ℂ)).adjugate i j :=
    (hsub.matrix_adjugate.matrix_elem i j).measurable
  have h : (fun A : Matrix n n ℂ ↦ A.greenFunction z i j) = fun A ↦
      ((A - z • (1 : Matrix n n ℂ)).det)⁻¹ * (A - z • (1 : Matrix n n ℂ)).adjugate i j := by
    funext A
    rw [greenFunction, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [h]
  exact hdet.inv.mul hadj

open scoped Matrix.Norms.L2Operator in
/-- A bilinear form is bounded by the operator norm of its matrix. -/
theorem norm_sum_sum_mul_mul_le (B : Matrix n n ℂ) (a b : n → ℂ) :
    ‖∑ k, ∑ l, a k * B k l * b l‖ ≤ ‖B‖ * (√(∑ k, ‖a k‖ ^ 2) * √(∑ l, ‖b l‖ ^ 2)) := by
  let x : EuclideanSpace ℂ n := WithLp.toLp 2 fun k ↦ conj (a k)
  let y : EuclideanSpace ℂ n := WithLp.toLp 2 b
  have hx : ‖x‖ = √(∑ k, ‖a k‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [x]
  have hy : ‖y‖ = √(∑ l, ‖b l‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
  have hinner : ∑ k, ∑ l, a k * B k l * b l =
      inner ℂ x ((EuclideanSpace.equiv n ℂ).symm (B *ᵥ y)) := by
    simp [x, y, PiLp.inner_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm,
      mul_left_comm]
  rw [hinner]
  refine (norm_inner_le_norm _ _).trans ?_
  have h := B.l2_opNorm_mulVec y
  rw [hx]
  calc √(∑ k, ‖a k‖ ^ 2) * ‖(EuclideanSpace.equiv n ℂ).symm (B *ᵥ y)‖
      ≤ √(∑ k, ‖a k‖ ^ 2) * (‖B‖ * ‖y‖) := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = ‖B‖ * (√(∑ k, ‖a k‖ ^ 2) * √(∑ l, ‖b l‖ ^ 2)) := by
        rw [hy]
        ring

namespace IsHermitian

variable {A B : Matrix n n ℂ} {z w : ℂ}

/-- The inverse of `A - z` in the eigenbasis of a Hermitian matrix `A`. -/
theorem conjStarAlgAut_diagonal_mul_sub_smul (hA : A.IsHermitian) (hz : z.im ≠ 0) :
    Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
      (diagonal fun i ↦ ((hA.eigenvalues i : ℂ) - z)⁻¹) * (A - z • (1 : Matrix n n ℂ)) = 1 := by
  have hne : ∀ i, (hA.eigenvalues i : ℂ) - z ≠ 0 := fun i ↦ Complex.ofReal_sub_ne_zero hz _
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

/-- The resolvent of a Hermitian matrix in its eigenbasis. -/
theorem greenFunction_eq (hA : A.IsHermitian) (hz : z.im ≠ 0) :
    A.greenFunction z = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
      (diagonal fun i ↦ ((hA.eigenvalues i : ℂ) - z)⁻¹) :=
  inv_eq_left_inv (hA.conjStarAlgAut_diagonal_mul_sub_smul hz)

/-- For a Hermitian matrix `A` and `z` off the real axis, `A - z` is invertible. -/
theorem isUnit_det_sub_smul (hA : A.IsHermitian) (hz : z.im ≠ 0) :
    IsUnit (A - z • (1 : Matrix n n ℂ)).det :=
  isUnit_det_of_left_inverse (hA.conjStarAlgAut_diagonal_mul_sub_smul hz)

theorem sub_smul_mul_greenFunction (hA : A.IsHermitian) (hz : z.im ≠ 0) :
    (A - z • (1 : Matrix n n ℂ)) * A.greenFunction z = 1 :=
  mul_nonsing_inv _ (hA.isUnit_det_sub_smul hz)

theorem greenFunction_mul_sub_smul (hA : A.IsHermitian) (hz : z.im ≠ 0) :
    A.greenFunction z * (A - z • (1 : Matrix n n ℂ)) = 1 :=
  nonsing_inv_mul _ (hA.isUnit_det_sub_smul hz)

/-- **The first resolvent identity.** -/
theorem greenFunction_sub_greenFunction (hA : A.IsHermitian) (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    A.greenFunction z - A.greenFunction w = (z - w) • (A.greenFunction z * A.greenFunction w) := by
  have h1 := hA.greenFunction_mul_sub_smul hz
  have h2 := hA.sub_smul_mul_greenFunction hw
  have h3 : (A - w • (1 : Matrix n n ℂ)) - (A - z • (1 : Matrix n n ℂ)) =
      (z - w) • (1 : Matrix n n ℂ) := by
    rw [sub_smul]
    abel
  calc A.greenFunction z - A.greenFunction w
      = A.greenFunction z * ((A - w • (1 : Matrix n n ℂ)) * A.greenFunction w) -
          A.greenFunction z * (A - z • (1 : Matrix n n ℂ)) * A.greenFunction w := by
        rw [h1, h2, mul_one, one_mul]
    _ = A.greenFunction z * ((A - w • (1 : Matrix n n ℂ)) - (A - z • (1 : Matrix n n ℂ))) *
          A.greenFunction w := by
        rw [mul_assoc (A.greenFunction z) (A - z • (1 : Matrix n n ℂ)), ← mul_sub, ← sub_mul,
          mul_assoc]
    _ = (z - w) • (A.greenFunction z * A.greenFunction w) := by
        rw [h3, mul_smul_comm, mul_one, smul_mul_assoc]

/-- **The second resolvent identity.** -/
theorem greenFunction_sub_greenFunction_of_isHermitian (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hz : z.im ≠ 0) :
    A.greenFunction z - B.greenFunction z = A.greenFunction z * (B - A) * B.greenFunction z := by
  have h1 := hA.greenFunction_mul_sub_smul hz
  have h2 := hB.sub_smul_mul_greenFunction hz
  have h3 : (B - z • (1 : Matrix n n ℂ)) - (A - z • (1 : Matrix n n ℂ)) = B - A := by abel
  calc A.greenFunction z - B.greenFunction z
      = A.greenFunction z * ((B - z • (1 : Matrix n n ℂ)) * B.greenFunction z) -
          A.greenFunction z * (A - z • (1 : Matrix n n ℂ)) * B.greenFunction z := by
        rw [h1, h2, mul_one, one_mul]
    _ = A.greenFunction z * ((B - z • (1 : Matrix n n ℂ)) - (A - z • (1 : Matrix n n ℂ))) *
          B.greenFunction z := by
        rw [mul_assoc (A.greenFunction z) (A - z • (1 : Matrix n n ℂ)), ← mul_sub, ← sub_mul,
          mul_assoc]
    _ = A.greenFunction z * (B - A) * B.greenFunction z := by rw [h3]

/-- The adjoint of the resolvent at `z` is the resolvent at the conjugate of `z`. -/
theorem conjTranspose_greenFunction (hA : A.IsHermitian) (z : ℂ) :
    (A.greenFunction z)ᴴ = A.greenFunction (conj z) := by
  rw [greenFunction, greenFunction, conjTranspose_nonsing_inv, conjTranspose_sub,
    conjTranspose_smul, conjTranspose_one, hA.eq]
  rfl

/-- The Stieltjes transform of the spectral measure is the normalized trace of the resolvent. -/
theorem resolventTransform_realSpectralMeasure_eq_trace_greenFunction (hA : A.IsHermitian)
    (hz : z.im ≠ 0) :
    MeasureTheory.resolventTransform A.realSpectralMeasure z =
      (Fintype.card n : ℂ)⁻¹ * (A.greenFunction z).trace :=
  hA.resolventTransform_realSpectralMeasure_eq_trace hz

/-- **The Ward identity**: `∑ j, ‖G i j‖ ^ 2 = im (G i i) / im z`.
For the real symmetric case see Bourgade, chapter draft, Lemma 2.2, (2.6). -/
theorem sum_normSq_greenFunction_apply (hA : A.IsHermitian) (hz : z.im ≠ 0) (i : n) :
    ∑ j, ‖A.greenFunction z i j‖ ^ 2 = (A.greenFunction z i i).im / z.im := by
  have hid := hA.greenFunction_sub_greenFunction hz (w := conj z) (by simpa using hz)
  rw [← hA.conjTranspose_greenFunction] at hid
  have hii : (A.greenFunction z - (A.greenFunction z)ᴴ) i i =
      ((z - conj z) • (A.greenFunction z * (A.greenFunction z)ᴴ)) i i := by rw [hid]
  rw [Matrix.sub_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.mul_apply,
    smul_eq_mul] at hii
  simp only [Matrix.conjTranspose_apply] at hii
  have hsum : ∑ j, A.greenFunction z i j * star (A.greenFunction z i j) =
      ((∑ j, ‖A.greenFunction z i j‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [hsum, Complex.star_def, Complex.sub_conj, Complex.sub_conj] at hii
  have him := congrArg Complex.im hii
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.mul_re, mul_zero, add_zero, mul_one, sub_zero, zero_add] at him
  field_simp
  linarith

/-- For `z` in the upper half plane, the diagonal entries of the resolvent have positive
imaginary part. -/
theorem im_greenFunction_apply_self_pos (hA : A.IsHermitian) (hz : 0 < z.im) (i : n) :
    0 < (A.greenFunction z i i).im := by
  have hW := hA.sum_normSq_greenFunction_apply hz.ne' i
  by_contra hneg
  have h0 : ∑ j, ‖A.greenFunction z i j‖ ^ 2 ≤ 0 := by
    rw [hW]
    exact div_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) hz.le
  have hzero : ∀ j, A.greenFunction z i j = 0 := fun j ↦ by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ sq_nonneg ‖A.greenFunction z i j‖)).1
      (le_antisymm h0 (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)) j (Finset.mem_univ j)
    simpa using h1
  have h1 := congrFun (congrFun (hA.greenFunction_mul_sub_smul hz.ne') i) i
  rw [Matrix.mul_apply] at h1
  simp [hzero] at h1

/-- The entries of the resolvent are at most `1 / |im z|` in absolute value. -/
theorem norm_greenFunction_apply_le (hA : A.IsHermitian) (hz : z.im ≠ 0) (i j : n) :
    ‖A.greenFunction z i j‖ ≤ |z.im|⁻¹ := by
  have ha : 0 < |z.im|⁻¹ := inv_pos.2 (abs_pos.2 hz)
  have hW := hA.sum_normSq_greenFunction_apply hz
  have him : ∀ k, (A.greenFunction z k k).im / z.im ≤ ‖A.greenFunction z k k‖ * |z.im|⁻¹ :=
    fun k ↦ (le_abs_self _).trans (by
      rw [abs_div, div_eq_mul_inv]
      gcongr
      exact Complex.abs_im_le_norm _)
  have hsingle : ∀ k l, ‖A.greenFunction z k l‖ ^ 2 ≤ ‖A.greenFunction z k k‖ * |z.im|⁻¹ :=
    fun k l ↦ ((Finset.single_le_sum (f := fun l ↦ ‖A.greenFunction z k l‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l)).trans (hW k).le).trans (him k)
  have hdiag : ‖A.greenFunction z i i‖ ≤ |z.im|⁻¹ := by
    by_contra h
    have := hsingle i i
    nlinarith [norm_nonneg (A.greenFunction z i i), not_le.1 h]
  have hsq : ‖A.greenFunction z i j‖ ^ 2 ≤ |z.im|⁻¹ ^ 2 := by
    nlinarith [hsingle i j, norm_nonneg (A.greenFunction z i i)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) ha.le two_ne_zero).1 hsq

open scoped Matrix.Norms.L2Operator in
/-- The operator norm of the resolvent is at most `1 / |im z|`. -/
theorem l2_opNorm_greenFunction_le (hA : A.IsHermitian) (hz : z.im ≠ 0) :
    ‖A.greenFunction z‖ ≤ |z.im|⁻¹ := by
  rw [hA.greenFunction_eq hz, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
    Complex.norm_inv_ofReal_sub_le hz _

open scoped Matrix.Norms.L2Operator in
/-- A bilinear form in the resolvent of a Hermitian matrix is bounded by `1 / |im z|`. -/
theorem norm_sum_sum_mul_greenFunction_mul_le (hA : A.IsHermitian) (hz : z.im ≠ 0)
    (a b : n → ℂ) :
    ‖∑ k, ∑ l, a k * A.greenFunction z k l * b l‖ ≤
      |z.im|⁻¹ * (√(∑ k, ‖a k‖ ^ 2) * √(∑ l, ‖b l‖ ^ 2)) :=
  ((A.greenFunction z).norm_sum_sum_mul_mul_le a b).trans
    (mul_le_mul_of_nonneg_right (hA.l2_opNorm_greenFunction_le hz) (by positivity))

/-- The resolvent of a Hermitian matrix is continuous off the real axis. -/
theorem continuousAt_greenFunction (hA : A.IsHermitian) (hz : z.im ≠ 0) :
    ContinuousAt (fun w ↦ A.greenFunction w) z := by
  have hdet := hA.isUnit_det_sub_smul hz
  have h1 : ContinuousAt Inv.inv (A - z • (1 : Matrix n n ℂ)) :=
    continuousAt_matrix_inv _ (by
      rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ hdet.ne_zero)
  have h2 : Continuous fun w : ℂ ↦ A - w • (1 : Matrix n n ℂ) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  exact h1.comp (f := fun w : ℂ ↦ A - w • (1 : Matrix n n ℂ)) h2.continuousAt

/-- The derivative of the resolvent in `z` is its square. -/
theorem hasDerivAt_greenFunction (hA : A.IsHermitian) (hz : z.im ≠ 0) :
    HasDerivAt (fun w ↦ A.greenFunction w) (A.greenFunction z * A.greenFunction z) z := by
  have key : ∀ i j, HasDerivAt (fun w ↦ A.greenFunction w i j)
      ((A.greenFunction z * A.greenFunction z) i j) z := by
    intro i j
    rw [hasDerivAt_iff_tendsto_slope]
    have hc := hA.continuousAt_greenFunction hz
    have hcont : Tendsto (fun w ↦ (A.greenFunction w * A.greenFunction z) i j) (𝓝 z)
        (𝓝 ((A.greenFunction z * A.greenFunction z) i j)) := by
      simp only [Matrix.mul_apply]
      refine tendsto_finsetSum _ fun k _ ↦ Tendsto.mul ?_ tendsto_const_nhds
      exact ((continuous_id.matrix_elem i k).continuousAt.comp hc).tendsto
    refine (hcont.mono_left nhdsWithin_le_nhds).congr' ?_
    have hev : ∀ᶠ w in 𝓝[≠] z, w.im ≠ 0 :=
      nhdsWithin_le_nhds (Complex.continuous_im.continuousAt.eventually_ne hz)
    filter_upwards [hev, self_mem_nhdsWithin] with w hw hwz
    have hid := hA.greenFunction_sub_greenFunction hw hz
    have h := congrFun (congrFun hid i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h
    rw [slope_def_field, h]
    field_simp [sub_ne_zero.2 hwz]
  exact hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ key i j

/-- **The Schur complement formula** for a diagonal entry of the resolvent, in terms of the
resolvent of the minor obtained by removing row and column `i`:

`G i i = (A i i - z - ∑ k l ≠ i, A i k * G⁽ⁱ⁾ k l * A l i)⁻¹`.

For the real symmetric case see Bourgade, chapter draft, Lemma 2.4, (2.15). -/
theorem greenFunction_apply_self (hA : A.IsHermitian) (hz : z.im ≠ 0) (i : n) :
    A.greenFunction z i i =
      (A i i - z - ∑ k : {k // k ≠ i}, ∑ l : {l // l ≠ i},
        A i k * (A.submatrix (↑) (↑) : Matrix {k // k ≠ i} {k // k ≠ i} ℂ).greenFunction z k l *
          A l i)⁻¹ := by
  have hA' : (A.submatrix (↑) (↑) : Matrix {k // k ≠ i} {k // k ≠ i} ℂ).IsHermitian :=
    hA.submatrix _
  have hGM := hA.greenFunction_mul_sub_smul hz
  have hMG' := hA'.sub_smul_mul_greenFunction hz
  set G := A.greenFunction z with hG
  set G' := (A.submatrix (↑) (↑) : Matrix {k // k ≠ i} {k // k ≠ i} ℂ).greenFunction z with hG'
  have hrow : ∀ m, ∑ k, G i k * (A - z • (1 : Matrix n n ℂ)) k m = (1 : Matrix n n ℂ) i m :=
    fun m ↦ by rw [← Matrix.mul_apply, hGM]
  -- the entries of `A - z` in terms of the minor
  have hent : ∀ k l : {k // k ≠ i}, (A - z • (1 : Matrix n n ℂ)) k l =
      ((A.submatrix (↑) (↑) : Matrix {k // k ≠ i} {k // k ≠ i} ℂ) -
        z • (1 : Matrix {k // k ≠ i} {k // k ≠ i} ℂ)) k l := fun k l ↦ by
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Subtype.ext_iff]
  -- off-diagonal columns of `G * (A - z) = 1`
  have h1 : ∀ l : {k // k ≠ i}, ∑ k : {k // k ≠ i}, G i k *
      ((A.submatrix (↑) (↑) : Matrix {k // k ≠ i} {k // k ≠ i} ℂ) -
        z • (1 : Matrix {k // k ≠ i} {k // k ≠ i} ℂ)) k l = -(G i i * A i l) := by
    intro l
    have h := hrow l
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i, Matrix.one_apply_ne l.2.symm] at h
    simp only [hent] at h
    have hil : (A - z • (1 : Matrix n n ℂ)) i l = A i l := by
      simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne l.2.symm]
    rw [hil] at h
    linear_combination h
  -- so the row of `G` is determined by `G i i`
  have h2 : ∀ k : {k // k ≠ i}, G i k = -(G i i * ∑ l : {k // k ≠ i}, A i l * G' l k) := by
    intro k
    have h3 : ∑ l : {k // k ≠ i}, (∑ m : {k // k ≠ i}, G i m *
        ((A.submatrix (↑) (↑) : Matrix {k // k ≠ i} {k // k ≠ i} ℂ) -
          z • (1 : Matrix {k // k ≠ i} {k // k ≠ i} ℂ)) m l) * G' l k = G i k := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Matrix.mul_apply, hMG', Matrix.one_apply]
      simp
    rw [← h3]
    simp_rw [h1, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib, mul_assoc]
  -- the diagonal entry of `G * (A - z) = 1`
  have h4 := hrow i
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i, Matrix.one_apply_eq] at h4
  have hii : (A - z • (1 : Matrix n n ℂ)) i i = A i i - z := by
    simp [Matrix.sub_apply, Matrix.smul_apply]
  have hki : ∀ k : {k // k ≠ i}, (A - z • (1 : Matrix n n ℂ)) k i = A k i := fun k ↦ by
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne k.2]
  simp only [hii, hki, h2] at h4
  have h5 : ∀ (g : ℂ) (a b : {k // k ≠ i} → ℂ) (M : {k // k ≠ i} → {k // k ≠ i} → ℂ),
      ∑ x, -(g * ∑ l, a l * M l x) * b x = -(g * ∑ k, ∑ l, a k * M k l * b l) := by
    intro g a b M
    simp_rw [Finset.mul_sum, neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have h6 : ∑ x : {k // k ≠ i}, -(G i i * ∑ l : {k // k ≠ i}, A i l * G' l x) * A x i =
      -(G i i * ∑ k : {k // k ≠ i}, ∑ l : {k // k ≠ i}, A i k * G' k l * A l i) :=
    h5 (G i i) (fun l ↦ A i l) (fun x ↦ A x i) fun l x ↦ G' l x
  refine eq_inv_of_mul_eq_one_right ?_
  linear_combination h4 - h6

/-- **An entry of an eigenvector is controlled by a diagonal entry of the resolvent.** If `u` is
an eigenvector of the Hermitian matrix `A` with eigenvalue `x`, then for every `z` off the real
axis

`|u j| ^ 2 ≤ |x - z| ^ 2 * (im (G j j) / im z) * ∑ k, |u k| ^ 2`.

This follows from `u = (x - z) • G u`, the Cauchy–Schwarz inequality and the Ward identity. With
`z = x + i η` it reads `|u j| ^ 2 ≤ η * im (G j j) * ‖u‖ ^ 2`, the starting point of the proof
of delocalization. Bourgade, chapter draft, proof of Lemma 6.2. -/
theorem normSq_apply_le_of_mulVec_eq (hA : A.IsHermitian) (hz : z.im ≠ 0) {x : ℝ} {u : n → ℂ}
    (hu : A *ᵥ u = (x : ℂ) • u) (j : n) :
    ‖u j‖ ^ 2 ≤ ‖(x : ℂ) - z‖ ^ 2 * ((A.greenFunction z j j).im / z.im) * ∑ k, ‖u k‖ ^ 2 := by
  have h1 : (A - z • (1 : Matrix n n ℂ)) *ᵥ u = ((x : ℂ) - z) • u := by
    rw [sub_mulVec, hu, smul_mulVec, one_mulVec, sub_smul]
  have h2 : u = ((x : ℂ) - z) • (A.greenFunction z *ᵥ u) := by
    have h := congrArg (fun v ↦ A.greenFunction z *ᵥ v) h1
    simp only [mulVec_mulVec, hA.greenFunction_mul_sub_smul hz, one_mulVec, mulVec_smul] at h
    exact h
  have h3 : u j = ((x : ℂ) - z) * ∑ k, A.greenFunction z j k * u k := by
    have h := congrFun h2 j
    simpa [mulVec, dotProduct] using h
  have hCS : ‖∑ k, A.greenFunction z j k * u k‖ ^ 2 ≤
      (∑ k, ‖A.greenFunction z j k‖ ^ 2) * ∑ k, ‖u k‖ ^ 2 := by
    calc ‖∑ k, A.greenFunction z j k * u k‖ ^ 2
        ≤ (∑ k, ‖A.greenFunction z j k‖ * ‖u k‖) ^ 2 := by
          gcongr
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ (norm_mul _ _).le)
      _ ≤ (∑ k, ‖A.greenFunction z j k‖ ^ 2) * ∑ k, ‖u k‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [← hA.sum_normSq_greenFunction_apply hz j, mul_assoc]
  calc ‖u j‖ ^ 2 = ‖(x : ℂ) - z‖ ^ 2 * ‖∑ k, A.greenFunction z j k * u k‖ ^ 2 := by
        rw [h3, norm_mul, mul_pow]
    _ ≤ _ := by gcongr

/-! ### The resolvent and the resolvent of a minor -/

/-- The diagonal entries of the resolvent of a Hermitian matrix do not vanish. -/
theorem greenFunction_apply_self_ne_zero (hA : A.IsHermitian) (hz : z.im ≠ 0) (i : n) :
    A.greenFunction z i i ≠ 0 := by
  intro h0
  have hW := hA.sum_normSq_greenFunction_apply hz i
  rw [h0, Complex.zero_im, zero_div] at hW
  have hzero : ∀ j, A.greenFunction z i j = 0 := fun j ↦ by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ sq_nonneg ‖A.greenFunction z i j‖)).1 hW j (Finset.mem_univ j)
    simpa using h1
  have h1 := congrFun (congrFun (hA.greenFunction_mul_sub_smul hz) i) i
  rw [Matrix.mul_apply] at h1
  simp [hzero] at h1

/-- The Schur complement formula, in product form. -/
theorem greenFunction_apply_self_mul (hA : A.IsHermitian) (hz : z.im ≠ 0) (i : n) :
    A.greenFunction z i i * (A i i - z - A.schurForm z i) = 1 := by
  have h := hA.greenFunction_apply_self hz i
  have hne := hA.greenFunction_apply_self_ne_zero hz i
  rw [schurForm]
  rw [h] at hne ⊢
  exact inv_mul_cancel₀ fun h0 ↦ hne (by simp [h0])

/-- The entries of the resolvent away from row and column `i`, in terms of the resolvent `G⁽ⁱ⁾`
of the minor obtained by removing row and column `i`:

`G j k = G⁽ⁱ⁾ j k + G j i * G i k / G i i`. -/
theorem greenFunction_apply_of_ne (hA : A.IsHermitian) (hz : z.im ≠ 0) (i : n)
    (j k : {k // k ≠ i}) :
    A.greenFunction z j k =
      (A.submatrix (↑) (↑) : Matrix {k // k ≠ i} {k // k ≠ i} ℂ).greenFunction z j k +
        A.greenFunction z j i * A.greenFunction z i k / A.greenFunction z i i := by
  have hA' : (A.submatrix (↑) (↑) : Matrix {k // k ≠ i} {k // k ≠ i} ℂ).IsHermitian :=
    hA.submatrix _
  have hGM := hA.greenFunction_mul_sub_smul hz
  have hne := hA.greenFunction_apply_self_ne_zero hz i
  have hrow : ∀ a m, ∑ k, A.greenFunction z a k * (A - z • (1 : Matrix n n ℂ)) k m =
      (1 : Matrix n n ℂ) a m := fun a m ↦ by rw [← Matrix.mul_apply, hGM]
  have hent : ∀ k l : {k // k ≠ i}, (A - z • (1 : Matrix n n ℂ)) k l =
      ((A.submatrix (↑) (↑) : Matrix {k // k ≠ i} {k // k ≠ i} ℂ) -
        z • (1 : Matrix {k // k ≠ i} {k // k ≠ i} ℂ)) k l := fun k l ↦ by
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Subtype.ext_iff]
  have hgen : ∀ (u v w : {k // k ≠ i} → ℂ) (p q : ℂ),
      ∑ x, (u x - p * v x / q) * w x = ∑ x, u x * w x - p * ((∑ x, v x * w x) / q) := by
    intro u v w p q
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  -- the candidate for the resolvent of the minor is a left inverse
  have hleft : (Matrix.of fun a b : {k // k ≠ i} ↦ A.greenFunction z a b -
      A.greenFunction z a i * A.greenFunction z i b / A.greenFunction z i i) *
      ((A.submatrix (↑) (↑) : Matrix {k // k ≠ i} {k // k ≠ i} ℂ) -
        z • (1 : Matrix {k // k ≠ i} {k // k ≠ i} ℂ)) = 1 := by
    ext a l
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, ← hent]
    have h1 := hrow a l
    have h2 := hrow i l
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i] at h1 h2
    rw [Matrix.one_apply_ne l.2.symm] at h2
    have h3 : (1 : Matrix n n ℂ) a l = (1 : Matrix {k // k ≠ i} {k // k ≠ i} ℂ) a l := by
      simp [Matrix.one_apply, Subtype.ext_iff]
    rw [h3] at h1
    refine (hgen _ _ _ _ _).trans ?_
    have hq : (∑ x : {k // k ≠ i}, A.greenFunction z i x * (A - z • (1 : Matrix n n ℂ)) x l) /
        A.greenFunction z i i = -(A - z • (1 : Matrix n n ℂ)) i l := by
      rw [div_eq_iff hne]
      linear_combination h2
    rw [hq]
    linear_combination h1
  have hinv := inv_eq_left_inv hleft
  have h := congrFun (congrFun hinv j) k
  rw [← greenFunction, Matrix.of_apply] at h
  rw [h]
  ring

/-- The Ward identity for a column: `∑ j, ‖G j i‖ ^ 2 = im (G i i) / im z`. -/
theorem sum_normSq_greenFunction_apply_col (hA : A.IsHermitian) (hz : z.im ≠ 0) (i : n) :
    ∑ j, ‖A.greenFunction z j i‖ ^ 2 = (A.greenFunction z i i).im / z.im := by
  have hz' : (conj z).im ≠ 0 := by simpa using hz
  have hW := hA.sum_normSq_greenFunction_apply hz' i
  have hG : ∀ a b, A.greenFunction (conj z) a b = conj (A.greenFunction z b a) := fun a b ↦ by
    rw [← hA.conjTranspose_greenFunction, Matrix.conjTranspose_apply]
    rfl
  simp only [hG, RCLike.norm_conj, Complex.conj_im] at hW
  rw [hW, neg_div_neg_eq]

/-- Removing a row and the corresponding column changes the trace of the resolvent by at most
`1 / |im z|`. This is the form in which the interlacing of the eigenvalues of a matrix and of a
minor is used in the proofs of the global and local laws. -/
theorem norm_trace_greenFunction_sub_trace_submatrix_le (hA : A.IsHermitian) (hz : z.im ≠ 0)
    (i : n) :
    ‖(A.greenFunction z).trace -
      ((A.submatrix (↑) (↑) : Matrix {k // k ≠ i} {k // k ≠ i} ℂ).greenFunction z).trace‖ ≤
      |z.im|⁻¹ := by
  have hne := hA.greenFunction_apply_self_ne_zero hz i
  have hrowsum := hA.sum_normSq_greenFunction_apply hz i
  have hcolsum := hA.sum_normSq_greenFunction_apply_col hz i
  -- the difference of the traces is `(G * G) i i / G i i`
  have hdiff : (A.greenFunction z).trace -
      ((A.submatrix (↑) (↑) : Matrix {k // k ≠ i} {k // k ≠ i} ℂ).greenFunction z).trace =
      (∑ j, A.greenFunction z i j * A.greenFunction z j i) / A.greenFunction z i i := by
    rw [Matrix.trace, Matrix.trace, Fintype.sum_eq_add_sum_subtype_ne _ i,
      Fintype.sum_eq_add_sum_subtype_ne (fun j ↦ A.greenFunction z i j * A.greenFunction z j i) i]
    simp only [Matrix.diag_apply]
    have h : ∀ j : {k // k ≠ i}, A.greenFunction z j j =
        (A.submatrix (↑) (↑) : Matrix {k // k ≠ i} {k // k ≠ i} ℂ).greenFunction z j j +
          A.greenFunction z j i * A.greenFunction z i j / A.greenFunction z i i :=
      fun j ↦ hA.greenFunction_apply_of_ne hz i j j
    simp_rw [h, Finset.sum_add_distrib, ← Finset.sum_div]
    field_simp
    ring_nf
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  -- Cauchy–Schwarz and the Ward identity for the row and the column
  have hCS : ‖∑ j, A.greenFunction z i j * A.greenFunction z j i‖ ≤
      (A.greenFunction z i i).im / z.im := by
    have h1 : ‖∑ j, A.greenFunction z i j * A.greenFunction z j i‖ ≤
        ∑ j, ‖A.greenFunction z i j‖ * ‖A.greenFunction z j i‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j ↦ ‖A.greenFunction z i j‖) (fun j ↦ ‖A.greenFunction z j i‖)
    rw [hrowsum, hcolsum, ← sq] at h2
    have h3 : 0 ≤ (A.greenFunction z i i).im / z.im := by
      rw [← hrowsum]
      exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have h4 : 0 ≤ ∑ j, ‖A.greenFunction z i j‖ * ‖A.greenFunction z j i‖ :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    exact h1.trans ((pow_le_pow_iff_left₀ h4 h3 two_ne_zero).1 h2)
  have hquot : (A.greenFunction z i i).im / z.im ≤ ‖A.greenFunction z i i‖ * |z.im|⁻¹ := by
    have h1 : (A.greenFunction z i i).im / z.im = |(A.greenFunction z i i).im| / |z.im| := by
      have h3 : 0 ≤ (A.greenFunction z i i).im / z.im := by
        rw [← hrowsum]
        exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      rw [← abs_div, abs_of_nonneg h3]
    rw [h1, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (inv_nonneg.2 (abs_nonneg _))
  rw [hdiff, norm_div, div_le_iff₀ (norm_pos_iff.2 hne), mul_comm]
  exact hCS.trans hquot

/-- Changing one row of a Hermitian matrix, and the corresponding column, changes the trace of
its resolvent by at most `2 / |im z|`. -/
theorem norm_trace_greenFunction_sub_le_of_forall_apply_eq {A' : Matrix n n ℂ}
    (hA : A.IsHermitian) (hA' : A'.IsHermitian) (hz : z.im ≠ 0) (k : n)
    (h : ∀ i j, i ≠ k → j ≠ k → A i j = A' i j) :
    ‖(A.greenFunction z).trace - (A'.greenFunction z).trace‖ ≤ 2 * |z.im|⁻¹ := by
  have hsub : (A.submatrix (↑) (↑) : Matrix {i // i ≠ k} {i // i ≠ k} ℂ) =
      A'.submatrix (↑) (↑) := by
    ext i j
    exact h i j i.2 j.2
  have h1 := hA.norm_trace_greenFunction_sub_trace_submatrix_le hz k
  have h2 := hA'.norm_trace_greenFunction_sub_trace_submatrix_le hz k
  rw [← hsub] at h2
  have e : (A.greenFunction z).trace - (A'.greenFunction z).trace =
      ((A.greenFunction z).trace -
        ((A.submatrix (↑) (↑) : Matrix {i // i ≠ k} {i // i ≠ k} ℂ).greenFunction z).trace) -
      ((A'.greenFunction z).trace -
        ((A.submatrix (↑) (↑) : Matrix {i // i ≠ k} {i // i ≠ k} ℂ).greenFunction z).trace) := by
    ring
  rw [e]
  exact (norm_sub_le _ _).trans (by linarith)

/-- The Hilbert–Schmidt norm of the resolvent: `∑ i j, ‖G i j‖ ^ 2 ≤ N / (im z) ^ 2`. -/
theorem sum_sum_normSq_greenFunction_le (hA : A.IsHermitian) (hz : z.im ≠ 0) :
    ∑ i, ∑ j, ‖A.greenFunction z i j‖ ^ 2 ≤ Fintype.card n / z.im ^ 2 := by
  have h : ∀ i, ∑ j, ‖A.greenFunction z i j‖ ^ 2 ≤ 1 / z.im ^ 2 := fun i ↦ by
    have h1 := hA.norm_greenFunction_apply_le hz i i
    have h3 : 0 ≤ (A.greenFunction z i i).im / z.im := by
      rw [← hA.sum_normSq_greenFunction_apply hz i]
      exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    rw [hA.sum_normSq_greenFunction_apply hz i, ← abs_of_nonneg h3, abs_div, ← sq_abs z.im,
      sq, one_div, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm _).trans h1)
      (inv_nonneg.2 (abs_nonneg _))
  calc ∑ i, ∑ j, ‖A.greenFunction z i j‖ ^ 2 ≤ ∑ _i : n, 1 / z.im ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ h i
    _ = Fintype.card n / z.im ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]

/-- **The self-consistent equation, before any probability.** For a Hermitian matrix `A` of size
`N`, the normalized trace `s = N⁻¹ * tr G` of its resolvent satisfies

`s ^ 2 + z * s + 1 = -N⁻¹ * ∑ i, (schurForm A z i - s - A i i) * G i i`.

For a Wigner matrix divided by `√N` each term `schurForm A z i - s - A i i` is small, which makes
`s` an approximate solution of the equation of the semicircle distribution. -/
theorem trace_greenFunction_sq_add [Nonempty n] (hA : A.IsHermitian) (hz : z.im ≠ 0) :
    ((Fintype.card n : ℂ)⁻¹ * (A.greenFunction z).trace) ^ 2 +
      z * ((Fintype.card n : ℂ)⁻¹ * (A.greenFunction z).trace) + 1 =
      -((Fintype.card n : ℂ)⁻¹ * ∑ i, (A.schurForm z i -
        (Fintype.card n : ℂ)⁻¹ * (A.greenFunction z).trace - A i i) * A.greenFunction z i i) := by
  have hN : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set s := (Fintype.card n : ℂ)⁻¹ * (A.greenFunction z).trace with hs
  have htr : ∑ i, A.greenFunction z i i = Fintype.card n * s := by
    rw [hs, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
    rfl
  have hterm : ∀ i, (A.schurForm z i - s - A i i) * A.greenFunction z i i =
      -1 - z * A.greenFunction z i i - s * A.greenFunction z i i := fun i ↦ by
    linear_combination -(hA.greenFunction_apply_self_mul hz i)
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, htr]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

end IsHermitian

end Matrix
