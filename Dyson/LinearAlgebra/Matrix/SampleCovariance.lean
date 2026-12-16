/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.LinearAlgebra.Matrix.Resolvent
public import Mathlib.Analysis.Matrix.PosDef

/-!
# The resolvent of a sample covariance matrix

For a rectangular matrix `X` with `p` rows and `N` columns, this file relates the resolvent of
the `p × p` matrix `c • (X * Xᴴ)` to the resolvents of the `N × N` matrices `c • (Yᴴ * Y)`, where
`Y` is `X` with one row removed. These are the deterministic identities behind the proof of the
Marchenko–Pastur law, in the same role as the Schur complement formula for Wigner matrices.

## Main definitions

* `Matrix.sampleCovariance X`: the sample covariance matrix `N⁻¹ X Xᴴ` of a matrix with `N`
  columns, real or complex.
* `Matrix.rowResolvent X c z i`: the resolvent at `z` of `c • (Yᴴ * Y)`, where `Y` is `X` without
  its row `i`.
* `Matrix.rowForm X c z i`: the quadratic form `c * x R xᴴ` of the row `x` of index `i` of `X`
  in the matrix `R = X.rowResolvent c z i`.

## Main results

* `Matrix.isHermitian_sampleCovariance`, `Matrix.posSemidef_sampleCovariance`: the sample
  covariance matrix is Hermitian and positive semidefinite.
* `Matrix.greenFunction_smul_mul_conjTranspose_apply_self`: the diagonal entries of the resolvent,
  `G i i = -1 / (z * (1 + c * x R xᴴ))`. Compare Bai–Silverstein, (3.3.6), for `c = 1 / N`.
* `Matrix.trace_greenFunction_smul_conjTranspose_mul_self`: the resolvents of `Xᴴ * X` and of
  `X * Xᴴ` have the same trace up to `(N - p) / z`.
* `Matrix.norm_trace_rowResolvent_sub_le`: removing a row changes the trace of the resolvent of
  `c • (Xᴴ * X)` by at most `2 / |im z|`.
* `Matrix.trace_greenFunction_smul_mul_conjTranspose_sq_add`: the self-consistent equation of the
  Marchenko–Pastur law, with its error, as an identity for each matrix.
* `Matrix.realSpectralMeasure_smul_mul_conjTranspose_Iio`: the spectrum of `c • (X * Xᴴ)` is
  nonnegative for `c ≥ 0`.
* `Matrix.smul_conjTranspose_mul_greenFunction_mul`:
  `c • Xᴴ (c • X Xᴴ - z)⁻¹ X = 1 + z (c • Xᴴ X - z)⁻¹`, the identity behind the first two.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {z : ℂ}

section SampleCovariance

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **The sample covariance matrix** `N⁻¹ X Xᴴ` of a matrix `X` with `N` columns, the columns
being the observations. It is the matrix `S` of Bai–Silverstein (3.0.1): the observations are
not centred by their mean, which would change the matrix by one of rank one, and the
normalization is by the number of columns, not by one less. It is a square matrix indexed by
the rows of `X`.

For a matrix with no column the normalization is `0⁻¹ = 0` and the matrix is `0`. -/
noncomputable def sampleCovariance (X : Matrix m n 𝕜) : Matrix m m 𝕜 :=
  (((Fintype.card n : ℝ)⁻¹ : ℝ) : 𝕜) • (X * Xᴴ)

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
theorem sampleCovariance_apply (X : Matrix m n 𝕜) (i j : m) :
    X.sampleCovariance i j =
      (((Fintype.card n : ℝ)⁻¹ : ℝ) : 𝕜) * ∑ k, X i k * conj (X j k) := by
  simp [sampleCovariance, Matrix.mul_apply]

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- The sample covariance matrix is Hermitian. -/
theorem isHermitian_sampleCovariance (X : Matrix m n 𝕜) : X.sampleCovariance.IsHermitian := by
  rw [sampleCovariance, IsHermitian, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_conjTranspose]
  simp

open scoped ComplexOrder in
omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- The sample covariance matrix is positive semidefinite. -/
theorem posSemidef_sampleCovariance [Finite m] (X : Matrix m n 𝕜) :
    X.sampleCovariance.PosSemidef := by
  rw [sampleCovariance]
  exact (posSemidef_self_mul_conjTranspose X).smul
    (RCLike.ofReal_nonneg.2 (inv_nonneg.2 (Nat.cast_nonneg _)))

/-- The sample covariance matrix of a matrix with `N` columns indexed by `Fin N`. -/
theorem sampleCovariance_fin {p N : ℕ} (X : Matrix (Fin p) (Fin N) 𝕜) :
    X.sampleCovariance = ((((N : ℝ)⁻¹ : ℝ) : 𝕜)) • (X * Xᴴ) := by
  rw [sampleCovariance, Fintype.card_fin]

end SampleCovariance

/-- The resolvent at `z` of `c • (Yᴴ * Y)`, where `Y` is the matrix `X` without its row `i`. It
is a square matrix indexed by the columns of `X`. -/
noncomputable def rowResolvent (X : Matrix m n ℂ) (c : ℝ) (z : ℂ) (i : m) : Matrix n n ℂ :=
  ((c : ℂ) • ((X.submatrix (Subtype.val : {k // k ≠ i} → m) id)ᴴ *
    X.submatrix (Subtype.val : {k // k ≠ i} → m) id)).greenFunction z

/-- The quadratic form `c * x R xᴴ`, where `x` is the row of index `i` of `X` and `R` is
`X.rowResolvent c z i`, which does not depend on that row. -/
noncomputable def rowForm (X : Matrix m n ℂ) (c : ℝ) (z : ℂ) (i : m) : ℂ :=
  (c : ℂ) * ∑ k, ∑ l, X i k * X.rowResolvent c z i k l * conj (X i l)

omit [DecidableEq m] [DecidableEq n] [Fintype m] in
/-- `c • (X * Xᴴ)` is Hermitian for a real `c`. -/
theorem isHermitian_smul_mul_conjTranspose (X : Matrix m n ℂ) (c : ℝ) :
    ((c : ℂ) • (X * Xᴴ)).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]
  simp

omit [DecidableEq m] [DecidableEq n] [Fintype n] in
/-- `c • (Xᴴ * X)` is Hermitian for a real `c`. -/
theorem isHermitian_smul_conjTranspose_mul (X : Matrix m n ℂ) (c : ℝ) :
    ((c : ℂ) • (Xᴴ * X)).IsHermitian := by
  simpa using isHermitian_smul_mul_conjTranspose Xᴴ c

/-- The resolvents of `c • (X * Xᴴ)` and of `c • (Xᴴ * X)` are intertwined by `X`. -/
theorem greenFunction_smul_mul_conjTranspose_mul (X : Matrix m n ℂ) (c : ℝ) (hz : z.im ≠ 0) :
    ((c : ℂ) • (X * Xᴴ)).greenFunction z * X = X * ((c : ℂ) • (Xᴴ * X)).greenFunction z := by
  have hA := isHermitian_smul_mul_conjTranspose X c
  have hB := isHermitian_smul_conjTranspose_mul X c
  have h : X * ((c : ℂ) • (Xᴴ * X) - z • (1 : Matrix n n ℂ)) =
      ((c : ℂ) • (X * Xᴴ) - z • (1 : Matrix m m ℂ)) * X := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    simp [Matrix.mul_assoc]
  calc ((c : ℂ) • (X * Xᴴ)).greenFunction z * X
      = ((c : ℂ) • (X * Xᴴ)).greenFunction z * (X * (((c : ℂ) • (Xᴴ * X) - z • (1 : Matrix n n ℂ)) *
          ((c : ℂ) • (Xᴴ * X)).greenFunction z)) := by
        rw [hB.sub_smul_mul_greenFunction hz, Matrix.mul_one]
    _ = (((c : ℂ) • (X * Xᴴ)).greenFunction z * ((c : ℂ) • (X * Xᴴ) - z • (1 : Matrix m m ℂ))) *
          X * ((c : ℂ) • (Xᴴ * X)).greenFunction z := by
        rw [← Matrix.mul_assoc X, h]
        simp only [Matrix.mul_assoc]
    _ = X * ((c : ℂ) • (Xᴴ * X)).greenFunction z := by
        rw [hA.greenFunction_mul_sub_smul hz, Matrix.one_mul]

/-- `c • Xᴴ (c • X Xᴴ - z)⁻¹ X = 1 + z (c • Xᴴ X - z)⁻¹`: the identity that turns the quadratic form
of the Schur complement formula into a quadratic form in a resolvent. -/
theorem smul_conjTranspose_mul_greenFunction_mul (X : Matrix m n ℂ) (c : ℝ) (hz : z.im ≠ 0) :
    (c : ℂ) • (Xᴴ * ((c : ℂ) • (X * Xᴴ)).greenFunction z * X) =
      1 + z • ((c : ℂ) • (Xᴴ * X)).greenFunction z := by
  have hB := isHermitian_smul_conjTranspose_mul X c
  rw [Matrix.mul_assoc, greenFunction_smul_mul_conjTranspose_mul X c hz, ← Matrix.mul_assoc,
    ← Matrix.smul_mul]
  have h := hB.sub_smul_mul_greenFunction hz
  rw [Matrix.sub_mul, Matrix.smul_mul z, Matrix.one_mul, sub_eq_iff_eq_add] at h
  rw [h]

omit [DecidableEq m] [DecidableEq n] in
/-- A bilinear form written with `dotProduct` and `mulVec`. -/
theorem sum_sum_mul_mul_eq_dotProduct (a : m → ℂ) (G : Matrix m n ℂ) (b : n → ℂ) :
    ∑ i, ∑ j, a i * G i j * b j = a ⬝ᵥ (G *ᵥ b) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

variable (X : Matrix m n ℂ)

/-- **The diagonal entries of the resolvent of a sample covariance matrix**:
`G i i = -1 / (z * (1 + c * x R xᴴ))`, where `x` is the row of index `i` of `X` and `R` is the
resolvent of `c • (Yᴴ * Y)`, `Y` being `X` without that row. It is the Schur complement formula
for `c • (X * Xᴴ)` together with the identity `c • Yᴴ (c • Y Yᴴ - z)⁻¹ Y = 1 + z (c • Yᴴ Y - z)⁻¹`.
At `c = 1 / N` this rewrites a summand in Bai–Silverstein, (3.3.6), proof of Theorem 3.10. -/
theorem greenFunction_smul_mul_conjTranspose_apply_self (c : ℝ) (hz : z.im ≠ 0) (i : m) :
    ((c : ℂ) • (X * Xᴴ)).greenFunction z i i = -(z * (1 + X.rowForm c z i))⁻¹ := by
  have hA := isHermitian_smul_mul_conjTranspose X c
  rw [hA.greenFunction_apply_self hz i, rowForm, rowResolvent]
  set Y : Matrix {k // k ≠ i} n ℂ := X.submatrix (Subtype.val : {k // k ≠ i} → m) id with hY
  have hsub : (((c : ℂ) • (X * Xᴴ)).submatrix (↑) (↑) : Matrix {k // k ≠ i} {k // k ≠ i} ℂ) =
      (c : ℂ) • (Y * Yᴴ) := by
    ext k l
    simp [Matrix.mul_apply, Y]
  rw [hsub]
  have hkey := smul_conjTranspose_mul_greenFunction_mul Y c hz
  have hrow : (fun k : {k // k ≠ i} ↦ ((c : ℂ) • (X * Xᴴ)) i k) = (c : ℂ) • (X i ᵥ* Yᴴ) := by
    funext k
    simp [Matrix.mul_apply, vecMul, dotProduct, Y]
  have hcol : (fun l : {k // k ≠ i} ↦ ((c : ℂ) • (X * Xᴴ)) l i) = (c : ℂ) • (Y *ᵥ star (X i)) := by
    funext k
    simp [Matrix.mul_apply, mulVec, dotProduct, Y]
  have hdiag : ((c : ℂ) • (X * Xᴴ)) i i = (c : ℂ) * (X i ⬝ᵥ star (X i)) := by
    simp [Matrix.mul_apply, dotProduct]
  have hsum := sum_sum_mul_mul_eq_dotProduct (fun k : {k // k ≠ i} ↦ ((c : ℂ) • (X * Xᴴ)) i k)
    (((c : ℂ) • (Y * Yᴴ)).greenFunction z) (fun l : {k // k ≠ i} ↦ ((c : ℂ) • (X * Xᴴ)) l i)
  have hsum' := sum_sum_mul_mul_eq_dotProduct (X i) (((c : ℂ) • (Yᴴ * Y)).greenFunction z)
    (star (X i))
  simp only [Pi.star_apply, RCLike.star_def] at hsum'
  rw [hsum, hsum', hrow, hcol, hdiag]
  have h4 : ((c : ℂ) • (X i ᵥ* Yᴴ)) ⬝ᵥ (((c : ℂ) • (Y * Yᴴ)).greenFunction z *ᵥ
      ((c : ℂ) • (Y *ᵥ star (X i)))) =
      (c : ℂ) * (X i ⬝ᵥ (((c : ℂ) • (Yᴴ * ((c : ℂ) • (Y * Yᴴ)).greenFunction z * Y)) *ᵥ
        star (X i))) := by
    rw [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_mulVec, dotProduct_smul,
      ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    simp only [smul_eq_mul, Matrix.mul_assoc]
  rw [h4, hkey, add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    neg_inv]
  congr 1
  ring

/-- **The resolvents of `Xᴴ * X` and of `X * Xᴴ` have the same trace up to `(N - p) / z`**, where
`X` has `p` rows and `N` columns: the two matrices have the same nonzero eigenvalues. -/
theorem trace_greenFunction_smul_conjTranspose_mul_self (c : ℝ) (hz : z.im ≠ 0) :
    (((c : ℂ) • (Xᴴ * X)).greenFunction z).trace =
      (((c : ℂ) • (X * Xᴴ)).greenFunction z).trace -
        ((Fintype.card n : ℂ) - Fintype.card m) / z := by
  have hA := isHermitian_smul_mul_conjTranspose X c
  have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
  have h1 := congrArg Matrix.trace (smul_conjTranspose_mul_greenFunction_mul X c hz)
  have h2 := hA.greenFunction_mul_sub_smul hz
  rw [Matrix.mul_sub, Matrix.mul_smul _ z, Matrix.mul_one, sub_eq_iff_eq_add] at h2
  have h3 : ((c : ℂ) • (Xᴴ * ((c : ℂ) • (X * Xᴴ)).greenFunction z * X)).trace =
      (((c : ℂ) • (X * Xᴴ)).greenFunction z * ((c : ℂ) • (X * Xᴴ))).trace := by
    rw [trace_smul, Matrix.mul_smul, trace_smul, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc]
  rw [h3, h2, trace_add, trace_add, trace_smul, trace_smul, trace_one, trace_one] at h1
  simp only [smul_eq_mul] at h1
  field_simp
  linear_combination -h1

/-- Removing a row of `X` changes the trace of the resolvent of `c • (Xᴴ * X)` by at most
`2 / |im z|`. -/
theorem norm_trace_rowResolvent_sub_le (c : ℝ) (hz : z.im ≠ 0) (i : m) :
    ‖(X.rowResolvent c z i).trace - (((c : ℂ) • (Xᴴ * X)).greenFunction z).trace‖ ≤
      2 * |z.im|⁻¹ := by
  have hA := isHermitian_smul_mul_conjTranspose X c
  have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
  rw [rowResolvent]
  set Y : Matrix {k // k ≠ i} n ℂ := X.submatrix (Subtype.val : {k // k ≠ i} → m) id with hY
  have hsub : (((c : ℂ) • (X * Xᴴ)).submatrix (↑) (↑) : Matrix {k // k ≠ i} {k // k ≠ i} ℂ) =
      (c : ℂ) • (Y * Yᴴ) := by
    ext k l
    simp [Matrix.mul_apply, Y]
  have h1 := trace_greenFunction_smul_conjTranspose_mul_self Y c hz
  have h2 := trace_greenFunction_smul_conjTranspose_mul_self X c hz
  have h3 := hA.norm_trace_greenFunction_sub_trace_submatrix_le hz i
  rw [hsub] at h3
  have hcard : (Fintype.card {k // k ≠ i} : ℂ) = Fintype.card m - 1 := by
    have h : Fintype.card {k // k ≠ i} = Fintype.card m - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos : 1 ≤ Fintype.card m := Fintype.card_pos_iff.2 ⟨i⟩
    rw [h, Nat.cast_sub hpos, Nat.cast_one]
  rw [h1, h2, hcard]
  have e : (((c : ℂ) • (Y * Yᴴ)).greenFunction z).trace -
        ((Fintype.card n : ℂ) - ((Fintype.card m : ℂ) - 1)) / z -
      ((((c : ℂ) • (X * Xᴴ)).greenFunction z).trace -
        ((Fintype.card n : ℂ) - Fintype.card m) / z) =
      -((((c : ℂ) • (X * Xᴴ)).greenFunction z).trace -
        (((c : ℂ) • (Y * Yᴴ)).greenFunction z).trace) + -z⁻¹ := by
    field_simp
    ring
  rw [e]
  calc _ ≤ ‖-((((c : ℂ) • (X * Xᴴ)).greenFunction z).trace -
        (((c : ℂ) • (Y * Yᴴ)).greenFunction z).trace)‖ + ‖-z⁻¹‖ := norm_add_le _ _
    _ ≤ |z.im|⁻¹ + |z.im|⁻¹ := by
        rw [norm_neg, norm_neg, norm_inv]
        exact add_le_add h3 (inv_anti₀ (abs_pos.2 hz) (Complex.abs_im_le_norm z))
    _ = 2 * |z.im|⁻¹ := by ring

/-- **The self-consistent equation of the Marchenko–Pastur law, for each matrix.** Let `X` have
`p` rows and `N` columns, `y = p / N`, and let `s = p⁻¹ tr G` be the normalized trace of the
resolvent `G` of `N⁻¹ X Xᴴ`. Then

`y z s ^ 2 + (z + y - 1) s + 1 = -z p⁻¹ ∑ i, G i i (u i - N⁻¹ tr R)`,

where `u i` is `X.rowForm N⁻¹ z i` and `R` is the resolvent of `N⁻¹ Xᴴ X`. -/
theorem trace_greenFunction_smul_mul_conjTranspose_sq_add [Nonempty m] [Nonempty n]
    (hz : z.im ≠ 0) :
    let c : ℝ := (Fintype.card n : ℝ)⁻¹
    let y : ℂ := (Fintype.card m : ℂ) / Fintype.card n
    let G : Matrix m m ℂ := ((c : ℂ) • (X * Xᴴ)).greenFunction z
    let s : ℂ := (Fintype.card m : ℂ)⁻¹ * G.trace
    y * z * s ^ 2 + (z + y - 1) * s + 1 =
      -z * ((Fintype.card m : ℂ)⁻¹ * ∑ i, G i i *
        (X.rowForm c z i - (c : ℂ) * (((c : ℂ) • (Xᴴ * X)).greenFunction z).trace)) := by
  intro c y G s
  have hA := isHermitian_smul_mul_conjTranspose X c
  have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
  have hp : (Fintype.card m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hN : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hc : (c : ℂ) = (Fintype.card n : ℂ)⁻¹ := by simp [c]
  have hy : y = (Fintype.card m : ℂ) / Fintype.card n := rfl
  have htr : G.trace = Fintype.card m * s := by
    simp only [s]
    rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul]
  have hdiag : ∀ i, G i i * X.rowForm c z i = -z⁻¹ - G i i := fun i ↦ by
    have h1 : G i i = -(z * (1 + X.rowForm c z i))⁻¹ :=
      greenFunction_smul_mul_conjTranspose_apply_self X c hz i
    have h2 : G i i ≠ 0 := hA.greenFunction_apply_self_ne_zero hz i
    have h3 : z * (1 + X.rowForm c z i) ≠ 0 := by
      intro h0
      exact h2 (by rw [h1, h0]; simp)
    have h4 : G i i * (z * (1 + X.rowForm c z i)) = -1 := by
      rw [h1, neg_mul, inv_mul_cancel₀ h3]
    field_simp
    linear_combination h4
  have hR := trace_greenFunction_smul_conjTranspose_mul_self X c hz
  have hsum : ∑ i, G i i * (X.rowForm c z i -
      (c : ℂ) * (((c : ℂ) • (Xᴴ * X)).greenFunction z).trace) =
      -(Fintype.card m : ℂ) * z⁻¹ - G.trace -
        (c : ℂ) * (((c : ℂ) • (Xᴴ * X)).greenFunction z).trace * G.trace := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hdiag, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [Matrix.trace, Matrix.diag_apply]
    ring
  rw [hsum, hR, htr, hc, hy]
  field_simp
  ring

open ComplexOrder in
omit [DecidableEq n] in
/-- The spectrum of `c • (X * Xᴴ)` is nonnegative for `c ≥ 0`: its spectral measure gives no mass
to the negative numbers. -/
theorem realSpectralMeasure_smul_mul_conjTranspose_Iio {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • (X * Xᴴ)).realSpectralMeasure (Set.Iio 0) = 0 := by
  have hpsd : ((c : ℂ) • (X * Xᴴ)).PosSemidef :=
    (posSemidef_self_mul_conjTranspose X).smul (by exact_mod_cast hc)
  rw [hpsd.isHermitian.realSpectralMeasure_eq, Measure.empirical_apply _ measurableSet_Iio]
  have h : ∀ i,
      (Set.Iio (0 : ℝ)).indicator (1 : ℝ → ENNReal) (hpsd.isHermitian.eigenvalues i) = 0 := fun i ↦
    Set.indicator_of_notMem (by simpa using hpsd.eigenvalues_nonneg i) _
  simp [h]

end Matrix
