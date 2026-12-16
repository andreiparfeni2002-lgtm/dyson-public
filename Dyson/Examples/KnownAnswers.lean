/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.Analysis.Complex.Nevanlinna
public import Dyson.Examples.Hypotheses
public import Dyson.Probability.Distributions.SemicircleQuantile
public import Mathlib.Analysis.Real.Pi.Bounds
public import Dyson.LinearAlgebra.Matrix.EigenvaluePerturbation

/-!
# Known answers

Each definition of the library is evaluated here on an input for which the answer is known in
advance. A definition that is wrong by a sign, a normalization or a junk value tends to fail one
of these. The file also contains, for stochastic domination, a family that is dominated only
thanks to the factor `N ^ ε` and a family that is not dominated at all, to show that the
definition is neither empty nor trivial.

Everything in this file is proved.

## Main definitions

* `ProbabilityTheory.classicalDiagonal N`: the diagonal matrix whose eigenvalues, after division
  by `√N`, are the classical locations.
* `ProbabilityTheory.twoLevelDiagonal N`: the diagonal matrix with entries `0` and `√N`, half
  each.
* `ProbabilityTheory.rampDiagonal N`: the diagonal matrix with entries `√N * (j / N)`.
* `ProbabilityTheory.shiftedRampDiagonal a N`: the same translated by `a`, with entries
  `√N * (a + j / N)`.
* `ProbabilityTheory.outlierDiagonal N`: `classicalDiagonal N` with its largest eigenvalue moved
  to `3 √N`.

They are inputs of the tests below and are used nowhere else.

## Main results

* `MeasureTheory.resolventTransform_dirac_eq_inv_ofReal_sub`: the Stieltjes transform of a Dirac
  mass at `a` is `(a - z)⁻¹`, with the sign convention of the library, and it is a Nevanlinna
  function.
* `Matrix.greenFunction_diagonal`: the resolvent of a diagonal matrix.
* `Matrix.quantile_realSpectralMeasure_one`: the quantile function of the spectral measure of the
  identity matrix is `1`, its only eigenvalue.
* `Matrix.realSpectralMeasure_one_neg_one_one_one_real`,
  `Matrix.realSpectralMeasure_one_neg_one_one_one_complex`: the matrix with rows `(1, -1)` and
  `(1, 1)` has spectral measure `0` over `ℝ` and `dirac 1` over `ℂ`; its ordered "eigenvalues"
  are `0` and `1` respectively.
* `ProbabilityTheory.semicircle_Icc`: the semicircle distribution gives mass `1` to `[-2, 2]`.
* `ProbabilityTheory.marchenkoPastur_two_singleton_zero`: for ratio `2`, the atom at zero of the
  Marchenko–Pastur distribution has mass `1 / 2`.
* `ProbabilityTheory.stochasticallyDominated_const`: a constant is stochastically dominated
  by `1`.
* `ProbabilityTheory.not_stochasticallyDominated_natCast`: `N` is not stochastically dominated
  by `1`.
* `ProbabilityTheory.tendstoWeaklyAE_dirac_inv`: the Dirac masses at `1 / (n + 1)` converge
  weakly to the Dirac mass at `0`.
* `ProbabilityTheory.hasWignerLaw_id_gaussianOrthogonalEnsemble`: the identity map is a Wigner
  matrix on the space of matrices with the law of the GOE.
* `ProbabilityTheory.I_mem_spectralDomain`: the spectral domain is not empty.
* `ProbabilityTheory.not_hasAveragedLocalLaw_dirac_zero`,
  `ProbabilityTheory.not_hasEntrywiseLocalLaw_dirac_zero`: the zero matrix satisfies neither
  local law, for any parameter `0 < τ ≤ 1`.
* `ProbabilityTheory.not_isDelocalizedOn_dirac_zero`: the zero matrix is not delocalized.
* `ProbabilityTheory.not_hasOptimalDensity_dirac_zero`: the zero matrix does not have the
  density of eigenvalues of the semicircle distribution.
* `ProbabilityTheory.not_hasOptimalDensity_exp_smul_dirac_zero`: nor do measures of total mass
  `exp (-N)`, which would pass a definition that only bounded the mass of the exceptional set.
* `ProbabilityTheory.hasSpectralBound_dirac_zero`: the spectrum of the zero matrix is bounded by
  every `K ≥ 0`.
* `ProbabilityTheory.hasRigidity_dirac_classicalDiagonal`,
  `ProbabilityTheory.hasNoOutliers_dirac_classicalDiagonal`: the diagonal matrices whose
  eigenvalues are at the classical locations are rigid and have no outliers.
* `ProbabilityTheory.hasOptimalDensity_dirac_classicalDiagonal`: they also have the density of
  eigenvalues on the optimal scale.
* `ProbabilityTheory.hasOptimalDensity_dirac_outlierDiagonal`,
  `ProbabilityTheory.not_hasRigidity_dirac_outlierDiagonal`,
  `ProbabilityTheory.not_hasNoOutliers_dirac_outlierDiagonal`: with the largest eigenvalue moved
  to `3 √N` they keep that density, and are neither rigid nor free of outliers. So the density
  on the optimal scale does not give rigidity by itself.
* `ProbabilityTheory.not_hasRigidity_dirac_zero`: the zero matrix is not rigid.
* `ProbabilityTheory.not_hasNoOutliers_dirac_three_sqrt_smul_one`: the matrix `3 √N` times the
  identity has outliers.
* `ProbabilityTheory.not_hasFixedEnergyUniversality_dirac_zero_dirac_sqrt_smul_one`: the laws of
  the zero matrix and of `√N` times the identity are not comparable at the energy `0`, so that
  fixed energy universality is not a property that every pair of sequences of laws has.
* `ProbabilityTheory.not_hasAveragedEnergyUniversality_dirac_zero_dirac_sqrt_smul_one`: nor are
  they comparable after averaging the energy, on any scale `N ^ (-1 + ξ)` with `0 ≤ ξ < 1`.
* `ProbabilityTheory.hasFixedGapUniversality_dirac_zero_dirac_one`: the laws of the zero matrix
  and of the identity matrix are comparable in the sense of fixed gap universality.
* `ProbabilityTheory.not_hasAveragedGapUniversality_dirac_zero_dirac_rampDiagonal`: the laws of
  the zero matrix and of a matrix with equally spaced eigenvalues are not comparable in the
  sense of averaged gap universality, on any scale `N ^ (-1 + ξ)` with `0 ≤ ξ < 1`.
* `ProbabilityTheory.not_hasAveragedGapUniversalityAtEigenvalue_dirac_zero_dirac_rampDiagonal`:
  the same pair is rejected when the gaps are rescaled by the density at the eigenvalue.
* `ProbabilityTheory.hasAveragedGapUniversalityAtEigenvalue_dirac_zero_dirac_shiftedRampDiagonal`,
  `ProbabilityTheory.not_hasAveragedGapUniversality_dirac_zero_dirac_shiftedRampDiagonal`: with
  the ramp translated out of `[-2, 2]`, the pair is accepted with one rescaling and rejected
  with the other. The two rescalings are not interchangeable.
* `ProbabilityTheory.hasBulkEigenvalueConvergence_dirac_outlierDiagonal`: moving the last
  eigenvalue preserves bulk convergence, so bulk convergence does not imply rigidity.
* `ProbabilityTheory.hasBulkEigenvalueConvergence_dirac_classicalDiagonal`,
  `ProbabilityTheory.not_hasBulkEigenvalueConvergence_dirac_shiftedRampDiagonal`: bulk
  eigenvalue convergence holds for the matrices with eigenvalues at the classical locations and
  fails for the ramp translated out of `[-2, 2]`, the law for which the two rescalings of the
  gaps disagree.
* `ProbabilityTheory.not_hasFixedGapUniversality_dirac_twoLevelDiagonal`: fixed gap
  universality is not reflexive. The deterministic matrices with half of the eigenvalues of
  `A / √N` equal to `0` and half equal to `1` are not comparable with themselves.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction ENNReal Polynomial

/-! ### Stieltjes transforms and resolvents -/

/-- The Stieltjes transform of the Dirac mass at `a` is `(a - z)⁻¹`. -/
theorem MeasureTheory.resolventTransform_dirac_eq_inv_ofReal_sub (a : ℝ) (z : ℂ) :
    resolventTransform (Measure.dirac a) z = ((a : ℂ) - z)⁻¹ := by
  have h := resolventTransform_empirical (fun _ : Unit ↦ a) z
  rw [Measure.empirical_const] at h
  simpa using h

/-- The function `z ↦ (a - z)⁻¹`, for `a` real, is a Nevanlinna function: it is the Stieltjes
transform of the Dirac mass at `a`. -/
theorem isNevanlinna_inv_ofReal_sub (a : ℝ) : IsNevanlinna fun z : ℂ ↦ ((a : ℂ) - z)⁻¹ :=
  (isNevanlinna_resolventTransform (Measure.dirac a)).congr fun z _ ↦
    (resolventTransform_dirac_eq_inv_ofReal_sub a z).symm

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The resolvent of a diagonal matrix is diagonal, with entries `(d i - z)⁻¹`. -/
theorem greenFunction_diagonal (d : n → ℂ) {z : ℂ} (hz : ∀ i, d i ≠ z) :
    (diagonal d).greenFunction z = diagonal fun i ↦ (d i - z)⁻¹ := by
  refine inv_eq_left_inv ?_
  rw [← diagonal_one, ← diagonal_smul, diagonal_sub, diagonal_mul_diagonal]
  congr 1
  funext i
  simpa using inv_mul_cancel₀ (sub_ne_zero.2 (hz i))

/-- The resolvent of the zero matrix is `-1 / z` times the identity. -/
theorem greenFunction_zero {z : ℂ} (hz : z ≠ 0) :
    (0 : Matrix n n ℂ).greenFunction z = diagonal fun _ ↦ -z⁻¹ := by
  have h := greenFunction_diagonal (n := n) (fun _ ↦ 0) (z := z) fun _ ↦ hz.symm
  simpa [inv_neg] using h

omit [Fintype n] in
/-- A diagonal matrix with real entries is Hermitian. -/
theorem isHermitian_diagonal_ofReal {𝕜 : Type*} [RCLike 𝕜] (d : n → ℝ) :
    (diagonal fun i ↦ (d i : 𝕜)).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ by simp)

/-- The real spectral measure of the identity matrix is the Dirac mass at `1`. -/
theorem realSpectralMeasure_one {𝕜 : Type*} [RCLike 𝕜] [Nonempty n] :
    (1 : Matrix n n 𝕜).realSpectralMeasure = Measure.dirac 1 := by
  rw [realSpectralMeasure, spectralMeasure_one, Measure.map_dirac' RCLike.measurable_re]
  simp

/-- The quantile function of the spectral measure of the identity matrix is `1`, its only
eigenvalue. -/
theorem quantile_realSpectralMeasure_one {𝕜 : Type*} [RCLike 𝕜] [Nonempty n] {t : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) : (1 : Matrix n n 𝕜).realSpectralMeasure.quantile t = 1 := by
  rw [realSpectralMeasure_one, Measure.quantile_dirac 1 ht ht']

/-- The ordered eigenvalues of a real multiple of the identity are all equal to that
multiple. -/
theorem orderedEigenvalues_smul_one {N : ℕ} (r : ℝ) (k : Fin N) :
    (((r : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)).orderedEigenvalues k = r := by
  have : Nonempty (Fin N) := ⟨k⟩
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 k.pos
  have h := (isHermitian_one (n := Fin N) (α := ℂ)).realSpectralMeasure_smul r
  rw [orderedEigenvalues, show ((r : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).realSpectralMeasure =
    _ from h, realSpectralMeasure_one, Measure.map_dirac]
  refine (Measure.quantile_dirac _ (by positivity) ?_).trans (mul_one r)
  rw [div_le_one hN]
  exact_mod_cast k.isLt

open ProbabilityTheory in
/-- The rescaled gaps of a real multiple of the identity are `0`, for indices in range: all its
eigenvalues are equal. -/
theorem rescaledGaps_smul_one {N : ℕ} (r : ℝ) {n j : ℕ} (h : j + n < N) :
    (((r : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)).rescaledGaps n j = 0 := by
  funext i
  rw [rescaledGaps_apply _ i (by omega), orderedEigenvalues_smul_one, orderedEigenvalues_smul_one,
    sub_self, mul_zero, Pi.zero_apply]

open ProbabilityTheory in
/-- The gaps of a real multiple of the identity rescaled by the density at the eigenvalue are
`0`, for indices in range. -/
theorem rescaledGapsAtEigenvalue_smul_one {N : ℕ} (r : ℝ) {n j : ℕ} (h : j + n < N) :
    (((r : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)).rescaledGapsAtEigenvalue n j = 0 := by
  funext i
  rw [rescaledGapsAtEigenvalue_apply _ i (by omega), orderedEigenvalues_smul_one,
    orderedEigenvalues_smul_one, sub_self, mul_zero, Pi.zero_apply]

/-- Over `ℝ`, the matrix with rows `(1, -1)` and `(1, 1)` has no eigenvalue and its spectral
measure is `0`: its characteristic polynomial `(t - 1) ^ 2 + 1` has no real root. -/
theorem realSpectralMeasure_one_neg_one_one_one_real :
    (!![(1 : ℝ), -1; 1, 1]).realSpectralMeasure = 0 := by
  have hroots : (!![(1 : ℝ), -1; 1, 1]).charpoly.roots = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun x hx ↦ ?_
    have h := (Polynomial.mem_roots'.1 hx).2
    rw [Matrix.charpoly_fin_two] at h
    simp [Matrix.trace_fin_two, Matrix.det_fin_two] at h
    nlinarith [sq_nonneg (x - 1)]
  rw [realSpectralMeasure, spectralMeasure, hroots]
  simp

open Polynomial in
/-- Over `ℂ`, the same matrix has the eigenvalues `1 + i` and `1 - i`, and its real spectral
measure is the Dirac mass at `1`, their common real part. -/
theorem realSpectralMeasure_one_neg_one_one_one_complex :
    (!![(1 : ℂ), -1; 1, 1]).realSpectralMeasure = Measure.dirac 1 := by
  have hchar : (!![(1 : ℂ), -1; 1, 1]).charpoly =
      (X - C (1 + Complex.I)) * (X - C (1 - Complex.I)) := by
    have e1 : ((1 : ℂ) + 1) = (1 + Complex.I) + (1 - Complex.I) := by ring
    have e2 : ((1 : ℂ) * 1 - -1 * 1) = (1 + Complex.I) * (1 - Complex.I) := by
      linear_combination Complex.I_mul_I
    rw [Matrix.charpoly_fin_two]
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [e1, e2]
    simp only [map_add, map_mul, map_sub]
    ring
  have hroots : (!![(1 : ℂ), -1; 1, 1]).charpoly.roots = {1 + Complex.I, 1 - Complex.I} := by
    rw [hchar, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      roots_X_sub_C, roots_X_sub_C]
    rfl
  rw [realSpectralMeasure, spectralMeasure, hroots]
  simp only [Fintype.card_fin, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
  have h1 : Measure.map (⇑(RCLike.re : ℂ →+ ℝ)) (Measure.dirac (1 + Complex.I)) =
      Measure.dirac 1 := by
    rw [Measure.map_dirac]
    simp
  have h2 : Measure.map (⇑(RCLike.re : ℂ →+ ℝ)) (Measure.dirac (1 - Complex.I)) =
      Measure.dirac 1 := by
    rw [Measure.map_dirac]
    simp
  rw [Measure.map_smul, Measure.map_add _ _ RCLike.measurable_re, h1, h2,
    ← two_smul ℝ≥0∞ (Measure.dirac (1 : ℝ)), smul_smul]
  · simp [ENNReal.inv_mul_cancel]
  · exact RCLike.measurable_re.aemeasurable

/-- Over `ℝ` the "ordered eigenvalues" of that matrix are both the junk value `0`. -/
theorem orderedEigenvalues_one_neg_one_one_one_real (k : Fin 2) :
    (!![(1 : ℝ), -1; 1, 1]).orderedEigenvalues k = 0 := by
  rw [orderedEigenvalues, realSpectralMeasure_one_neg_one_one_one_real]
  exact Measure.quantile_zero (by positivity)

/-- Over `ℂ` the "ordered eigenvalues" of the same matrix are both `1`, the real part of its
two eigenvalues. So `Matrix.orderedEigenvalues` of a matrix that is not Hermitian depends on
the field over which the matrix is taken. -/
theorem orderedEigenvalues_one_neg_one_one_one_complex (k : Fin 2) :
    (!![(1 : ℂ), -1; 1, 1]).orderedEigenvalues k = 1 := by
  rw [orderedEigenvalues, realSpectralMeasure_one_neg_one_one_one_complex]
  refine Measure.quantile_dirac 1 (by positivity) ?_
  have h : ((k : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 k.isLt
  push_cast
  linarith

end Matrix

namespace ProbabilityTheory

/-! ### Limit laws -/

/-- The standard semicircle distribution gives mass `1` to `[-2, 2]`. -/
theorem semicircle_Icc : semicircle 0 1 (Set.Icc (-2) 2) = 1 := by
  have h := semicircle_apply_compl_Icc 0 1
  simp only [NNReal.coe_one, Real.sqrt_one, mul_one, zero_sub, zero_add] at h
  exact (prob_compl_eq_zero_iff measurableSet_Icc).1 h

/-- For ratio `2`, the Marchenko–Pastur distribution has an atom of mass `1 / 2` at zero. -/
theorem marchenkoPastur_two_singleton_zero : marchenkoPastur 2 {0} = 2⁻¹ := by
  rw [marchenkoPastur, add_apply, smul_apply,
    withDensity_apply _ (measurableSet_singleton 0),
    setLIntegral_measure_zero _ _ Real.volume_singleton,
    Measure.dirac_apply_of_mem (Set.mem_singleton 0), show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num,
    ENNReal.ofReal_inv_of_pos two_pos]
  simp

/-! ### Stochastic domination -/

section StochasticDomination

variable {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}
  {U : ℕ → Type*}

/-- A constant is stochastically dominated by `1`: the factor `N ^ ε` absorbs it. This is not a
consequence of a pointwise bound when the constant exceeds `1`. -/
theorem stochasticallyDominated_const (K : ℝ) :
    StochasticallyDominated P (fun N (_ : U N) _ ↦ K) (fun _ _ _ ↦ 1) := by
  intro ε hε D _
  have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop K] with N hN u
  have hempty : {_ω : Ω N | (N : ℝ) ^ ε * 1 < K} = ∅ := by
    ext ω
    simpa using hN
  rw [hempty]
  simp

/-- The family `N` is not stochastically dominated by `1`: the definition has content. -/
theorem not_stochasticallyDominated_natCast [∀ N, IsProbabilityMeasure (P N)] :
    ¬StochasticallyDominated P (fun N (_ : Unit) _ ↦ (N : ℝ)) (fun _ _ _ ↦ 1) := by
  intro h
  obtain ⟨N, hN, hN2⟩ := ((h (1 / 2) (by norm_num) 1 one_pos).and (eventually_ge_atTop 2)).exists
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have huniv : {_ω : Ω N | (N : ℝ) ^ (1 / 2 : ℝ) * 1 < N} = Set.univ := by
    ext ω
    simpa using Real.rpow_lt_self_of_one_lt (by linarith) (by norm_num)
  have h1 := hN ()
  rw [huniv, measure_univ, Real.rpow_neg_one] at h1
  have h2 : ENNReal.ofReal (N : ℝ)⁻¹ < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  exact absurd h1 (not_le.2 h2)

end StochasticDomination

/-! ### Convergence of random measures -/

/-- The Dirac masses at `1 / (n + 1)` converge weakly to the Dirac mass at `0`, almost surely on
any probability space, since nothing here is random. -/
theorem tendstoWeaklyAE_dirac_inv {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] :
    TendstoWeaklyAE P (fun (n : ℕ) _ ↦ Measure.dirac ((n + 1 : ℝ)⁻¹)) atTop (Measure.dirac 0) := by
  rw [tendstoWeaklyAE_const]
  intro f
  simp only [integral_dirac]
  have h : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  exact (f.continuous.tendsto 0).comp h

/-! ### Wigner matrices and the spectral domain -/

/-- On the space of matrices with the law of the GOE, the identity map is a Wigner matrix. -/
theorem hasWignerLaw_id_gaussianOrthogonalEnsemble {n : Type*} [Fintype n] [LinearOrder n] :
    HasWignerLaw id (gaussianOrthogonalEnsemble n) :=
  hasWignerLaw_id_iff.2 isWigner_gaussianOrthogonalEnsemble

/-- The spectral domain with `τ = 1` contains the point `i`. -/
theorem I_mem_spectralDomain (N : ℕ) : Complex.I ∈ spectralDomain 1 N := by
  simp [spectralDomain]

/-- For `0 < τ ≤ 1` and `N ≥ 1` the spectral domain contains the point `i / τ`, which does not
depend on `N`. -/
theorem inv_mul_I_mem_spectralDomain {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    ((τ⁻¹ : ℝ) : ℂ) * Complex.I ∈ spectralDomain τ N := by
  have h1 : (1 : ℝ) ≤ τ⁻¹ := (one_le_inv₀ hτ).2 hτ1
  have h2 : (N : ℝ) ^ (-1 + τ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by linarith)
  simp only [spectralDomain, Set.mem_ofPred_eq, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, abs_zero, Complex.mul_im,
    add_zero, le_refl, and_true]
  exact ⟨by positivity, h2.trans h1⟩

/-! ### The local semicircle law -/

/-- **The zero matrix does not satisfy the averaged local law**, for any parameter
`0 < τ ≤ 1`. At the point `z = i / τ` of the spectral domain the normalized trace of its
resolvent is `-1 / z`, at a distance `δ > 0` from the Stieltjes transform of the semicircle
distribution that does not depend on `N`
(`resolventTransform_semicircle_ne_neg_inv`), while the error allowed is `N ^ ε / (N η)`,
which tends to `0` for `ε < 1`. So the averaged local law is not a property that every sequence
of probability laws has. For `τ > 1` it is (`hasAveragedLocalLaw_of_one_lt`). -/
theorem not_hasAveragedLocalLaw_dirac_zero {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ¬HasAveragedLocalLaw (fun N : ℕ ↦ Measure.dirac (0 : Matrix (Fin N) (Fin N) ℂ)) τ := by
  intro h
  set z₀ : ℂ := ((τ⁻¹ : ℝ) : ℂ) * Complex.I with hz₀
  have him : z₀.im = τ⁻¹ := by simp [hz₀]
  have h1 : (1 : ℝ) ≤ τ⁻¹ := (one_le_inv₀ hτ).2 hτ1
  have hz0 : z₀ ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_im] at him
    linarith
  set δ : ℝ := ‖-z₀⁻¹ - resolventTransform (semicircle 0 1) z₀‖ with hδ
  have hδpos : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2
    (resolventTransform_semicircle_ne_neg_inv (by rw [him]; positivity)).symm)
  have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, ⟨hN, hN2⟩, hNδ⟩ := (((h.2 (1 / 2) (by norm_num) 1 one_pos).and
    (eventually_ge_atTop 2)).and (hlim.eventually (eventually_lt_nhds hδpos))).exists
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hmem : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ {A : Matrix (Fin N) (Fin N) ℂ |
      (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) * z₀.im)⁻¹ <
        ‖(N : ℂ)⁻¹ * (((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).greenFunction z₀).trace -
          resolventTransform (semicircle 0 1) z₀‖} := by
    have htr : (N : ℂ)⁻¹ * ((((((√(N : ℝ))⁻¹ : ℝ) : ℂ) •
        (0 : Matrix (Fin N) (Fin N) ℂ)).greenFunction z₀).trace) = -z₀⁻¹ := by
      rw [smul_zero, Matrix.greenFunction_zero hz0, Matrix.trace_diagonal]
      have : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [Set.mem_ofPred_eq, htr, ← hδ, him]
    refine lt_of_le_of_lt ?_ hNδ
    calc (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) * τ⁻¹)⁻¹
        ≤ (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) * 1)⁻¹ := by gcongr
      _ = (N : ℝ) ^ (-(1 / 2) : ℝ) := by
        rw [mul_one, ← Real.rpow_neg_one, ← Real.rpow_add hNpos]
        norm_num
  have h3 := hN ⟨z₀, inv_mul_I_mem_spectralDomain hτ hτ1 (by omega)⟩
  rw [Measure.dirac_apply_of_mem hmem] at h3
  have hlt : ENNReal.ofReal ((N : ℝ) ^ (-1 : ℝ)) < 1 := by
    rw [ENNReal.ofReal_lt_one, Real.rpow_neg_one]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  exact absurd h3 (not_le.2 hlt)

/-- **The zero matrix does not satisfy the entrywise local law**, for any parameter
`0 < τ ≤ 1`. At the point `z = i / τ` of the spectral domain the diagonal entries of its
resolvent are `-1 / z`, at a distance `δ > 0` from the Stieltjes transform of the semicircle
distribution that does not depend on `N`, while the error allowed is at most
`2 N ^ (ε - 1 / 2)`, which tends to `0` for `ε < 1 / 2`. For `τ > 1` every sequence of
probability laws satisfies the predicate (`hasEntrywiseLocalLaw_of_one_lt`). -/
theorem not_hasEntrywiseLocalLaw_dirac_zero {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ¬HasEntrywiseLocalLaw (fun N : ℕ ↦ Measure.dirac (0 : Matrix (Fin N) (Fin N) ℂ)) τ := by
  intro h
  set z₀ : ℂ := ((τ⁻¹ : ℝ) : ℂ) * Complex.I with hz₀
  have him : z₀.im = τ⁻¹ := by simp [hz₀]
  have h1 : (1 : ℝ) ≤ τ⁻¹ := (one_le_inv₀ hτ).2 hτ1
  have himpos : 0 < z₀.im := by rw [him]; positivity
  have hz0 : z₀ ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_im] at him
    linarith
  set δ : ℝ := ‖-z₀⁻¹ - resolventTransform (semicircle 0 1) z₀‖ with hδ
  have hδpos : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2
    (resolventTransform_semicircle_ne_neg_inv himpos.ne').symm)
  have hlim : Tendsto (fun N : ℕ ↦ 2 * (N : ℝ) ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul 2
  obtain ⟨N, ⟨hN, hN2⟩, hNδ⟩ := (((h.2 (1 / 4) (by norm_num) 1 one_pos).and
    (eventually_ge_atTop 2)).and (hlim.eventually (eventually_lt_nhds hδpos))).exists
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hpos : 0 < N := by omega
  have hmem : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ {A : Matrix (Fin N) (Fin N) ℂ |
      (N : ℝ) ^ (1 / 4 : ℝ) * localLawControl N z₀ <
        greenFunctionError N z₀ ⟨0, hpos⟩ ⟨0, hpos⟩ A} := by
    have herr : greenFunctionError N z₀ ⟨0, hpos⟩ ⟨0, hpos⟩ 0 = δ := by
      rw [greenFunctionError, smul_zero, Matrix.greenFunction_zero hz0]
      simp [hδ]
    have hm1 := im_resolventTransform_semicircle_le_one himpos
    have hm0 := im_resolventTransform_nonneg (semicircle 0 1) himpos
    have hNle : (N : ℝ) ≤ N * z₀.im := by
      rw [him]
      exact le_mul_of_one_le_right hNpos.le h1
    have hhalf : (N : ℝ) ^ (-(1 / 2) : ℝ) = (√(N : ℝ))⁻¹ := by
      rw [Real.rpow_neg hNpos.le, Real.sqrt_eq_rpow]
    have hc1 : √((resolventTransform (semicircle 0 1) z₀).im / (N * z₀.im)) ≤
        (N : ℝ) ^ (-(1 / 2) : ℝ) := by
      rw [hhalf, ← Real.sqrt_inv]
      refine Real.sqrt_le_sqrt ?_
      calc (resolventTransform (semicircle 0 1) z₀).im / (N * z₀.im) ≤ 1 / N := by gcongr
        _ = (N : ℝ)⁻¹ := one_div _
    have hc2 : ((N : ℝ) * z₀.im)⁻¹ ≤ (N : ℝ) ^ (-(1 / 2) : ℝ) := by
      calc ((N : ℝ) * z₀.im)⁻¹ ≤ (N : ℝ)⁻¹ := inv_anti₀ hNpos hNle
        _ = (N : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
        _ ≤ (N : ℝ) ^ (-(1 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Set.mem_ofPred_eq, herr]
    refine lt_of_le_of_lt ?_ hNδ
    calc (N : ℝ) ^ (1 / 4 : ℝ) * localLawControl N z₀
        ≤ (N : ℝ) ^ (1 / 4 : ℝ) * ((N : ℝ) ^ (-(1 / 2) : ℝ) + (N : ℝ) ^ (-(1 / 2) : ℝ)) := by
          rw [localLawControl]
          gcongr
      _ = 2 * (N : ℝ) ^ (-(1 / 4) : ℝ) := by
        rw [← two_mul, mul_left_comm, ← Real.rpow_add hNpos]
        norm_num
  have h3 := hN (⟨z₀, inv_mul_I_mem_spectralDomain hτ hτ1 (by omega)⟩, ⟨0, hpos⟩, ⟨0, hpos⟩)
  rw [Measure.dirac_apply_of_mem hmem] at h3
  have hlt : ENNReal.ofReal ((N : ℝ) ^ (-1 : ℝ)) < 1 := by
    rw [ENNReal.ofReal_lt_one, Real.rpow_neg_one]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  exact absurd h3 (not_le.2 hlt)

/-! ### Delocalization -/

/-- The zero matrix is not delocalized: each coordinate vector is a unit eigenvector, with all
its mass on one coordinate. So delocalization is not a property that every sequence of laws
has. -/
theorem not_isDelocalizedOn_dirac_zero :
    ¬IsDelocalizedOn (fun N : ℕ ↦ Measure.dirac (0 : Matrix (Fin N) (Fin N) ℂ)) Set.univ := by
  intro h
  obtain ⟨N, hN, hN2⟩ :=
    ((h.2.2 (1 / 2) (by norm_num) 1 one_pos).and (eventually_ge_atTop 2)).exists
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hpos : 0 < N := by omega
  have hmem : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ localizedSet N (1 / 2) Set.univ := by
    refine ⟨0, Pi.single ⟨0, hpos⟩ 1, Set.mem_univ _, by simp, ?_, ⟨0, hpos⟩, ?_⟩
    · rw [Finset.sum_eq_single ⟨0, hpos⟩] <;> simp +contextual
    · simp only [Pi.single_eq_same, norm_one, one_pow]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
  rw [Measure.dirac_apply_of_mem hmem] at hN
  have hlt : ENNReal.ofReal ((N : ℝ) ^ (-1 : ℝ)) < 1 := by
    rw [ENNReal.ofReal_lt_one, Real.rpow_neg_one]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  exact absurd hN (not_le.2 hlt)

/-! ### The density of eigenvalues -/

/-- The zero matrix does not have the density of eigenvalues of the semicircle distribution: its
spectral measure is the Dirac mass at `0`, which differs from the semicircle distribution by `1`
on the interval `{0}`. -/
theorem not_hasOptimalDensity_dirac_zero :
    ¬HasOptimalDensity fun N : ℕ ↦ Measure.dirac (0 : Matrix (Fin N) (Fin N) ℂ) := by
  intro h
  obtain ⟨N, hN, hN2⟩ :=
    ((h.2.2 (1 / 2) (by norm_num) 1 one_pos).and (eventually_ge_atTop 2)).exists
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hmass : ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) •
      (0 : Matrix (Fin N) (Fin N) ℂ)).realSpectralMeasure.real {0} = 1 := by
    rw [smul_zero, Matrix.isHermitian_zero.realSpectralMeasure_real_singleton 0]
    simp [hNpos.ne']
  have hmem : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ {A : Matrix (Fin N) (Fin N) ℂ |
      ∃ I : Set ℝ, I.OrdConnected ∧ (N : ℝ) ^ (-1 + (1 / 2 : ℝ)) <
        |(semicircle 0 1).real I -
          ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).realSpectralMeasure.real I|} := by
    refine ⟨{0}, Set.ordConnected_singleton, ?_⟩
    rw [Measure.real, semicircle_apply_singleton 0 one_ne_zero, ENNReal.toReal_zero, hmass,
      zero_sub, abs_neg, abs_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
  rw [Measure.dirac_apply_of_mem hmem] at hN
  have hlt : ENNReal.ofReal ((N : ℝ) ^ (-1 : ℝ)) < 1 := by
    rw [ENNReal.ofReal_lt_one, Real.rpow_neg_one]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  exact absurd hN (not_le.2 hlt)

/-- Measures of total mass `exp (-N)` do not have the density of eigenvalues on the optimal
scale, whatever they are carried by: the predicate is about probability measures. Without that
clause this family would satisfy it, since its total mass is below every power of `N`. -/
theorem not_hasOptimalDensity_exp_smul_dirac_zero :
    ¬HasOptimalDensity fun N : ℕ ↦
      ENNReal.ofReal (Real.exp (-(N : ℝ))) • Measure.dirac (0 : Matrix (Fin N) (Fin N) ℂ) := by
  intro h
  have h1 := (h.isProbabilityMeasure 1).measure_univ
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, Nat.cast_one,
    ENNReal.ofReal_eq_one] at h1
  have : Real.exp (-1) < 1 := by
    have h0 := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
    rwa [Real.exp_zero] at h0
  linarith

/-! ### Bounds on the spectrum -/

/-- The only eigenvalue of the zero matrix is `0`, so its spectrum is bounded by every
`K ≥ 0`. -/
theorem hasSpectralBound_dirac_zero {K : ℝ} (hK : 0 ≤ K) :
    HasSpectralBound (fun N : ℕ ↦ Measure.dirac (0 : Matrix (Fin N) (Fin N) ℂ)) K := by
  refine ⟨fun N ↦ inferInstance, fun D hD ↦ ?_⟩
  refine Eventually.of_forall fun N ↦ ?_
  have hempty : {A : Matrix (Fin N) (Fin N) ℂ | ∃ (x : ℂ) (u : Fin N → ℂ), u ≠ 0 ∧
      ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).mulVec u = x • u ∧ K < ‖x‖} ⊆ {0}ᶜ := by
    rintro A ⟨x, u, hu0, hu, hx⟩ rfl
    rw [smul_zero, Matrix.zero_mulVec] at hu
    rcases smul_eq_zero.1 hu.symm with h | h
    · rw [h, norm_zero] at hx
      exact absurd hx (not_lt.2 hK)
    · exact hu0 h
  refine (measure_mono hempty).trans ?_
  simp

/-- The matrix `i • 1` has the eigenvalue `i / √N` after normalization, which is not real, and
its spectrum is not bounded by `0`. A bound on the spectrum that only tested real eigenvalues
would hold for it. -/
theorem not_hasSpectralBound_dirac_I_smul_one :
    ¬HasSpectralBound
      (fun N : ℕ ↦ Measure.dirac (Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ))) 0 := by
  intro h
  obtain ⟨N, hN, hN2⟩ := ((h.2 1 one_pos).and (eventually_ge_atTop 2)).exists
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hmem : (Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)) ∈
      {A : Matrix (Fin N) (Fin N) ℂ | ∃ (x : ℂ) (u : Fin N → ℂ), u ≠ 0 ∧
        ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).mulVec u = x • u ∧ (0 : ℝ) < ‖x‖} := by
    refine ⟨(((√(N : ℝ))⁻¹ : ℝ) : ℂ) * Complex.I, fun _ ↦ 1, ?_, ?_, ?_⟩
    · intro h0
      have := congrFun h0 ⟨0, by omega⟩
      simp at this
    · rw [smul_smul, Matrix.smul_mulVec, Matrix.one_mulVec]
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      positivity
  rw [Measure.dirac_apply_of_mem hmem] at hN
  have hlt : ENNReal.ofReal ((N : ℝ) ^ (-(1 : ℝ))) < 1 := by
    rw [ENNReal.ofReal_lt_one, Real.rpow_neg_one]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  exact absurd hN (not_le.2 hlt)

/-! ### Rigidity and outliers -/

/-- The diagonal matrix of size `N` whose eigenvalues, after division by `√N`, are the classical
locations: its diagonal entry of index `k` is `√N γ k`, where `γ k` is the quantile of the
standard semicircle distribution at `(k + 1) / N`. -/
noncomputable def classicalDiagonal (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k ↦
    ((√(N : ℝ) * (semicircle 0 1).quantile ((k + 1 : ℝ) / N) : ℝ) : ℂ)

/-- The matrix `classicalDiagonal N` is Hermitian. -/
theorem isHermitian_classicalDiagonal (N : ℕ) : (classicalDiagonal N).IsHermitian :=
  Matrix.isHermitian_diagonal_ofReal _

/-- The matrix `classicalDiagonal N` divided by `√N` is the diagonal matrix of the classical
locations. -/
theorem inv_sqrt_smul_classicalDiagonal {N : ℕ} (hN : 1 ≤ N) :
    (((√(N : ℝ))⁻¹ : ℝ) : ℂ) • classicalDiagonal N =
      Matrix.diagonal fun k : Fin N ↦
        (((semicircle 0 1).quantile ((k + 1 : ℝ) / N) : ℝ) : ℂ) := by
  have hs : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hN)).ne'
  rw [classicalDiagonal, ← Matrix.diagonal_smul]
  congr 1
  funext k
  simp only [Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul]
  rw [inv_mul_cancel_left₀ hs]

/-- The classical locations are in increasing order. -/
theorem monotone_quantile_semicircle_div (N : ℕ) :
    Monotone fun k : Fin N ↦ (semicircle 0 1).quantile ((k + 1 : ℝ) / N) := by
  intro i j hij
  have hNpos : (0 : ℝ) < N := by exact_mod_cast i.pos
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast (show (i : ℕ) ≤ j from hij)
  refine quantile_semicircle_mono (by positivity) (by gcongr) ?_
  rw [div_le_one hNpos]
  exact_mod_cast j.isLt

/-- **Matrices whose eigenvalues are at the classical locations are rigid**: the deviations in
`HasRigidity` are all `0`. So the predicate is satisfied by some sequence of laws, and the two
quantiles that it compares are taken at the same levels. -/
theorem hasRigidity_dirac_classicalDiagonal :
    HasRigidity fun N : ℕ ↦ Measure.dirac (classicalDiagonal N) := by
  refine ⟨fun N ↦ inferInstance, fun N ↦ ?_, fun ε hε D hD ↦ ?_⟩
  · simpa [ae_dirac_eq] using isHermitian_classicalDiagonal N
  filter_upwards [eventually_ge_atTop 1] with N hN k
  have hsub : {A : Matrix (Fin N) (Fin N) ℂ |
      (N : ℝ) ^ ε * ((N : ℝ) ^ (-(2 / 3) : ℝ) * (min (k + 1 : ℝ) (N - k)) ^ (-(1 / 3) : ℝ)) <
        |((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).realSpectralMeasure.quantile ((k + 1 : ℝ) / N) -
          (semicircle 0 1).quantile ((k + 1 : ℝ) / N)|} ⊆ {classicalDiagonal N}ᶜ := by
    rintro A hA rfl
    have hq : ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • classicalDiagonal N).realSpectralMeasure.quantile
        ((k + 1 : ℝ) / N) = (semicircle 0 1).quantile ((k + 1 : ℝ) / N) := by
      rw [inv_sqrt_smul_classicalDiagonal hN]
      exact Matrix.orderedEigenvalues_diagonal_of_monotone (𝕜 := ℂ)
        (monotone_quantile_semicircle_div N) k
    rw [Set.mem_ofPred_eq, hq, sub_self, abs_zero] at hA
    have hk : (0 : ℝ) ≤ min (k + 1 : ℝ) (N - k) :=
      le_min (by positivity) (sub_nonneg.2 (by exact_mod_cast k.isLt.le))
    exact absurd hA (not_lt.2 (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hk _))))
  refine (measure_mono hsub).trans ?_
  simp

/-- **The zero matrix is not rigid**: its largest eigenvalue is `0`, at distance `2` from its
classical location, the quantile `2` of the semicircle distribution at `1`
(`quantile_semicircle_one`), while the error allowed for that eigenvalue is
`N ^ (ε - 2 / 3)`. -/
theorem not_hasRigidity_dirac_zero :
    ¬HasRigidity fun N : ℕ ↦ Measure.dirac (0 : Matrix (Fin N) (Fin N) ℂ) := by
  intro h
  obtain ⟨N, hN, hN2⟩ :=
    ((h.2.2 (1 / 3) (by norm_num) 1 one_pos).and (eventually_ge_atTop 2)).exists
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hlast : N - 1 < N := by omega
  have hcast : (((N - 1 : ℕ) : ℝ) + 1) = N := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hmem : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ {A : Matrix (Fin N) (Fin N) ℂ |
      (N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) ^ (-(2 / 3) : ℝ) *
        (min (((⟨N - 1, hlast⟩ : Fin N) : ℕ) + 1 : ℝ) (N - ((⟨N - 1, hlast⟩ : Fin N) : ℕ))) ^
          (-(1 / 3) : ℝ)) <
        |((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).realSpectralMeasure.quantile
            ((((⟨N - 1, hlast⟩ : Fin N) : ℕ) + 1 : ℝ) / N) -
          (semicircle 0 1).quantile ((((⟨N - 1, hlast⟩ : Fin N) : ℕ) + 1 : ℝ) / N)|} := by
    have hq0 : ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) •
        (0 : Matrix (Fin N) (Fin N) ℂ)).realSpectralMeasure.quantile
          ((((N - 1 : ℕ) : ℝ) + 1) / N) = 0 := by
      have h0 := Matrix.orderedEigenvalues_smul_one (N := N) 0 ⟨N - 1, hlast⟩
      rw [Complex.ofReal_zero, zero_smul] at h0
      rw [smul_zero]
      exact h0
    have hmin : min (((N - 1 : ℕ) : ℝ) + 1) ((N : ℝ) - ((N - 1 : ℕ) : ℝ)) = 1 := by
      rw [hcast, Nat.cast_sub (by omega)]
      push_cast
      rw [sub_sub_cancel]
      exact min_eq_right (by linarith)
    rw [Set.mem_ofPred_eq, hq0, hmin, hcast, div_self hNpos.ne', quantile_semicircle_one,
      Real.one_rpow, mul_one, zero_sub, abs_neg, abs_two, ← Real.rpow_add hNpos]
    have : (N : ℝ) ^ (1 / 3 + -(2 / 3) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    linarith
  have h3 := hN ⟨N - 1, hlast⟩
  rw [Measure.dirac_apply_of_mem hmem] at h3
  have hlt : ENNReal.ofReal ((N : ℝ) ^ (-(1 : ℝ))) < 1 := by
    rw [ENNReal.ofReal_lt_one, Real.rpow_neg_one]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  exact absurd h3 (not_le.2 hlt)

/-- **Matrices whose eigenvalues are at the classical locations have no outliers**: the
classical locations are in `[-2, 2]` (`quantile_semicircle_mem_Icc`). -/
theorem hasNoOutliers_dirac_classicalDiagonal :
    HasNoOutliers fun N : ℕ ↦ Measure.dirac (classicalDiagonal N) := by
  refine ⟨fun N ↦ inferInstance, fun ε hε D hD ↦ ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub : {A : Matrix (Fin N) (Fin N) ℂ | ∃ (x : ℂ) (u : Fin N → ℂ), u ≠ 0 ∧
      ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).mulVec u = x • u ∧
      2 + (N : ℝ) ^ (-(2 / 3) + ε) < ‖x‖} ⊆ {classicalDiagonal N}ᶜ := by
    rintro A ⟨x, u, hu0, hu, hx⟩ rfl
    rw [inv_sqrt_smul_classicalDiagonal hN] at hu
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu0
    have h1 := congrFun hu i
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : x = (((semicircle 0 1).quantile ((i + 1 : ℝ) / N) : ℝ) : ℂ) :=
      (mul_right_cancel₀ hi h1).symm
    have h3 := quantile_semicircle_mem_Icc (t := (i + 1 : ℝ) / N) (by positivity)
      (by rw [div_le_one hNpos]; exact_mod_cast i.isLt)
    rw [h2, Complex.norm_real, Real.norm_eq_abs] at hx
    have h4 : |(semicircle 0 1).quantile ((i + 1 : ℝ) / N)| ≤ 2 := abs_le.2 h3
    have h5 : (0 : ℝ) < (N : ℝ) ^ (-(2 / 3) + ε) := Real.rpow_pos_of_pos hNpos _
    linarith
  refine (measure_mono hsub).trans ?_
  simp

/-- **The matrix `3 √N` times the identity has outliers**: after normalization its only
eigenvalue is `3`, and `2 + N ^ (-2 / 3 + ε) < 3` for `ε = 1 / 3` and `N ≥ 2`. -/
theorem not_hasNoOutliers_dirac_three_sqrt_smul_one :
    ¬HasNoOutliers fun N : ℕ ↦
      Measure.dirac (((3 * √(N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  intro h
  obtain ⟨N, hN, hN2⟩ :=
    ((h.2 (1 / 3) (by norm_num) 1 one_pos).and (eventually_ge_atTop 2)).exists
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hs : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hmem : (((3 * √(N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) ∈
      {A : Matrix (Fin N) (Fin N) ℂ | ∃ (x : ℂ) (u : Fin N → ℂ), u ≠ 0 ∧
        ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).mulVec u = x • u ∧
        2 + (N : ℝ) ^ (-(2 / 3) + 1 / 3 : ℝ) < ‖x‖} := by
    refine ⟨3, fun _ ↦ 1, ?_, ?_, ?_⟩
    · intro h0
      have := congrFun h0 ⟨0, by omega⟩
      simp at this
    · rw [smul_smul, Matrix.smul_mulVec, Matrix.one_mulVec, ← Complex.ofReal_mul]
      congr 2
      rw [mul_comm 3, inv_mul_cancel_left₀ hs]
      norm_num
    · have h1 : (N : ℝ) ^ (-(2 / 3) + 1 / 3 : ℝ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
      rw [show ‖(3 : ℂ)‖ = 3 by simp]
      linarith
  rw [Measure.dirac_apply_of_mem hmem] at hN
  have hlt : ENNReal.ofReal ((N : ℝ) ^ (-(1 : ℝ))) < 1 := by
    rw [ENNReal.ofReal_lt_one, Real.rpow_neg_one]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  exact absurd hN (not_le.2 hlt)

/-- Two numbers of `[0, 1]` that are above the same levels `(k + 1) / N` differ by at most
`1 / N`. -/
private theorem le_add_of_forall_div_le_iff {N : ℕ} (hN : 0 < N) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ 1) (h : ∀ k : Fin N, (k + 1 : ℝ) / N ≤ a ↔ (k + 1 : ℝ) / N ≤ b) :
    b ≤ a + 1 / N := by
  by_contra hcon
  rw [not_le] at hcon
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set k : ℕ := ⌊(N : ℝ) * a⌋₊ with hk
  have hk1 : (k : ℝ) ≤ N * a := Nat.floor_le (by positivity)
  have hk2 : (N : ℝ) * a < k + 1 := Nat.lt_floor_add_one _
  have hlev : ((k : ℝ) + 1) / N ≤ a + 1 / N := by
    rw [div_le_iff₀ hNpos, add_mul, one_div, inv_mul_cancel₀ hNpos.ne']
    linarith
  have hkN : k + 1 < N := by
    have h1 : ((k : ℝ) + 1) / N < 1 := by linarith
    rw [div_lt_one hNpos] at h1
    exact_mod_cast h1
  have h1 := (h ⟨k, by omega⟩).2 (hlev.trans hcon.le)
  rw [div_le_iff₀ hNpos] at h1
  simp only at h1
  linarith

/-- **The distribution function of the classical locations is within `1 / N` of that of the
semicircle distribution.** The classical location of index `k` is at most `x` exactly when the
semicircle distribution gives mass at least `(k + 1) / N` to `(-∞, x]`
(`quantile_semicircle_le_iff`), so the two distribution functions are above the same levels
`(k + 1) / N`. -/
theorem abs_semicircle_real_Iic_sub_empirical_quantile_le {N : ℕ} (hN : 0 < N) (x : ℝ) :
    |(semicircle 0 1).real (Set.Iic x) - (Measure.empirical fun k : Fin N ↦
      (semicircle 0 1).quantile ((k + 1 : ℝ) / N)).real (Set.Iic x)| ≤ 1 / N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hE : ∀ k : Fin N, (k + 1 : ℝ) / N ≤ (Measure.empirical fun k : Fin N ↦
      (semicircle 0 1).quantile ((k + 1 : ℝ) / N)).real (Set.Iic x) ↔
      (k + 1 : ℝ) / N ≤ (semicircle 0 1).real (Set.Iic x) := fun k ↦
    (Measure.le_real_Iic_empirical_iff_of_monotone (monotone_quantile_semicircle_div N) k x).trans
      (quantile_semicircle_le_iff (by positivity)
        (by rw [div_le_one hNpos]; exact_mod_cast k.isLt))
  have h1 := le_add_of_forall_div_le_iff hN measureReal_nonneg measureReal_le_one hE
  have h2 := le_add_of_forall_div_le_iff hN measureReal_nonneg measureReal_le_one
    fun k ↦ (hE k).symm
  rw [abs_le]
  constructor <;> linarith

/-- The spectral measure of `classicalDiagonal N` divided by `√N` is the empirical measure of the
classical locations. -/
theorem realSpectralMeasure_inv_sqrt_smul_classicalDiagonal {N : ℕ} (hN : 1 ≤ N) :
    ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • classicalDiagonal N).realSpectralMeasure =
      Measure.empirical fun k : Fin N ↦ (semicircle 0 1).quantile ((k + 1 : ℝ) / N) := by
  rw [inv_sqrt_smul_classicalDiagonal hN]
  exact Matrix.realSpectralMeasure_diagonal_ofReal (𝕜 := ℂ) _

/-- **Matrices whose eigenvalues are at the classical locations have the density of eigenvalues
on the optimal scale**: on every interval their spectral measure is within `2 / N` of the
semicircle distribution (`Measure.abs_real_sub_le_of_ordConnected`), and `2 / N ≤ N ^ (-1 + ε)`
for large `N`. So the predicate is satisfied by some sequence of laws. -/
theorem hasOptimalDensity_dirac_classicalDiagonal :
    HasOptimalDensity fun N : ℕ ↦ Measure.dirac (classicalDiagonal N) := by
  refine ⟨fun N ↦ inferInstance, fun N ↦ ?_, fun ε hε D hD ↦ ?_⟩
  · simpa [ae_dirac_eq] using isHermitian_classicalDiagonal N
  have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hlim.eventually_ge_atTop 2] with N hN hN2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hsub : {A : Matrix (Fin N) (Fin N) ℂ | ∃ I : Set ℝ, I.OrdConnected ∧
      (N : ℝ) ^ (-1 + ε) < |(semicircle 0 1).real I -
        ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).realSpectralMeasure.real I|} ⊆
      {classicalDiagonal N}ᶜ := by
    rintro A ⟨I, hI, hlt⟩ rfl
    rw [realSpectralMeasure_inv_sqrt_smul_classicalDiagonal hN] at hlt
    have hb := Measure.abs_real_sub_le_of_ordConnected
      (abs_semicircle_real_Iic_sub_empirical_quantile_le hN) hI
    have hpow : 2 * (1 / (N : ℝ)) ≤ (N : ℝ) ^ (-1 + ε) := by
      rw [Real.rpow_add hNpos, Real.rpow_neg_one, one_div, mul_comm]
      exact mul_le_mul_of_nonneg_left hN2 (inv_nonneg.2 hNpos.le)
    exact absurd hlt (not_lt.2 (hb.trans hpow))
  exact (measure_mono hsub).trans (by simp)

/-- The matrix `classicalDiagonal N` with its largest eigenvalue moved to `3 √N`: the diagonal
matrix whose entry of index `k` is `√N γ k` for `k + 1 < N`, with `γ k` the classical location,
and `3 √N` for `k + 1 = N`. -/
noncomputable def outlierDiagonal (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k ↦ ((√(N : ℝ) *
    (if (k : ℕ) + 1 = N then 3 else (semicircle 0 1).quantile ((k + 1 : ℝ) / N)) : ℝ) : ℂ)

/-- The matrix `outlierDiagonal N` is Hermitian. -/
theorem isHermitian_outlierDiagonal (N : ℕ) : (outlierDiagonal N).IsHermitian :=
  Matrix.isHermitian_diagonal_ofReal _

/-- The matrix `outlierDiagonal N` divided by `√N` is the diagonal matrix of the classical
locations, with `3` in place of the last. -/
theorem inv_sqrt_smul_outlierDiagonal {N : ℕ} (hN : 1 ≤ N) :
    (((√(N : ℝ))⁻¹ : ℝ) : ℂ) • outlierDiagonal N =
      Matrix.diagonal fun k : Fin N ↦ (((if (k : ℕ) + 1 = N then 3 else
        (semicircle 0 1).quantile ((k + 1 : ℝ) / N)) : ℝ) : ℂ) := by
  have hs : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hN)).ne'
  rw [outlierDiagonal, ← Matrix.diagonal_smul]
  congr 1
  funext k
  simp only [Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul]
  rw [inv_mul_cancel_left₀ hs]

/-- The classical locations with `3` in place of the last are in increasing order. -/
theorem monotone_outlier (N : ℕ) : Monotone fun k : Fin N ↦
    if (k : ℕ) + 1 = N then (3 : ℝ) else (semicircle 0 1).quantile ((k + 1 : ℝ) / N) := by
  intro i j hij
  have hij' : (i : ℕ) ≤ j := hij
  have hNpos : (0 : ℝ) < N := by exact_mod_cast i.pos
  by_cases hj : (j : ℕ) + 1 = N
  · simp only [hj, ↓reduceIte]
    split_ifs
    · exact le_rfl
    · have h := (quantile_semicircle_mem_Icc (t := ((i : ℝ) + 1) / N) (by positivity)
        (by rw [div_le_one hNpos]; exact_mod_cast i.isLt)).2
      linarith
  · have hi : ¬(i : ℕ) + 1 = N := by
      have := j.isLt
      omega
    simp only [hi, hj, ↓reduceIte]
    exact monotone_quantile_semicircle_div N hij

/-- Changing one of `N` points changes the mass that their empirical measure gives to a set by
at most `1 / N`. -/
theorem abs_empirical_real_sub_le_of_forall_ne {N : ℕ} {u v : Fin N → ℝ} (l : Fin N)
    (h : ∀ k, k ≠ l → u k = v k) {s : Set ℝ} (hs : MeasurableSet s) :
    |(Measure.empirical u).real s - (Measure.empirical v).real s| ≤ 1 / N := by
  classical
  have hNpos : (0 : ℝ) < N := by exact_mod_cast l.pos
  rw [Measure.empirical_real_apply u hs, Measure.empirical_real_apply v hs, Fintype.card_fin,
    ← mul_sub, Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single l (fun k _ hk ↦ by rw [h k hk, sub_self])
    (fun hl ↦ absurd (Finset.mem_univ l) hl), abs_mul, abs_of_nonneg (inv_nonneg.2 hNpos.le),
    one_div]
  refine mul_le_of_le_one_right (inv_nonneg.2 hNpos.le) ?_
  split_ifs <;> norm_num

/-- The distribution function of the classical locations with `3` in place of the last is within
`2 / N` of that of the semicircle distribution. -/
theorem abs_semicircle_real_Iic_sub_empirical_outlier_le {N : ℕ} (hN : 0 < N) (x : ℝ) :
    |(semicircle 0 1).real (Set.Iic x) - (Measure.empirical fun k : Fin N ↦
      if (k : ℕ) + 1 = N then (3 : ℝ) else
        (semicircle 0 1).quantile ((k + 1 : ℝ) / N)).real (Set.Iic x)| ≤ 2 / N := by
  have h1 := abs_semicircle_real_Iic_sub_empirical_quantile_le hN x
  have h2 := abs_empirical_real_sub_le_of_forall_ne
    (u := fun k : Fin N ↦ (semicircle 0 1).quantile ((k + 1 : ℝ) / N))
    (v := fun k : Fin N ↦ if (k : ℕ) + 1 = N then (3 : ℝ) else
      (semicircle 0 1).quantile ((k + 1 : ℝ) / N)) ⟨N - 1, by omega⟩
    (fun k hk ↦ by
      have hk' : ¬(k : ℕ) + 1 = N := fun h ↦ hk (Fin.ext (by simp; omega))
      simp [hk'])
    (measurableSet_Iic (a := x))
  have h1' := abs_le.1 h1
  have h2' := abs_le.1 h2
  have h3 : (2 : ℝ) / N = 1 / N + 1 / N := by ring
  rw [abs_le, h3]
  constructor <;> linarith

/-- The spectral measure of `outlierDiagonal N` divided by `√N` is the empirical measure of the
classical locations with `3` in place of the last. -/
theorem realSpectralMeasure_inv_sqrt_smul_outlierDiagonal {N : ℕ} (hN : 1 ≤ N) :
    ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • outlierDiagonal N).realSpectralMeasure =
      Measure.empirical fun k : Fin N ↦ if (k : ℕ) + 1 = N then (3 : ℝ) else
        (semicircle 0 1).quantile ((k + 1 : ℝ) / N) := by
  rw [inv_sqrt_smul_outlierDiagonal hN]
  exact Matrix.realSpectralMeasure_diagonal_ofReal (𝕜 := ℂ) _

/-- **Moving one eigenvalue far away does not change the density on the optimal scale**: the
matrices `outlierDiagonal N` have it, their spectral measure being within `4 / N` of the
semicircle distribution on every interval. -/
theorem hasOptimalDensity_dirac_outlierDiagonal :
    HasOptimalDensity fun N : ℕ ↦ Measure.dirac (outlierDiagonal N) := by
  refine ⟨fun N ↦ inferInstance, fun N ↦ ?_, fun ε hε D hD ↦ ?_⟩
  · simpa [ae_dirac_eq] using isHermitian_outlierDiagonal N
  have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hlim.eventually_ge_atTop 4] with N hN hN4
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hsub : {A : Matrix (Fin N) (Fin N) ℂ | ∃ I : Set ℝ, I.OrdConnected ∧
      (N : ℝ) ^ (-1 + ε) < |(semicircle 0 1).real I -
        ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).realSpectralMeasure.real I|} ⊆
      {outlierDiagonal N}ᶜ := by
    rintro A ⟨I, hI, hlt⟩ rfl
    rw [realSpectralMeasure_inv_sqrt_smul_outlierDiagonal hN] at hlt
    have hb := Measure.abs_real_sub_le_of_ordConnected
      (abs_semicircle_real_Iic_sub_empirical_outlier_le hN) hI
    have hpow : 2 * (2 / (N : ℝ)) ≤ (N : ℝ) ^ (-1 + ε) := by
      rw [Real.rpow_add hNpos, Real.rpow_neg_one]
      have := mul_le_mul_of_nonneg_left hN4 (inv_nonneg.2 hNpos.le)
      calc 2 * (2 / (N : ℝ)) = (N : ℝ)⁻¹ * 4 := by ring
        _ ≤ _ := this
    exact absurd hlt (not_lt.2 (hb.trans hpow))
  exact (measure_mono hsub).trans (by simp)

/-- **The density on the optimal scale does not give rigidity by itself**: the matrices
`outlierDiagonal N` have that density (`hasOptimalDensity_dirac_outlierDiagonal`) and are not
rigid, their largest eigenvalue being at distance `1` from its classical location `2`. So the
absence of outliers cannot be removed from the hypotheses of
`HasRigidity.of_hasOptimalDensity`. -/
theorem not_hasRigidity_dirac_outlierDiagonal :
    ¬HasRigidity fun N : ℕ ↦ Measure.dirac (outlierDiagonal N) := by
  intro h
  obtain ⟨N, hN, hN2⟩ :=
    ((h.2.2 (1 / 3) (by norm_num) 1 one_pos).and (eventually_ge_atTop 2)).exists
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hlast : N - 1 < N := by omega
  have hcast : (((N - 1 : ℕ) : ℝ) + 1) = N := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hmem : outlierDiagonal N ∈ {A : Matrix (Fin N) (Fin N) ℂ |
      (N : ℝ) ^ (1 / 3 : ℝ) * ((N : ℝ) ^ (-(2 / 3) : ℝ) *
        (min (((⟨N - 1, hlast⟩ : Fin N) : ℕ) + 1 : ℝ) (N - ((⟨N - 1, hlast⟩ : Fin N) : ℕ))) ^
          (-(1 / 3) : ℝ)) <
        |((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).realSpectralMeasure.quantile
            ((((⟨N - 1, hlast⟩ : Fin N) : ℕ) + 1 : ℝ) / N) -
          (semicircle 0 1).quantile ((((⟨N - 1, hlast⟩ : Fin N) : ℕ) + 1 : ℝ) / N)|} := by
    have hq : ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • outlierDiagonal N).realSpectralMeasure.quantile
          ((((N - 1 : ℕ) : ℝ) + 1) / N) = 3 := by
      rw [inv_sqrt_smul_outlierDiagonal (by omega)]
      refine (Matrix.orderedEigenvalues_diagonal_of_monotone (𝕜 := ℂ) (monotone_outlier N)
        ⟨N - 1, hlast⟩).trans ?_
      have h1 : N - 1 + 1 = N := by omega
      simp [h1]
    have hmin : min (((N - 1 : ℕ) : ℝ) + 1) ((N : ℝ) - ((N - 1 : ℕ) : ℝ)) = 1 := by
      rw [hcast, Nat.cast_sub (by omega)]
      push_cast
      rw [sub_sub_cancel]
      exact min_eq_right (by linarith)
    rw [Set.mem_ofPred_eq, hq, hmin, hcast, div_self hNpos.ne', quantile_semicircle_one,
      Real.one_rpow, mul_one, ← Real.rpow_add hNpos]
    have : (N : ℝ) ^ (1 / 3 + -(2 / 3) : ℝ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
    norm_num
    linarith
  have h3 := hN ⟨N - 1, hlast⟩
  rw [Measure.dirac_apply_of_mem hmem] at h3
  have hlt : ENNReal.ofReal ((N : ℝ) ^ (-(1 : ℝ))) < 1 := by
    rw [ENNReal.ofReal_lt_one, Real.rpow_neg_one]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  exact absurd h3 (not_le.2 hlt)

/-- The matrices `outlierDiagonal N` have an outlier, the eigenvalue `3` after division by
`√N`. -/
theorem not_hasNoOutliers_dirac_outlierDiagonal :
    ¬HasNoOutliers fun N : ℕ ↦ Measure.dirac (outlierDiagonal N) := by
  intro h
  obtain ⟨N, hN, hN2⟩ :=
    ((h.2 (1 / 3) (by norm_num) 1 one_pos).and (eventually_ge_atTop 2)).exists
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hlast : N - 1 < N := by omega
  have h1 : N - 1 + 1 = N := by omega
  have hmem : outlierDiagonal N ∈
      {A : Matrix (Fin N) (Fin N) ℂ | ∃ (x : ℂ) (u : Fin N → ℂ), u ≠ 0 ∧
        ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).mulVec u = x • u ∧
        2 + (N : ℝ) ^ (-(2 / 3) + 1 / 3 : ℝ) < ‖x‖} := by
    refine ⟨3, Pi.single ⟨N - 1, hlast⟩ 1, ?_, ?_, ?_⟩
    · intro h0
      have := congrFun h0 ⟨N - 1, hlast⟩
      simp at this
    · rw [inv_sqrt_smul_outlierDiagonal (by omega)]
      funext i
      rw [Matrix.mulVec_diagonal]
      by_cases hi : i = ⟨N - 1, hlast⟩
      · subst hi
        simp [h1]
      · simp [hi]
    · have h2 : (N : ℝ) ^ (-(2 / 3) + 1 / 3 : ℝ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
      rw [show ‖(3 : ℂ)‖ = 3 by simp]
      linarith
  rw [Measure.dirac_apply_of_mem hmem] at hN
  have hlt : ENNReal.ofReal ((N : ℝ) ^ (-(1 : ℝ))) < 1 := by
    rw [ENNReal.ofReal_lt_one, Real.rpow_neg_one]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  exact absurd hN (not_le.2 hlt)

/-! ### Universality -/

/-- The test function of one variable used in the tests below, `max (1 - |x|) 0`, is
continuous. -/
private theorem continuous_tent : Continuous fun y : Fin 1 → ℝ ↦ max (1 - |y 0|) 0 := by
  fun_prop

/-- The test function `max (1 - |x|) 0` is bounded by `1`. -/
private theorem abs_tent_le_one (y : Fin 1 → ℝ) : |max (1 - |y 0|) 0| ≤ 1 := by
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [abs_nonneg (y 0)]) zero_le_one

/-- The test function `max (1 - |x|) 0` has compact support. -/
private theorem hasCompactSupport_tent :
    HasCompactSupport fun y : Fin 1 → ℝ ↦ max (1 - |y 0|) 0 := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin 1 → ℝ) 1)
    fun y hy ↦ ?_
  have hy' : max (1 - |y 0|) 0 ≠ 0 := hy
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Subsingleton.elim i 0, Real.norm_eq_abs]
  by_contra hcon
  exact hy' (max_eq_right (by linarith))

/-- **Fixed energy universality is not automatic for probability laws**: the laws of the zero
matrix and of `√N` times the identity are not comparable at the energy `0`. For the one-point
function `max (1 - |x|) 0` the first integral is `N`, all the rescaled eigenvalues being `0`,
and the second is `0` from `N = 4` on, all the rescaled eigenvalues being `N / π`.

The same two laws multiplied by `exp (-N)` are comparable
(`hasFixedEnergyUniversality_of_measure_univ_le`): the predicate is meaningful for probability
measures only. -/
theorem not_hasFixedEnergyUniversality_dirac_zero_dirac_sqrt_smul_one :
    ¬HasFixedEnergyUniversality
      (fun N : ℕ ↦ Measure.dirac (0 : Matrix (Fin N) (Fin N) ℂ))
      (fun N : ℕ ↦ Measure.dirac (((√(N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) 0 := by
  intro h
  let O : (Fin 1 → ℝ) → ℝ := fun y ↦ max (1 - |y 0|) 0
  have hOc : Continuous O := by fun_prop
  have hOb : ∀ y, |O y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [abs_nonneg (y 0)]) zero_le_one
  have hOs : HasCompactSupport O := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin 1 → ℝ) 1)
      fun y hy ↦ ?_
    have hy' : O y ≠ 0 := hy
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Subsingleton.elim i 0, Real.norm_eq_abs]
    by_contra hcon
    exact hy' (max_eq_right (by linarith))
  have hlim := h 1 O hOc hOs
  -- the two integrals
  have hI : ∀ N : ℕ, ∫ y, O y ∂localCorrelationMeasure
      (Measure.dirac (0 : Matrix (Fin N) (Fin N) ℂ)) 0 1 = N := fun N ↦ by
    rw [integral_localCorrelationMeasure (by simp [ae_dirac_eq]) 0 hOc
      hOb, integral_dirac]
    have h0 : ∀ k : Fin N, (0 : Matrix (Fin N) (Fin N) ℂ).orderedEigenvalues k = 0 := fun k ↦ by
      simpa using Matrix.orderedEigenvalues_smul_one 0 k
    simp [h0, O, Fintype.card_embedding_eq]
  have hJ : ∀ N : ℕ, 4 ≤ N → ∫ y, O y ∂localCorrelationMeasure
      (Measure.dirac (((√(N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) 0 1 = 0 :=
    fun N hN ↦ by
    have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
    have hherm : ((((√(N : ℝ) : ℝ) : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)).IsHermitian :=
      Matrix.isHermitian_one.smul_ofReal _
    rw [integral_localCorrelationMeasure (by simpa [ae_dirac_eq] using hherm) 0 hOc hOb,
      integral_dirac]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hs : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.2 (by linarith)
    have hval : (N : ℝ) * semicirclePDFReal 0 1 0 * (√(N : ℝ) / √(N : ℝ) - 0) = N / Real.pi := by
      rw [semicirclePDFReal_zero_one, div_self hs.ne']
      have : √(4 - (0 : ℝ) ^ 2) = 2 := by
        rw [show (4 : ℝ) - 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this, sub_zero]
      field_simp
    simp only [O, Matrix.orderedEigenvalues_smul_one, hval]
    refine max_eq_right ?_
    have : 1 ≤ (N : ℝ) / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]
      linarith [Real.pi_lt_four]
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hev : ∀ᶠ N : ℕ in atTop, ‖(∫ y, O y ∂localCorrelationMeasure
      (Measure.dirac (0 : Matrix (Fin N) (Fin N) ℂ)) 0 1) -
      ∫ y, O y ∂localCorrelationMeasure
        (Measure.dirac (((√(N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) 0 1 - 0‖ < 1 :=
    (Metric.tendsto_nhds.1 hlim 1 one_pos).mono fun N hN ↦ by simpa [dist_eq_norm] using hN
  obtain ⟨N, hN, hN4⟩ := (hev.and (eventually_ge_atTop 4)).exists
  rw [hI N, hJ N hN4, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N)]
    at hN
  have : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  linarith

/-- **Averaged energy universality is not automatic for probability laws**: the laws of the
zero matrix and of `√N` times the identity are not comparable at the energy `0`, on any scale
`N ^ (-1 + ξ)` with `0 ≤ ξ < 1`. Take the one-point function `max (1 - |x|) 0` and `N ≥ 16`
with `b = N ^ (-1 + ξ) ≤ 1 / 2`. For the second law the integrand vanishes at every energy `x`
of the window `[-b, b]`: the density at `x` is at least `1 / 8`, so the rescaled eigenvalues
`N ρ (x) (1 - x)` are at least `N / 16`. For the first law the integrand is `N` times the test
function at `-N ρ (x) x`: it is nonnegative, and at least `N / 2` for `|x| ≤ 1 / N`, where
`N ρ (x) |x| ≤ 1 / π`. The integral over the window is then at least `1`, and the average at
least `(2 b)⁻¹ ≥ 1`.

Here the rescaling depends on the energy over which the average runs, as in the definition, and
the window is longer than the interval of energies that contributes. -/
theorem not_hasAveragedEnergyUniversality_dirac_zero_dirac_sqrt_smul_one {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hξ1 : ξ < 1) :
    ¬HasAveragedEnergyUniversality
      (fun N : ℕ ↦ Measure.dirac (0 : Matrix (Fin N) (Fin N) ℂ))
      (fun N : ℕ ↦ Measure.dirac (((√(N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))
      0 ξ := by
  intro h
  let O : (Fin 1 → ℝ) → ℝ := fun y ↦ max (1 - |y 0|) 0
  have hOc : Continuous O := continuous_tent
  have hOb : ∀ y, |O y| ≤ 1 := abs_tent_le_one
  have hOs : HasCompactSupport O := hasCompactSupport_tent
  have hlim := h 1 O hOc hOs
  -- the integral for the zero matrix, at every energy
  have hI : ∀ (N : ℕ) (x : ℝ), ∫ y, O y ∂localCorrelationMeasure
      (Measure.dirac (0 : Matrix (Fin N) (Fin N) ℂ)) x 1 =
        N * max (1 - |N * semicirclePDFReal 0 1 x * x|) 0 := fun N x ↦ by
    rw [integral_localCorrelationMeasure (by simp [ae_dirac_eq]) x hOc hOb, integral_dirac]
    have h0 : ∀ k : Fin N, (0 : Matrix (Fin N) (Fin N) ℂ).orderedEigenvalues k = 0 := fun k ↦ by
      simpa using Matrix.orderedEigenvalues_smul_one 0 k
    simp [h0, O, Fintype.card_embedding_eq]
  -- the integral for the multiple of the identity, at the energies `|x| ≤ 1 / 2`
  have hJ : ∀ (N : ℕ) (x : ℝ), 16 ≤ N → |x| ≤ 1 / 2 → ∫ y, O y ∂localCorrelationMeasure
      (Measure.dirac (((√(N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) x 1 = 0 :=
    fun N x hN hx ↦ by
    have hN' : (16 : ℝ) ≤ N := by exact_mod_cast hN
    have hherm : ((((√(N : ℝ) : ℝ) : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)).IsHermitian :=
      Matrix.isHermitian_one.smul_ofReal _
    rw [integral_localCorrelationMeasure (by simpa [ae_dirac_eq] using hherm) x hOc hOb,
      integral_dirac]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hs : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.2 (by linarith)
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    have hρ : (8 : ℝ)⁻¹ ≤ semicirclePDFReal 0 1 x := by
      rw [semicirclePDFReal_zero_one]
      have h1 : (1 : ℝ) ≤ √(4 - x ^ 2) := by
        rw [Real.one_le_sqrt]
        nlinarith
      have h2 : (8 : ℝ)⁻¹ ≤ (2 * Real.pi)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith [Real.pi_lt_four])
      calc (8 : ℝ)⁻¹ ≤ (2 * Real.pi)⁻¹ * 1 := by rwa [mul_one]
        _ ≤ (2 * Real.pi)⁻¹ * √(4 - x ^ 2) := by gcongr
    simp only [O, Matrix.orderedEigenvalues_smul_one, div_self hs.ne']
    refine max_eq_right ?_
    have h3 : 1 ≤ (N : ℝ) * semicirclePDFReal 0 1 x * (1 - x) := by
      have h4 : (2 : ℝ) ≤ N * semicirclePDFReal 0 1 x := by nlinarith
      nlinarith
    rw [abs_of_nonneg (by linarith)]
    linarith
  -- for large `N` the average is at least `1 / 2`
  have hb0 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-1 + ξ)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show 0 < 1 - ξ by linarith)).comp tendsto_natCast_atTop_atTop
    refine this.congr fun N ↦ ?_
    simp only [Function.comp_apply]
    congr 1
    ring
  have hev : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ (2 * (N : ℝ) ^ (-1 + ξ))⁻¹ *
      ∫ x in (0 - (N : ℝ) ^ (-1 + ξ))..(0 + (N : ℝ) ^ (-1 + ξ)),
        (∫ y, O y ∂localCorrelationMeasure (Measure.dirac (0 : Matrix (Fin N) (Fin N) ℂ)) x 1 -
          ∫ y, O y ∂localCorrelationMeasure
            (Measure.dirac (((√(N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) x 1) := by
    filter_upwards [eventually_ge_atTop 16, hb0.eventually (eventually_le_nhds
      (show (0 : ℝ) < 1 / 2 by norm_num))] with N hN hb
    have hN' : (16 : ℝ) ≤ N := by exact_mod_cast hN
    have hNpos : (0 : ℝ) < N := by linarith
    set b : ℝ := (N : ℝ) ^ (-1 + ξ) with hbdef
    have hbpos : 0 < b := Real.rpow_pos_of_pos hNpos _
    have hcb : (N : ℝ)⁻¹ ≤ b := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    set f : ℝ → ℝ := fun x ↦
      ∫ y, O y ∂localCorrelationMeasure (Measure.dirac (0 : Matrix (Fin N) (Fin N) ℂ)) x 1 -
        ∫ y, O y ∂localCorrelationMeasure
          (Measure.dirac (((√(N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) x 1 with hf
    have hherm : ((((√(N : ℝ) : ℝ) : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)).IsHermitian :=
      Matrix.isHermitian_one.smul_ofReal _
    have hfc : Continuous f :=
      (continuous_integral_localCorrelationMeasure (by simp [ae_dirac_eq]) hOc hOb).sub
        (continuous_integral_localCorrelationMeasure (by simpa [ae_dirac_eq] using hherm) hOc hOb)
    have hf0 : ∀ x, |x| ≤ b → 0 ≤ f x := fun x hx ↦ by
      simp only [hf]
      rw [hI, hJ N x hN (hx.trans hb), sub_zero]
      exact mul_nonneg hNpos.le (le_max_right _ _)
    have hf1 : ∀ x, |x| ≤ (N : ℝ)⁻¹ → (N : ℝ) / 2 ≤ f x := fun x hx ↦ by
      simp only [hf]
      rw [hI, hJ N x hN ((hx.trans hcb).trans hb), sub_zero]
      have h1 : |(N : ℝ) * semicirclePDFReal 0 1 x * x| ≤ 1 / 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hNpos.le,
          abs_of_nonneg (semicirclePDFReal_nonneg 0 1 x)]
        have h2 := semicirclePDFReal_zero_one_le x
        have h3 : Real.pi⁻¹ ≤ 1 / 2 := by
          rw [inv_le_comm₀ Real.pi_pos (by norm_num)]
          linarith [Real.pi_gt_three]
        have h4 : (N : ℝ) * |x| ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hx hNpos.le
          rwa [mul_inv_cancel₀ hNpos.ne'] at this
        calc (N : ℝ) * semicirclePDFReal 0 1 x * |x|
            = semicirclePDFReal 0 1 x * (N * |x|) := by ring
          _ ≤ Real.pi⁻¹ * 1 := by gcongr
          _ ≤ 1 / 2 := by linarith
      have h5 : (1 : ℝ) / 2 ≤ max (1 - |(N : ℝ) * semicirclePDFReal 0 1 x * x|) 0 :=
        le_max_of_le_left (by linarith)
      nlinarith
    have hstep1 : ∫ x in (-(N : ℝ)⁻¹)..(N : ℝ)⁻¹, f x ≤ ∫ x in (0 - b)..(0 + b), f x := by
      refine intervalIntegral.integral_mono_interval (by linarith) (by linarith [inv_pos.2 hNpos])
        (by linarith) ?_ (hfc.intervalIntegrable _ _)
      refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx ↦ ?_)
      exact hf0 x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hstep2 : (1 : ℝ) ≤ ∫ x in (-(N : ℝ)⁻¹)..(N : ℝ)⁻¹, f x := by
      have := intervalIntegral.integral_mono_on (μ := volume) (a := -(N : ℝ)⁻¹)
        (b := (N : ℝ)⁻¹) (f := fun _ ↦ (N : ℝ) / 2) (g := f) (by linarith [inv_pos.2 hNpos])
        (continuous_const.intervalIntegrable _ _) (hfc.intervalIntegrable _ _)
        (fun x hx ↦ hf1 x (abs_le.2 hx))
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      have hval : ((N : ℝ)⁻¹ - -(N : ℝ)⁻¹) * ((N : ℝ) / 2) = 1 := by
        field_simp
        ring
      linarith
    have hinv : 1 ≤ (2 * b)⁻¹ := (one_le_inv₀ (by positivity)).2 (by linarith)
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (2 * b)⁻¹ * ∫ x in (0 - b)..(0 + b), f x :=
        mul_le_mul hinv (hstep2.trans hstep1) zero_le_one (by positivity)
  obtain ⟨N, hN1, hN2⟩ := (hev.and (hlim.eventually (eventually_lt_nhds zero_lt_one))).exists
  exact absurd hN2 (not_lt.2 hN1)

/-- The diagonal matrix of size `N` whose diagonal entries of index `i` with `2 * i < N` are `0`
and whose other diagonal entries are `√N`. After division by `√N` its eigenvalues are `0` and
`1`, half each when `N` is even; for `N` odd there is one more `0` than `1`. -/
noncomputable def twoLevelDiagonal (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i ↦ (((if 2 * (i : ℕ) < N then 0 else √(N : ℝ) : ℝ)) : ℂ)

/-- The ordered eigenvalues of `twoLevelDiagonal N` are its diagonal entries. -/
theorem orderedEigenvalues_twoLevelDiagonal {N : ℕ} (k : Fin N) :
    (twoLevelDiagonal N).orderedEigenvalues k = if 2 * (k : ℕ) < N then 0 else √(N : ℝ) := by
  refine Matrix.orderedEigenvalues_diagonal_of_monotone (𝕜 := ℂ)
    (d := fun i : Fin N ↦ if 2 * (i : ℕ) < N then 0 else √(N : ℝ)) (fun i j hij ↦ ?_) k
  have hij' : (i : ℕ) ≤ j := hij
  by_cases hj : 2 * (j : ℕ) < N
  · have hi : 2 * (i : ℕ) < N := by omega
    simp [hi, hj]
  · by_cases hi : 2 * (i : ℕ) < N <;> simp [hi, hj]

/-- **Fixed gap universality is not reflexive**: the laws of the matrices `twoLevelDiagonal N`
are not comparable with themselves. Take `N = 4 K`, one gap and the function `max (1 - |x|) 0`.
The gap after the label `2 K - 1` is the jump from `0` to `1`; its classical location is the
median `0` of the semicircle distribution, where the density is `1 / π`, so the rescaled gap is
`-N / π` and the function vanishes there. The gap after the label `2 K` is `0`, where the
function is `1`. Both labels are between `N / 4` and `3 N / 4`, and the two expectations differ
by `1`.

The predicate compares the gaps after two labels that may differ, so `HasFixedGapUniversality μ μ`
says that the law of the gaps under `μ` is the same throughout the bulk. Averaged gap
universality uses one label and is reflexive (`HasAveragedGapUniversality.refl`). -/
theorem not_hasFixedGapUniversality_dirac_twoLevelDiagonal :
    ¬HasFixedGapUniversality (fun N : ℕ ↦ Measure.dirac (twoLevelDiagonal N))
      (fun N : ℕ ↦ Measure.dirac (twoLevelDiagonal N)) := by
  intro h
  let O : (Fin 1 → ℝ) → ℝ := fun y ↦ max (1 - |y 0|) 0
  have hOc : Continuous O := continuous_tent
  have hOs : HasCompactSupport O := hasCompactSupport_tent
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.1 (h 1 O hOc hOs (1 / 4) (by norm_num) (1 / 2) (by norm_num))
  set K : ℕ := N₀ + 1 with hK
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hcast : ((2 * K - 1 : ℕ) : ℝ) = 2 * K - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have key := hN₀ (4 * K) (by omega) (2 * K - 1) (2 * K)
    (by rw [hcast]; push_cast; linarith) (by rw [hcast]; push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)
  rw [integral_dirac, integral_dirac] at key
  have hNR : ((4 * K : ℕ) : ℝ) = 4 * K := by push_cast; ring
  have hs : (0 : ℝ) < √((4 * K : ℕ) : ℝ) := Real.sqrt_pos.2 (by rw [hNR]; linarith)
  -- the gap after the label `2 K - 1` is the jump from `0` to `1`
  have hg1 : (twoLevelDiagonal (4 * K)).rescaledGaps 1 (2 * K - 1) 0 =
      -(((4 * K : ℕ) : ℝ) / Real.pi) := by
    rw [Matrix.rescaledGaps_apply _ 0 (by simp; omega), orderedEigenvalues_twoLevelDiagonal,
      orderedEigenvalues_twoLevelDiagonal]
    have hq : ((2 * K - 1 : ℕ) + 1 : ℝ) / ((4 * K : ℕ) : ℝ) = 1 / 2 := by
      rw [hcast, hNR]
      field_simp
      ring
    have hρ : semicirclePDFReal 0 1 0 = Real.pi⁻¹ := by
      rw [semicirclePDFReal_zero_one]
      have : √(4 - (0 : ℝ) ^ 2) = 2 := by
        rw [show (4 : ℝ) - 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]
      field_simp
    rw [hq, quantile_semicircle_half, hρ, ite_eq_left (by simp; omega),
      ite_eq_right (by simp; omega), div_self hs.ne']
    ring
  -- the gap after the label `2 K` is `0`
  have hg2 : (twoLevelDiagonal (4 * K)).rescaledGaps 1 (2 * K) 0 = 0 := by
    rw [Matrix.rescaledGaps_apply _ 0 (by simp; omega), orderedEigenvalues_twoLevelDiagonal,
      orderedEigenvalues_twoLevelDiagonal, ite_eq_right (by simp; omega),
      ite_eq_right (by simp; omega)]
    ring
  have hO1 : O ((twoLevelDiagonal (4 * K)).rescaledGaps 1 (2 * K - 1)) = 0 := by
    simp only [O, hg1, abs_neg]
    refine max_eq_right ?_
    have : 1 ≤ ((4 * K : ℕ) : ℝ) / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos, hNR]
      linarith [Real.pi_lt_four]
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hO2 : O ((twoLevelDiagonal (4 * K)).rescaledGaps 1 (2 * K)) = 1 := by
    simp [O, hg2]
  rw [hO1, hO2] at key
  norm_num at key

/-- **The laws of the zero matrix and of the identity matrix are comparable in the sense of
fixed gap universality.** All the eigenvalues of each are equal, so every gap between
eigenvalues of indices in range is `0` for both, whatever the two labels; and the gaps after a
label of the bulk are in range for large `N`. So the predicate is satisfied by two sequences of
probability laws that differ. -/
theorem hasFixedGapUniversality_dirac_zero_dirac_one :
    HasFixedGapUniversality (fun N : ℕ ↦ Measure.dirac (0 : Matrix (Fin N) (Fin N) ℂ))
      (fun N : ℕ ↦ Measure.dirac (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  intro n O hO hO' α hα ε hε
  have hlim : ∀ᶠ N : ℕ in atTop, (n : ℝ) + 1 ≤ α * N :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hα).eventually_ge_atTop _
  filter_upwards [hlim] with N hN j m hj hj' hm hm'
  have hjN : j + n < N := by
    have : (j : ℝ) + n < N := by linarith
    exact_mod_cast this
  have hmN : m + n < N := by
    have : (m : ℝ) + n < N := by linarith
    exact_mod_cast this
  have h0 := Matrix.rescaledGaps_smul_one (N := N) 0 hjN
  rw [Complex.ofReal_zero, zero_smul] at h0
  have h1 := Matrix.rescaledGaps_smul_one (N := N) 1 hmN
  rw [Complex.ofReal_one, one_smul] at h1
  rw [integral_dirac, integral_dirac, h0, h1, sub_self, abs_zero]
  exact hε

/-- The diagonal matrix of size `N` whose diagonal entry of index `j` is `√N * (j / N)`: after
division by `√N` its eigenvalues are `0`, `1 / N`, …, `(N - 1) / N`, equally spaced. -/
noncomputable def rampDiagonal (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun j ↦ ((√(N : ℝ) * ((j : ℝ) / N) : ℝ) : ℂ)

/-- The ordered eigenvalues of `rampDiagonal N` are its diagonal entries. -/
theorem orderedEigenvalues_rampDiagonal {N : ℕ} (k : Fin N) :
    (rampDiagonal N).orderedEigenvalues k = √(N : ℝ) * ((k : ℝ) / N) := by
  refine Matrix.orderedEigenvalues_diagonal_of_monotone (𝕜 := ℂ)
    (d := fun j : Fin N ↦ √(N : ℝ) * ((j : ℝ) / N)) (fun i j hij ↦ ?_) k
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast (show (i : ℕ) ≤ j from hij)
  simp only
  gcongr

/-- The arithmetic of a window of labels around the centre `N / 2`, shared by the tests of the
two averaged gap predicates below: for `N ≥ 8` so large that `N ^ ξ ≤ N / 8`, the centre is in
the bulk with margin `1 / 4`, the labels `j` of the window satisfy `N / 4 ≤ j` and
`j + 1 ≤ 7 N / 8`, and if every term is at least `1 / 8` then the normalized sum is at least
`1 / 16`. -/
private theorem window_average {N : ℕ} {ξ : ℝ} (hN8 : 8 ≤ N) (hξ : 0 ≤ ξ)
    (hNb : (N : ℝ) ^ (-(1 - ξ)) ≤ 1 / 8) {d : ℕ → ℝ}
    (hd : ∀ j : ℕ, (N : ℝ) / 4 ≤ j → (j : ℝ) + 1 ≤ 7 * N / 8 → 1 / 8 ≤ d j) :
    (1 / 4 : ℝ) * N ≤ ((N / 2 : ℕ) : ℝ) ∧ ((N / 2 : ℕ) : ℝ) ≤ (1 - 1 / 4) * N ∧
      1 / 16 ≤ (2 * (N : ℝ) ^ ξ)⁻¹ *
        ∑ j ∈ Finset.Icc (N / 2 - ⌊(N : ℝ) ^ ξ⌋₊) (N / 2 + ⌊(N : ℝ) ^ ξ⌋₊), d j := by
  have hN8' : (8 : ℝ) ≤ N := by exact_mod_cast hN8
  have hNpos : (0 : ℝ) < N := by linarith
  have hpow1 : 1 ≤ (N : ℝ) ^ ξ := Real.one_le_rpow (by linarith) hξ
  have hpow8 : (N : ℝ) ^ ξ ≤ N / 8 := by
    have hsplit : (N : ℝ) ^ ξ = (N : ℝ) ^ (-(1 - ξ)) * N := by
      rw [← Real.rpow_add_one hNpos.ne']
      congr 1
      ring
    rw [hsplit]
    nlinarith
  set L : ℕ := ⌊(N : ℝ) ^ ξ⌋₊ with hL
  have hL1 : (L : ℝ) ≤ (N : ℝ) ^ ξ := Nat.floor_le (by positivity)
  have hL2 : (N : ℝ) ^ ξ < L + 1 := Nat.lt_floor_add_one _
  have hj₀a : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
  have hj₀b : N ≤ 2 * (N / 2) + 1 := by omega
  have hj₀a' : 2 * ((N / 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hj₀a
  have hj₀b' : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hj₀b
  have hLj : L ≤ N / 2 := by
    have : (L : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨by linarith, by linarith, ?_⟩
  have hterm : ∀ j ∈ Finset.Icc (N / 2 - L) (N / 2 + L), (1 / 8 : ℝ) ≤ d j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj1 : ((N / 2 : ℕ) : ℝ) ≤ j + L := by
      have : N / 2 ≤ j + L := by omega
      exact_mod_cast this
    have hj2 : (j : ℝ) ≤ ((N / 2 : ℕ) : ℝ) + L := by exact_mod_cast hj.2
    exact hd j (by linarith) (by linarith)
  have hcard : (Finset.Icc (N / 2 - L) (N / 2 + L)).card = 2 * L + 1 := by
    rw [Nat.card_Icc]
    omega
  have hsum : (N : ℝ) ^ ξ / 8 ≤ ∑ j ∈ Finset.Icc (N / 2 - L) (N / 2 + L), d j := by
    have := Finset.card_nsmul_le_sum _ _ _ hterm
    rw [hcard, nsmul_eq_mul] at this
    push_cast at this
    linarith
  calc (1 / 16 : ℝ) = (2 * (N : ℝ) ^ ξ)⁻¹ * ((N : ℝ) ^ ξ / 8) := by
        field_simp
        norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- The diagonal matrix of size `N` whose diagonal entry of index `j` is `√N * (a + j / N)`:
`rampDiagonal N` translated by `a`, after division by `√N`. -/
noncomputable def shiftedRampDiagonal (a : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun j ↦ ((√(N : ℝ) * (a + (j : ℝ) / N) : ℝ) : ℂ)

/-- The ordered eigenvalues of `shiftedRampDiagonal a N` are its diagonal entries. -/
theorem orderedEigenvalues_shiftedRampDiagonal (a : ℝ) {N : ℕ} (k : Fin N) :
    (shiftedRampDiagonal a N).orderedEigenvalues k = √(N : ℝ) * (a + (k : ℝ) / N) := by
  refine Matrix.orderedEigenvalues_diagonal_of_monotone (𝕜 := ℂ)
    (d := fun j : Fin N ↦ √(N : ℝ) * (a + (j : ℝ) / N)) (fun i j hij ↦ ?_) k
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast (show (i : ℕ) ≤ j from hij)
  simp only
  gcongr

/-- **Averaged gap universality rejects the zero matrix against a ramp, wherever the ramp is**:
the laws of the zero matrix and of `shiftedRampDiagonal a N` are not comparable, on any scale
`N ^ (-1 + ξ)` with `0 ≤ ξ < 1` and for any translation `a`. The gaps are rescaled by the
density at the classical location, which a translation of the spectrum does not change: every
gap of the ramp is `-1 / N` and the rescaled gap is minus that density, between `1 / 8` and
`1 / π` for the labels of the window. Setting `a = 0` recovers
`not_hasAveragedGapUniversality_dirac_zero_dirac_rampDiagonal`, since
`shiftedRampDiagonal 0 N = rampDiagonal N`. -/
theorem not_hasAveragedGapUniversality_dirac_zero_dirac_shiftedRampDiagonal (a : ℝ) {ξ : ℝ}
    (hξ : 0 ≤ ξ) (hξ1 : ξ < 1) :
    ¬HasAveragedGapUniversality (fun N : ℕ ↦ Measure.dirac (0 : Matrix (Fin N) (Fin N) ℂ))
      (fun N : ℕ ↦ Measure.dirac (shiftedRampDiagonal a N)) ξ := by
  intro h
  let O : (Fin 1 → ℝ) → ℝ := fun y ↦ max (1 - |y 0|) 0
  have hOc : Continuous O := continuous_tent
  have hOs : HasCompactSupport O := hasCompactSupport_tent
  have hlimb : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 - ξ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - ξ)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, ⟨hN, hN8⟩, hNb⟩ := (((h 1 O hOc hOs (1 / 4) (by norm_num) (1 / 16)
    (by norm_num)).and (eventually_ge_atTop 8)).and
    (hlimb.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 8 by norm_num)))).exists
  have hN8' : (8 : ℝ) ≤ N := by exact_mod_cast hN8
  have hNpos : (0 : ℝ) < N := by linarith
  have hs : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.2 hNpos
  obtain ⟨h1, h2, h3⟩ := window_average hN8 hξ hNb
    (d := fun j ↦ O ((0 : Matrix (Fin N) (Fin N) ℂ).rescaledGaps 1 j) -
      O ((shiftedRampDiagonal a N).rescaledGaps 1 j)) (by
    intro j hjl hju
    have hjN : j + 1 < N := by
      have : (j : ℝ) + 1 < N := by linarith
      exact_mod_cast this
    have h0 := Matrix.rescaledGaps_smul_one (N := N) 0 hjN
    rw [Complex.ofReal_zero, zero_smul] at h0
    have hlev1 : (1 / 8 : ℝ) ≤ ((j : ℝ) + 1) / N := by
      rw [le_div_iff₀ hNpos]
      linarith
    have hlev2 : ((j : ℝ) + 1) / N ≤ 7 / 8 := by
      rw [div_le_iff₀ hNpos]
      linarith
    have hρ1 := one_div_eight_le_semicirclePDFReal_zero_one
      (abs_quantile_semicircle_le hlev1 hlev2)
    have hρ2 := semicirclePDFReal_zero_one_le ((semicircle 0 1).quantile (((j : ℝ) + 1) / N))
    have hπ : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    have hgap : (shiftedRampDiagonal a N).rescaledGaps 1 j 0 =
        -semicirclePDFReal 0 1 ((semicircle 0 1).quantile (((j : ℝ) + 1) / N)) := by
      rw [Matrix.rescaledGaps_apply _ 0 (by simpa using hjN),
        orderedEigenvalues_shiftedRampDiagonal, orderedEigenvalues_shiftedRampDiagonal]
      simp only [Fin.val_zero, add_zero, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    simp only [O, h0, hgap, Pi.zero_apply, abs_zero, sub_zero, abs_neg]
    rw [abs_of_nonneg (semicirclePDFReal_nonneg 0 1 _), max_eq_left zero_le_one,
      max_eq_left (by linarith)]
    linarith)
  have key := hN (N / 2) h1 h2
  simp only [integral_dirac] at key
  exact absurd key (not_lt.2 (h3.trans (le_abs_self _)))

/-- **Averaged gap universality is not automatic for probability laws**: the laws of the zero
matrix and of `rampDiagonal N` are not comparable, on any scale `N ^ (-1 + ξ)` with
`0 ≤ ξ < 1`. Take one gap, the function `max (1 - |x|) 0`, the margin `1 / 4` and the centre
`N / 2`, with `N ≥ 8` so large that `N ^ ξ ≤ N / 8`. The labels `j` of the window are then
between `N / 4` and `5 N / 8`, their classical locations are in `[-17 / 10, 17 / 10]`
(`abs_quantile_semicircle_le`) and the density there is between `1 / 8` and `1 / π`. For the
zero matrix every gap is `0` and the function is `1`. For `rampDiagonal N` every gap is
`-1 / N` and the rescaled gap is minus the density, so the function is at most `7 / 8`. Each of
the at least `N ^ ξ` terms of the sum is at least `1 / 8`, and the average at least `1 / 16`. -/
theorem not_hasAveragedGapUniversality_dirac_zero_dirac_rampDiagonal {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hξ1 : ξ < 1) :
    ¬HasAveragedGapUniversality (fun N : ℕ ↦ Measure.dirac (0 : Matrix (Fin N) (Fin N) ℂ))
      (fun N : ℕ ↦ Measure.dirac (rampDiagonal N)) ξ := by
  have e : ∀ N : ℕ, shiftedRampDiagonal 0 N = rampDiagonal N := fun N ↦ by
    simp [shiftedRampDiagonal, rampDiagonal]
  simpa only [e] using
    not_hasAveragedGapUniversality_dirac_zero_dirac_shiftedRampDiagonal 0 hξ hξ1

/-- **Averaged gap universality with the density at the eigenvalue is not automatic**: for the
test function `max (1 - |x|) 0` and the margin `1 / 4`, the laws of the zero matrix and of
`rampDiagonal N` are not comparable, on any scale `N ^ (-1 + ξ)` with `0 ≤ ξ < 1`. The
normalized eigenvalue of label `j` of the ramp is `j / N`, in `[1 / 4, 7 / 8]` for the labels of
the window, where the density is between `1 / 8` and `1 / π`; the rescaled gap is minus that
density. For the zero matrix every gap is `0`. -/
theorem not_hasAveragedGapUniversalityAtEigenvalue_dirac_zero_dirac_rampDiagonal {ξ : ℝ}
    (hξ : 0 ≤ ξ) (hξ1 : ξ < 1) :
    ¬HasAveragedGapUniversalityAtEigenvalue
      (fun N : ℕ ↦ Measure.dirac (0 : Matrix (Fin N) (Fin N) ℂ))
      (fun N : ℕ ↦ Measure.dirac (rampDiagonal N))
      (fun y : Fin 1 → ℝ ↦ max (1 - |y 0|) 0) (1 / 4) ξ := by
  intro h
  have hlimb : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 - ξ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - ξ)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, ⟨hN, hN8⟩, hNb⟩ := (((h (1 / 16) (by norm_num)).and (eventually_ge_atTop 8)).and
    (hlimb.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 8 by norm_num)))).exists
  have hN8' : (8 : ℝ) ≤ N := by exact_mod_cast hN8
  have hNpos : (0 : ℝ) < N := by linarith
  have hs : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.2 hNpos
  obtain ⟨h1, h2, h3⟩ := window_average hN8 hξ hNb
    (d := fun j ↦ max (1 - |(0 : Matrix (Fin N) (Fin N) ℂ).rescaledGapsAtEigenvalue 1 j 0|) 0 -
      max (1 - |(rampDiagonal N).rescaledGapsAtEigenvalue 1 j 0|) 0) (by
    intro j hjl hju
    have hjN : j + 1 < N := by
      have : (j : ℝ) + 1 < N := by linarith
      exact_mod_cast this
    have h0 := Matrix.rescaledGapsAtEigenvalue_smul_one (N := N) 0 hjN
    rw [Complex.ofReal_zero, zero_smul] at h0
    have hx : |(j : ℝ) / N| ≤ 17 / 10 := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hNpos]
      linarith
    have hρ1 := one_div_eight_le_semicirclePDFReal_zero_one hx
    have hρ2 := semicirclePDFReal_zero_one_le ((j : ℝ) / N)
    have hπ : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    have harg : √(N : ℝ) * ((j : ℝ) / N) / √(N : ℝ) = (j : ℝ) / N := by
      field_simp
    have hgap : (rampDiagonal N).rescaledGapsAtEigenvalue 1 j 0 =
        -semicirclePDFReal 0 1 ((j : ℝ) / N) := by
      rw [Matrix.rescaledGapsAtEigenvalue_apply _ 0 (by simpa using hjN),
        orderedEigenvalues_rampDiagonal, orderedEigenvalues_rampDiagonal]
      simp only [Fin.val_zero, add_zero, Nat.cast_add, Nat.cast_one]
      rw [harg]
      field_simp
      ring
    simp only [h0, hgap, Pi.zero_apply, abs_zero, sub_zero, abs_neg]
    rw [abs_of_nonneg (semicirclePDFReal_nonneg 0 1 _), max_eq_left zero_le_one,
      max_eq_left (by linarith)]
    linarith)
  have key := hN (N / 2) h1 h2
  simp only [integral_dirac] at key
  exact absurd key (not_lt.2 (h3.trans (le_abs_self _)))

/-- **The two rescalings of the gaps can disagree, for Hermitian probability laws.** Translate
the ramp by `a ≥ 2`, out of the support of the semicircle distribution. The density at each of
its eigenvalues is then `0`, so all its gaps rescaled by the density at the eigenvalue are `0`,
as for the zero matrix: the two laws are comparable in the sense of
`HasAveragedGapUniversalityAtEigenvalue`, for every test function, every margin and every
`ξ < 1`. They are not comparable in the sense of `HasAveragedGapUniversality`, which rescales
by the density at the classical location
(`not_hasAveragedGapUniversality_dirac_zero_dirac_shiftedRampDiagonal`).

These laws are far from Wigner matrices: the statement is about the definitions, and says that
neither rescaling can be replaced by the other without a hypothesis that keeps the eigenvalues
near their classical locations. -/
theorem hasAveragedGapUniversalityAtEigenvalue_dirac_zero_dirac_shiftedRampDiagonal {a : ℝ}
    (ha : 2 ≤ a) {n : ℕ} (O : (Fin n → ℝ) → ℝ) {α ξ : ℝ} (hα : 0 < α) (hξ1 : ξ < 1) :
    HasAveragedGapUniversalityAtEigenvalue
      (fun N : ℕ ↦ Measure.dirac (0 : Matrix (Fin N) (Fin N) ℂ))
      (fun N : ℕ ↦ Measure.dirac (shiftedRampDiagonal a N)) O α ξ := by
  intro ε hε
  have hlimb : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 - ξ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - ξ)).comp tendsto_natCast_atTop_atTop
  have hlim : ∀ᶠ N : ℕ in atTop, (n : ℝ) + 1 ≤ α / 2 * N :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hα)).eventually_ge_atTop _
  filter_upwards [hlim, eventually_ge_atTop 1,
    hlimb.eventually (eventually_le_nhds (half_pos hα))] with N hNn hN1 hNb j₀ _ hj₀
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hs : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.2 hNpos
  have hpow : (N : ℝ) ^ ξ ≤ α / 2 * N := by
    have hsplit : (N : ℝ) ^ ξ = (N : ℝ) ^ (-(1 - ξ)) * N := by
      rw [← Real.rpow_add_one hNpos.ne']
      congr 1
      ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hNb hNpos.le
  have hL1 : (⌊(N : ℝ) ^ ξ⌋₊ : ℝ) ≤ (N : ℝ) ^ ξ := Nat.floor_le (by positivity)
  rw [Finset.sum_eq_zero, mul_zero, abs_zero]
  · exact hε
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hj2 : (j : ℝ) ≤ (j₀ : ℝ) + ⌊(N : ℝ) ^ ξ⌋₊ := by exact_mod_cast hj.2
  have hjN : j + n < N := by
    have : (j : ℝ) + n < N := by linarith
    exact_mod_cast this
  have h0 := Matrix.rescaledGapsAtEigenvalue_smul_one (N := N) 0 hjN
  rw [Complex.ofReal_zero, zero_smul] at h0
  have h1 : (shiftedRampDiagonal a N).rescaledGapsAtEigenvalue n j = 0 := by
    funext i
    have harg : √(N : ℝ) * (a + (j : ℝ) / N) / √(N : ℝ) = a + (j : ℝ) / N := by
      field_simp
    have hρ : semicirclePDFReal 0 1 (a + (j : ℝ) / N) = 0 := by
      rw [semicirclePDFReal_zero_one, Real.sqrt_eq_zero_of_nonpos, mul_zero]
      have : (0 : ℝ) ≤ (j : ℝ) / N := by positivity
      nlinarith
    rw [Matrix.rescaledGapsAtEigenvalue_apply _ i (by omega),
      orderedEigenvalues_shiftedRampDiagonal]
    simp only [harg, hρ, mul_zero, zero_mul, Pi.zero_apply]
  rw [integral_dirac, integral_dirac, h0, h1, sub_self]

/-! ### Bulk eigenvalue convergence -/

/-- **Matrices whose eigenvalues are at the classical locations satisfy bulk eigenvalue
convergence**: they are rigid (`hasRigidity_dirac_classicalDiagonal`). So the predicate is
satisfied by some sequence of laws. -/
theorem hasBulkEigenvalueConvergence_dirac_classicalDiagonal :
    HasBulkEigenvalueConvergence fun N : ℕ ↦ Measure.dirac (classicalDiagonal N) :=
  hasRigidity_dirac_classicalDiagonal.hasBulkEigenvalueConvergence

/-- A single outlier at the upper edge leaves every fixed bulk window unchanged for large
sizes. Thus bulk eigenvalue convergence holds even though rigidity fails. -/
theorem hasBulkEigenvalueConvergence_dirac_outlierDiagonal :
    HasBulkEigenvalueConvergence fun N : ℕ ↦ Measure.dirac (outlierDiagonal N) := by
  refine ⟨fun _ ↦ inferInstance, fun N ↦ ?_, fun α hα η hη δ _ ↦ ?_⟩
  · simpa [ae_dirac_eq] using isHermitian_outlierDiagonal N
  have ht : Tendsto (fun N : ℕ ↦ α * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hα
  filter_upwards [ht.eventually (eventually_gt_atTop 1)] with N hN j _ hj
  have hj' : (j : ℕ) + 1 < N := by
    have : (j : ℝ) + 1 < N := by linarith
    exact_mod_cast this
  have he : (outlierDiagonal N).orderedEigenvalues j / √(N : ℝ) =
      (semicircle 0 1).quantile ((j + 1 : ℝ) / N) := by
    rw [← (isHermitian_outlierDiagonal N).orderedEigenvalues_normalize,
      inv_sqrt_smul_outlierDiagonal j.pos]
    exact (Matrix.orderedEigenvalues_diagonal_of_monotone (𝕜 := ℂ)
      (monotone_outlier N) j).trans (ite_eq_right hj'.ne)
  have hsub : {A : Matrix (Fin N) (Fin N) ℂ | η < |A.orderedEigenvalues j / √(N : ℝ) -
      (semicircle 0 1).quantile ((j + 1 : ℝ) / N)|} ⊆ {outlierDiagonal N}ᶜ := by
    rintro A (hlt : η < |A.orderedEigenvalues j / √(N : ℝ) - _|) rfl
    rw [he, sub_self, abs_zero] at hlt
    exact hη.not_gt hlt
  exact (measure_mono hsub).trans (by simp)

/-- The converse of `HasRigidity.hasBulkEigenvalueConvergence` fails. -/
theorem exists_hasBulkEigenvalueConvergence_not_hasRigidity :
    ∃ μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℂ),
      HasBulkEigenvalueConvergence μ ∧ ¬HasRigidity μ :=
  ⟨_, hasBulkEigenvalueConvergence_dirac_outlierDiagonal, not_hasRigidity_dirac_outlierDiagonal⟩

/-- **The ramp translated by `a ≥ 2` does not satisfy bulk eigenvalue convergence**: its
normalized eigenvalue of label `j` is `a + j / N ≥ 2 + j / N`, the classical location is at most
`2`, and `j / N ≥ 1 / 4` for the label `N / 2`.

This is the law for which the two rescalings of the gaps disagree
(`hasAveragedGapUniversalityAtEigenvalue_dirac_zero_dirac_shiftedRampDiagonal` and
`not_hasAveragedGapUniversality_dirac_zero_dirac_shiftedRampDiagonal`). The equivalence of the
two, `HasBulkEigenvalueConvergence.hasAveragedGapUniversality_iff_atEigenvalue`, assumes bulk
eigenvalue convergence of both sequences; here that hypothesis fails for one of them, as it
must. -/
theorem not_hasBulkEigenvalueConvergence_dirac_shiftedRampDiagonal {a : ℝ} (ha : 2 ≤ a) :
    ¬HasBulkEigenvalueConvergence fun N : ℕ ↦ Measure.dirac (shiftedRampDiagonal a N) := by
  intro h
  obtain ⟨N, hN, hN2⟩ := ((h.2.2 (1 / 4) (by norm_num) (1 / 8) (by norm_num) (1 / 2)
    (by norm_num)).and (eventually_ge_atTop 2)).exists
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hs : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.2 hNpos
  have hj : N / 2 < N := by omega
  have hj₀a : 2 * ((N / 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.mul_div_le N 2
  have hj₀b : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show N ≤ 2 * (N / 2) + 1 by omega)
  have hmem : shiftedRampDiagonal a N ∈ {A : Matrix (Fin N) (Fin N) ℂ |
      (1 / 8 : ℝ) < |A.orderedEigenvalues ⟨N / 2, hj⟩ / √(N : ℝ) -
        (semicircle 0 1).quantile ((((⟨N / 2, hj⟩ : Fin N).val : ℝ) + 1) / N)|} := by
    have hq := (quantile_semicircle_mem_Icc (t := (((N / 2 : ℕ) : ℝ) + 1) / N) (by positivity)
      (by rw [div_le_one hNpos]; exact_mod_cast hj)).2
    have hl : (1 / 4 : ℝ) ≤ ((N / 2 : ℕ) : ℝ) / N := by
      rw [le_div_iff₀ hNpos]
      linarith
    have he : √(N : ℝ) * (a + ((N / 2 : ℕ) : ℝ) / N) / √(N : ℝ) = a + ((N / 2 : ℕ) : ℝ) / N := by
      field_simp
    rw [Set.mem_ofPred_eq, orderedEigenvalues_shiftedRampDiagonal, he]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    linarith
  have h3 := hN ⟨N / 2, hj⟩ (by simp only; linarith) (by simp only; linarith)
  rw [Measure.dirac_apply_of_mem hmem] at h3
  have hlt : ENNReal.ofReal (1 / 2) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    norm_num
  exact absurd h3 (not_le.2 hlt)

end ProbabilityTheory
