/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.Ensemble.Gaussian
public import Dyson.GlobalLaw.Concentration
public import Dyson.GlobalLaw.SelfConsistentEquation
public import Dyson.Probability.Distributions.Semicircle
public import Dyson.Probability.RandomMeasure

/-!
# Wigner's semicircle law

For a sequence of Wigner matrices `X N`, of size `N`, the spectral measures of `X N / √N` converge
weakly to the semicircle distribution with mean `0` and variance `1`. This file proves the
theorem, in the three modes of convergence of `Dyson/Probability/RandomMeasure.lean` (almost
surely, in probability, in expectation), under the Lindeberg condition on the entries, which is
the hypothesis of Bai and Silverstein, Theorem 2.9. Matrices whose entries have fourth moments
bounded independently of the size are a special case, stated separately.

## Main definitions

* `ProbabilityTheory.LindebergCondition μ`: the Lindeberg condition for a sequence of laws of
  random matrices.

## Main results

The names are in the namespace `ProbabilityTheory`. For real symmetric or complex Hermitian
Wigner matrices that satisfy the Lindeberg condition:

* `tendstoWeaklyAE_realSpectralMeasure_semicircle`: **the semicircle law, almost surely**, for
  matrices of all sizes on one probability space, with no assumption on how they depend on each
  other.
* `tendstoWeaklyInProbability_realSpectralMeasure_semicircle`,
  `tendstoWeaklyInExpectation_realSpectralMeasure_semicircle`: in probability and in
  expectation.
* `tendsto_integral_integral_realSpectralMeasure_semicircle`: in expectation, for a sequence of
  laws with no probability space.
* `tendsto_integral_norm_resolventTransform_realSpectralMeasure_sub_of_lindebergCondition`,
  `tendsto_integral_resolventTransform_realSpectralMeasure`: the Stieltjes transform converges
  in mean to that of the semicircle distribution.

For independent identically distributed entries with finite variance, which satisfy the
Lindeberg condition (`lindebergCondition_of_forall_setIntegral_le`):

* `tendstoWeaklyAE_realSpectralMeasure_semicircle_of_identDistrib`: the semicircle law, almost
  surely, for the matrices cut out of one infinite array, as in Tao, Theorem 2.4.2, with
  centred diagonal entries. The statement `wigner_semicircle` of the lean-eval benchmark is proved
  from it in `Dyson/Examples/LeanEval.lean`.
* `tendstoWeaklyAE_realSpectralMeasure_semicircle_of_identDistrib_upper`: the same with
  hypotheses, independence included, only on what the matrix reads: the entries `X i j` with
  `i < j` and the real parts of the entries `X i i`.

For bounded entries: `lindebergCondition_of_eventually_ae_norm_lt`, the Lindeberg condition when
the entries are eventually below every `η √N`. The condition is not implied by the entries
having variance `1`: see `Dyson/Examples/Lindeberg.lean`.

Under a bound on the fourth moments, which implies the Lindeberg condition
(`lindebergCondition_of_integral_norm_pow_four_le`):

* `tendstoWeaklyAE_realSpectralMeasure_semicircle_of_integral_norm_pow_four_le`,
  `tendstoWeaklyInProbability_realSpectralMeasure_semicircle_of_integral_norm_pow_four_le`,
  `tendstoWeaklyInExpectation_realSpectralMeasure_semicircle_of_integral_norm_pow_four_le`,
  `tendsto_integral_integral_realSpectralMeasure_semicircle_of_integral_norm_pow_four_le`,
  `tendsto_measure_le_abs_integral_realSpectralMeasure_sub`: the same statements.
* `tendsto_integral_norm_resolventTransform_realSpectralMeasure_sub`,
  `ae_tendsto_resolventTransform_realSpectralMeasure`: the Stieltjes transform converges to
  that of the semicircle distribution, in mean and almost surely.
* `tendsto_integral_integral_realSpectralMeasure_gaussianOrthogonalEnsemble`,
  `tendsto_integral_integral_realSpectralMeasure_gaussianUnitaryEnsemble`,
  `tendstoWeaklyAE_realSpectralMeasure_semicircle_of_map_eq_gaussianOrthogonalEnsemble`,
  `tendstoWeaklyAE_realSpectralMeasure_semicircle_of_map_eq_gaussianUnitaryEnsemble`: the
  semicircle law for the Gaussian ensembles, in expectation and almost surely.

## The proof

1. The mean Stieltjes transform converges: `𝔼 s (z) → m (z)`. This is
   `Dyson/GlobalLaw/SelfConsistentEquation.lean`, which bounds `𝔼 |s (z) - m (z)|` in terms of
   the fourth moments, or of the quantity of the Lindeberg condition.
2. The Stieltjes transform is concentrated around its mean, for any Hermitian matrix with
   independent entries, and so is the spectral measure
   (`Dyson/GlobalLaw/Concentration.lean`). This step is where independence of the matrices of
   different sizes is not needed: the bound is summable, and the Borel–Cantelli lemma applies.
3. Convergence of Stieltjes transforms gives weak convergence
   (`MeasureTheory.exists_countable_forall_exists_finset_abs_integral_sub_lt`).

## Conventions

The matrices have entries of variance of order `1` and are divided by `√N` in the statements.
The size-`N` matrix is indexed by `Fin N`.

The statements about laws alone (in expectation, and the mean Stieltjes transform) take a
sequence of measures `μ N` on matrices. The statements almost surely and in probability take
random matrices `X N` on one probability space; nothing is assumed about how `X N` and `X M`
depend on each other for `N ≠ M`.

No assumption is made on the diagonal beyond those in `ProbabilityTheory.IsWigner`: centred,
with finite variance, which may depend on the entry and on the size. The Lindeberg condition
includes the diagonal entries. Bai and Silverstein require variance `1` on the diagonal.
Tao allows a nonzero mean on the diagonal but assumes a common law there and another above
it. Here the contribution of a diagonal entry is bounded by `𝔼 |A i i| / √N`, which the
Lindeberg condition controls.

Bai and Silverstein truncate the whole matrix, remove its diagonal, centre and rescale
(Sections 2.2.1 and 2.3.2). Here the truncation occurs inside the quadratic form in the
Schur complement formula (`integral_norm_schurForm_sub_le`). Only the entries of one row
are truncated. The Lindeberg condition controls the contribution of their tails. This
argument leaves the original matrix intact and allows the diagonal variances to depend
on the entry and on the matrix size.

## References

* Bai, Silverstein, *Spectral analysis of large dimensional random matrices*, Theorem 2.9, for
  the statement with a Lindeberg condition.
* Tao, *Topics in random matrix theory*, Theorem 2.4.2, for the minors of an infinite array
  with one common law above the diagonal and a possibly different common law on it.
* Anderson, Guionnet, Zeitouni, *An introduction to random matrices*,
  Theorems 2.1.1, 2.1.21 and 2.2.1, and Section 2.4.2 for the proof by
  Stieltjes transforms.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

namespace ProbabilityTheory

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### The Lindeberg condition -/

/-- **The Lindeberg condition** for a sequence of laws of random matrices, the `N`-th of size `N`:
for every `η > 0`,

`N⁻² ∑ i j, 𝔼 [‖A i j‖ ^ 2 ; ‖A i j‖ ≥ η √N] → 0`.

Bai–Silverstein, Theorem 2.9.

The truncated second moments are integrals in `ℝ≥0∞`, so that an entry whose square is not
integrable on its tails does not satisfy the condition by the convention that gives the value `0`
to an undefined integral. For square integrable entries this is the statement with real
integrals, see `LindebergCondition.tendsto_setIntegral` and
`lindebergCondition_of_tendsto_setIntegral`. -/
def LindebergCondition (μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜)) : Prop :=
  ∀ η : ℝ, 0 < η → Tendsto (fun N : ℕ ↦ ((N : ℝ≥0∞) ^ 2)⁻¹ *
    ∑ i, ∑ j, ∫⁻ A in {A | η * √(N : ℝ) ≤ ‖A i j‖}, ‖A i j‖ₑ ^ 2 ∂μ N) atTop (𝓝 0)

/-- For square integrable tails, the sum in the Lindeberg condition as a real number. -/
private theorem lindeberg_sum_eq_ofReal {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜)} {η : ℝ}
    (N : ℕ) (hint : ∀ i j : Fin N, IntegrableOn (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ ‖A i j‖ ^ 2)
      {A | η * √(N : ℝ) ≤ ‖A i j‖} (μ N)) :
    ((N : ℝ≥0∞) ^ 2)⁻¹ *
      ∑ i, ∑ j, ∫⁻ A in {A | η * √(N : ℝ) ≤ ‖A i j‖}, ‖A i j‖ₑ ^ 2 ∂μ N =
    ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹ *
      ∑ i, ∑ j, ∫ A in {A | η * √(N : ℝ) ≤ ‖A i j‖}, ‖A i j‖ ^ 2 ∂μ N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hterm : ∀ i j : Fin N, ∫⁻ A in {A | η * √(N : ℝ) ≤ ‖A i j‖}, ‖A i j‖ₑ ^ 2 ∂μ N =
      ENNReal.ofReal (∫ A in {A | η * √(N : ℝ) ≤ ‖A i j‖}, ‖A i j‖ ^ 2 ∂μ N) := by
    intro i j
    rw [ofReal_integral_eq_lintegral_ofReal (hint i j) (ae_of_all _ fun A ↦ by positivity)]
    refine lintegral_congr fun A ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [hterm]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow hNpos.le, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      integral_nonneg fun A ↦ by positivity]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ integral_nonneg fun A ↦ by positivity]

/-- The Lindeberg condition from its form with real integrals, for entries whose squares are
integrable on the tails. -/
theorem lindebergCondition_of_tendsto_setIntegral
    {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜)}
    (hint : ∀ (η : ℝ), 0 < η → ∀ (N : ℕ) (i j : Fin N),
      IntegrableOn (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ ‖A i j‖ ^ 2)
        {A | η * √(N : ℝ) ≤ ‖A i j‖} (μ N))
    (h : ∀ η : ℝ, 0 < η → Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ *
      ∑ i, ∑ j, ∫ A in {A | η * √(N : ℝ) ≤ ‖A i j‖}, ‖A i j‖ ^ 2 ∂μ N) atTop (𝓝 0)) :
    LindebergCondition μ := by
  intro η hη
  simp_rw [lindeberg_sum_eq_ofReal _ (hint η hη _)]
  simpa using ENNReal.tendsto_ofReal (h η hη)

/-- The Lindeberg condition in its form with real integrals, for square integrable entries. -/
theorem LindebergCondition.tendsto_setIntegral
    {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜)} (hL : LindebergCondition μ)
    (hint : ∀ (N : ℕ) (i j : Fin N),
      Integrable (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ ‖A i j‖ ^ 2) (μ N))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ *
      ∑ i, ∑ j, ∫ A in {A | η * √(N : ℝ) ≤ ‖A i j‖}, ‖A i j‖ ^ 2 ∂μ N) atTop (𝓝 0) := by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hL η hη)
  refine h.congr fun N ↦ ?_
  simp only [Function.comp_apply]
  rw [lindeberg_sum_eq_ofReal N fun i j ↦ (hint N i j).integrableOn, ENNReal.toReal_ofReal]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    integral_nonneg fun A ↦ by positivity)

/-- **The Lindeberg condition rejects tails that are not square integrable**: for every `η > 0`
and all large `N`, every truncated second moment `𝔼 [‖A i j‖ ^ 2 ; ‖A i j‖ ≥ η √N]` is finite. -/
theorem LindebergCondition.eventually_lintegral_lt_top
    {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜)} (hL : LindebergCondition μ) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ i j : Fin N,
      ∫⁻ A in {A | η * √(N : ℝ) ≤ ‖A i j‖}, ‖A i j‖ₑ ^ 2 ∂μ N < ∞ := by
  filter_upwards [(hL η hη).eventually (gt_mem_nhds zero_lt_one)] with N hN i j
  have hne : ((N : ℝ≥0∞) ^ 2)⁻¹ ≠ 0 := by simp
  have hsum : ∑ i, ∑ j, ∫⁻ A in {A | η * √(N : ℝ) ≤ ‖A i j‖}, ‖A i j‖ₑ ^ 2 ∂μ N ≠ ∞ := by
    intro h
    rw [h, ENNReal.mul_top hne] at hN
    exact not_top_lt hN
  exact ((ENNReal.sum_ne_top.1 ((ENNReal.sum_ne_top.1 hsum) i (Finset.mem_univ i))) j
    (Finset.mem_univ j)).lt_top

/-- Entries with uniformly bounded fourth moments satisfy the Lindeberg condition. -/
theorem lindebergCondition_of_integral_norm_pow_four_le
    {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜)} {M : ℝ}
    (hint : ∀ N i j, Integrable (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ ‖A i j‖ ^ 4) (μ N))
    (hM : ∀ N i j, ∫ A, ‖A i j‖ ^ 4 ∂μ N ≤ M) : LindebergCondition μ := by
  refine lindebergCondition_of_tendsto_setIntegral (fun η hη N i j ↦ ?_) ?_
  · -- on the tail `‖A i j‖ ≥ t` the square is at most the fourth power over `t ^ 2`
    have hN : (0 : ℝ) < N := by
      exact_mod_cast Nat.pos_of_ne_zero (fun h ↦ by subst h; exact i.elim0)
    have ht : 0 < η * √(N : ℝ) := by positivity
    have hs : MeasurableSet {A : Matrix (Fin N) (Fin N) 𝕜 | η * √(N : ℝ) ≤ ‖A i j‖} :=
      measurableSet_le measurable_const Matrix.measurable_apply.norm
    refine Integrable.mono' ((hint N i j).integrableOn.const_mul ((η * √(N : ℝ)) ^ 2)⁻¹)
      (Matrix.measurable_apply.norm.pow_const 2).aestronglyMeasurable
      ((ae_restrict_iff' hs).2 (ae_of_all _ fun A hA ↦ ?_))
    have hA' : η * √(N : ℝ) ≤ ‖A i j‖ := hA
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hA' 2) (sq_nonneg ‖A i j‖)]
  intro η hη
  -- each truncated second moment is at most `M / (η ^ 2 * N)`
  have key : ∀ (N : ℕ) (i j : Fin N),
      ∫ A in {A | η * √(N : ℝ) ≤ ‖A i j‖}, ‖A i j‖ ^ 2 ∂μ N ≤ M / (η ^ 2 * N) := by
    intro N i j
    have hN : (0 : ℝ) < N := by
      exact_mod_cast Nat.pos_of_ne_zero (fun h ↦ by subst h; exact i.elim0)
    have hc : 0 < η ^ 2 * N := by positivity
    have hset : MeasurableSet {A : Matrix (Fin N) (Fin N) 𝕜 | η * √(N : ℝ) ≤ ‖A i j‖} :=
      measurableSet_le measurable_const Matrix.measurable_apply.norm
    have hpt : ∀ A ∈ {A : Matrix (Fin N) (Fin N) 𝕜 | η * √(N : ℝ) ≤ ‖A i j‖},
        ‖A i j‖ ^ 2 ≤ (η ^ 2 * N)⁻¹ * ‖A i j‖ ^ 4 := by
      intro A hA
      have h1 : η ^ 2 * N ≤ ‖A i j‖ ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) (show η * √(N : ℝ) ≤ ‖A i j‖ from hA) 2
        rwa [mul_pow, Real.sq_sqrt hN.le] at this
      rw [inv_mul_eq_div, le_div_iff₀ hc]
      nlinarith [sq_nonneg (‖A i j‖ ^ 2)]
    have hint4 : IntegrableOn (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ (η ^ 2 * N)⁻¹ * ‖A i j‖ ^ 4)
        {A | η * √(N : ℝ) ≤ ‖A i j‖} (μ N) := ((hint N i j).const_mul _).integrableOn
    have hint2 : IntegrableOn (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ ‖A i j‖ ^ 2)
        {A | η * √(N : ℝ) ≤ ‖A i j‖} (μ N) := by
      refine Integrable.mono' hint4
        (Matrix.measurable_apply.norm.pow_const 2).aestronglyMeasurable ?_
      refine (ae_restrict_iff' hset).2 (Eventually.of_forall fun A hA ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact hpt A hA
    calc ∫ A in {A | η * √(N : ℝ) ≤ ‖A i j‖}, ‖A i j‖ ^ 2 ∂μ N
        ≤ ∫ A in {A | η * √(N : ℝ) ≤ ‖A i j‖}, (η ^ 2 * N)⁻¹ * ‖A i j‖ ^ 4 ∂μ N :=
          setIntegral_mono_on hint2 hint4 hset hpt
      _ ≤ ∫ A, (η ^ 2 * N)⁻¹ * ‖A i j‖ ^ 4 ∂μ N :=
          setIntegral_le_integral ((hint N i j).const_mul _)
            (Eventually.of_forall fun A ↦ by positivity)
      _ = (η ^ 2 * N)⁻¹ * ∫ A, ‖A i j‖ ^ 4 ∂μ N := integral_const_mul _ _
      _ ≤ M / (η ^ 2 * N) := by
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (hM N i j) (by positivity)
  have hnonneg : ∀ N : ℕ, 0 ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j,
      ∫ A in {A | η * √(N : ℝ) ≤ ‖A i j‖}, ‖A i j‖ ^ 2 ∂μ N := fun N ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      integral_nonneg fun A ↦ by positivity)
  have hupper : ∀ᶠ N : ℕ in atTop, ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j,
      ∫ A in {A | η * √(N : ℝ) ≤ ‖A i j‖}, ‖A i j‖ ^ 2 ∂μ N ≤ (M / η ^ 2) * (N : ℝ)⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    calc ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, ∫ A in {A | η * √(N : ℝ) ≤ ‖A i j‖}, ‖A i j‖ ^ 2 ∂μ N
        ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ _i : Fin N, ∑ _j : Fin N, M / (η ^ 2 * N) := by
          gcongr with i _ j _
          exact key N i j
      _ = (M / η ^ 2) * (N : ℝ)⁻¹ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall hnonneg) hupper
  simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (M / η ^ 2)

/-- The contribution of the large values to the second moment tends to `0`. -/
theorem tendsto_setIntegral_norm_sq_atTop {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {ρ : Measure E} (h : MemLp id 2 ρ) :
    Tendsto (fun t : ℝ ↦ ∫ x in {x | t ≤ ‖x‖}, ‖x‖ ^ 2 ∂ρ) atTop (𝓝 0) := by
  have hint : Integrable (fun x : E ↦ ‖x‖ ^ 2) ρ := h.integrable_norm_pow (by norm_num)
  have hset : ∀ t : ℝ, MeasurableSet {x : E | t ≤ ‖x‖} := fun t ↦
    measurableSet_le measurable_const measurable_norm
  have h0 : (0 : ℝ) = ∫ _x : E, (0 : ℝ) ∂ρ := by simp
  simp_rw [← integral_indicator (hset _)]
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun x : E ↦ ‖x‖ ^ 2)
    (Eventually.of_forall fun t ↦ hint.aestronglyMeasurable.indicator (hset t))
    (Eventually.of_forall fun t ↦ Eventually.of_forall fun x ↦ ?_) hint
    (Eventually.of_forall fun x ↦ ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)]
    exact Set.indicator_le_self' (fun _ _ ↦ by positivity) _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ‖x‖] with t ht
    rw [Set.indicator_of_notMem]
    exact not_le.2 ht

/-- If for every `η > 0` the entries are eventually below `η √N` almost surely, then the
Lindeberg condition holds: the truncated second moments eventually vanish. -/
theorem lindebergCondition_of_eventually_ae_norm_lt
    {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜)}
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, ∀ i j : Fin N,
      ∀ᵐ A ∂μ N, ‖A i j‖ < η * √(N : ℝ)) :
    LindebergCondition μ := by
  intro η hη
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h η hη] with N hN
  have h0 : ∀ i j : Fin N,
      ∫⁻ A in {A | η * √(N : ℝ) ≤ ‖A i j‖}, ‖A i j‖ₑ ^ 2 ∂μ N = 0 := fun i j ↦ by
    have hnull : μ N {A | η * √(N : ℝ) ≤ ‖A i j‖} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hN i j] with A hA
      simpa using hA
    rw [Measure.restrict_eq_zero.2 hnull, lintegral_zero_measure]
  simp [h0]

/-- Entries that are uniformly square integrable satisfy the Lindeberg condition. -/
theorem lindebergCondition_of_forall_setIntegral_le
    {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜)} {ψ : ℝ → ℝ} (hψ : Tendsto ψ atTop (𝓝 0))
    (hint : ∀ (N : ℕ) (i j : Fin N),
      Integrable (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ ‖A i j‖ ^ 2) (μ N))
    (h : ∀ (N : ℕ) (i j : Fin N) (t : ℝ),
      ∫ A in {A | t ≤ ‖A i j‖}, ‖A i j‖ ^ 2 ∂μ N ≤ ψ t) :
    LindebergCondition μ := by
  refine lindebergCondition_of_tendsto_setIntegral
    (fun η _ N i j ↦ (hint N i j).integrableOn) ?_
  intro η hη
  have hlim : Tendsto (fun N : ℕ ↦ ψ (η * √(N : ℝ))) atTop (𝓝 0) :=
    hψ.comp ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hη)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        integral_nonneg fun A ↦ by positivity)) ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  calc ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, ∫ A in {A | η * √(N : ℝ) ≤ ‖A i j‖}, ‖A i j‖ ^ 2 ∂μ N
      ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ _i : Fin N, ∑ _j : Fin N, ψ (η * √(N : ℝ)) := by
        gcongr with i _ j _
        exact h N i j _
    _ = ψ (η * √(N : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

theorem lindebergCondition_gaussianOrthogonalEnsemble :
    LindebergCondition fun N ↦ gaussianOrthogonalEnsemble (Fin N) := by
  have hmeas : ∀ (N : ℕ) (i j : Fin N), AEStronglyMeasurable (fun x : ℝ ↦ ‖x‖ ^ 4)
      ((gaussianOrthogonalEnsemble (Fin N)).map fun A ↦ A i j) :=
    fun N i j ↦ (measurable_norm.pow_const 4).aestronglyMeasurable
  have hg : ∀ v : NNReal, Integrable (fun x : ℝ ↦ ‖x‖ ^ 4) (gaussianReal 0 v) := fun v ↦
    (memLp_id_gaussianReal' (μ := 0) (v := v) 4 (by simp)).integrable_norm_pow (by norm_num)
  refine lindebergCondition_of_integral_norm_pow_four_le
    (M := ∫ x, ‖x‖ ^ 4 ∂gaussianReal 0 1 + ∫ x, ‖x‖ ^ 4 ∂gaussianReal 0 2)
    (fun N i j ↦ ?_) fun N i j ↦ ?_
  · have h := (integrable_map_measure (hmeas N i j) Matrix.measurable_apply.aemeasurable).1
      (by rw [gaussianOrthogonalEnsemble_map_apply]; exact hg _)
    exact h
  · have h := integral_map (μ := gaussianOrthogonalEnsemble (Fin N))
      (φ := fun A : Matrix (Fin N) (Fin N) ℝ ↦ A i j) Matrix.measurable_apply.aemeasurable
      (hmeas N i j)
    rw [← h, gaussianOrthogonalEnsemble_map_apply]
    have h1 : 0 ≤ ∫ x, ‖x‖ ^ 4 ∂gaussianReal 0 1 := integral_nonneg fun x ↦ by positivity
    have h2 : 0 ≤ ∫ x, ‖x‖ ^ 4 ∂gaussianReal 0 2 := integral_nonneg fun x ↦ by positivity
    split_ifs <;> linarith

theorem lindebergCondition_gaussianUnitaryEnsemble :
    LindebergCondition fun N ↦ gaussianUnitaryEnsemble (Fin N) :=
  lindebergCondition_of_integral_norm_pow_four_le
    (fun N i j ↦ (memLp_apply_gaussianUnitaryEnsemble i j 4 (by simp)).integrable_norm_pow
      (by norm_num))
    fun N i j ↦ integral_norm_pow_apply_gaussianUnitaryEnsemble_le i j 4

/-! ### The semicircle law for laws of matrices -/

section Laws

variable {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜)}

/-- **The Stieltjes transform of a Wigner matrix converges in mean** to that of the semicircle
distribution, `𝔼 |s (z) - m (z)| → 0`, under the Lindeberg condition. -/
theorem tendsto_integral_norm_resolventTransform_realSpectralMeasure_sub_of_lindebergCondition
    (hμ : ∀ N, IsWigner (μ N)) (hL : LindebergCondition μ) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun N : ℕ ↦ ∫ A, ‖resolventTransform
      ((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • A).realSpectralMeasure z -
        resolventTransform (semicircle 0 1) z‖ ∂μ N) atTop (𝓝 0) := by
  have key : ∀ w : ℂ, 0 < w.im → Tendsto (fun N : ℕ ↦ ∫ A, ‖resolventTransform
      ((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • A).realSpectralMeasure w -
        resolventTransform (semicircle 0 1) w‖ ∂μ N) atTop (𝓝 0) := by
    intro w hw
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hwi : 0 < w.im⁻¹ := inv_pos.2 hw
    set K : ℝ := (w.im⁻¹ * 2 + (1 + 16 * w.im⁻¹ ^ 2) / 2 + 1) / w.im ^ 2 with hK
    have hK0 : 0 < K := by positivity
    set η : ℝ := ε / (2 * K) with hηdef
    have hη : 0 < η := by positivity
    set C₁ : ℝ := (w.im⁻¹ * (2 / η + 4) + η⁻¹) / w.im ^ 2 with hC₁
    set C₂ : ℝ := w.im⁻¹ / w.im ^ 2 with hC₂
    have hint2 : ∀ (N : ℕ) (i j : Fin N),
        Integrable (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ ‖A i j‖ ^ 2) (μ N) := fun N i j ↦
      let ⟨_, hS, _⟩ := hμ N
      (hS.memLp i j).integrable_norm_pow (by norm_num)
    have hlim := (((hL.tendsto_setIntegral hint2 hη).const_mul C₁).const_add (η * K)).add
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C₂)
    have hηK : η * K + C₁ * 0 + C₂ * 0 < ε := by
      rw [mul_zero, mul_zero, add_zero, add_zero, hηdef]
      have : ε / (2 * K) * K = ε / 2 := by
        field_simp
      rw [this]
      linarith
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
      ((hlim.eventually_lt_const hηK).and (eventually_ne_atTop 0))
    refine ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun A ↦ norm_nonneg _)]
    have hb := integral_norm_resolventTransform_sub_le_of_truncation h2 (hμ N) hw hη
    refine lt_of_le_of_lt (hb.trans (le_of_eq ?_)) h1
    rw [hK, hC₁, hC₂, mul_inv]
    ring
  rcases lt_or_gt_of_ne hz with h | h
  · have heq : ∀ ν : Measure ℝ, ‖resolventTransform ν z - resolventTransform (semicircle 0 1) z‖ =
        ‖resolventTransform ν (conj z) - resolventTransform (semicircle 0 1) (conj z)‖ :=
      fun ν ↦ by
        rw [resolventTransform_conj, resolventTransform_conj, ← map_sub, RCLike.norm_conj]
    simp_rw [heq]
    exact key (conj z) (by simpa using h)
  · exact key z h

/-- **The mean Stieltjes transform of a Wigner matrix converges to that of the semicircle
distribution**, under the Lindeberg condition. -/
theorem tendsto_integral_resolventTransform_realSpectralMeasure (hμ : ∀ N, IsWigner (μ N))
    (hL : LindebergCondition μ) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun N : ℕ ↦ ∫ A, resolventTransform
      ((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • A).realSpectralMeasure z ∂μ N) atTop
      (𝓝 (resolventTransform (semicircle 0 1) z)) := by
  have hA := tendsto_integral_norm_resolventTransform_realSpectralMeasure_sub_of_lindebergCondition
    hμ hL hz
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun N ↦ norm_nonneg _) (fun N ↦ ?_) hA
  obtain ⟨S, hS, -⟩ := hμ N
  have := hS.isProbabilityMeasure
  have hsint := integrable_resolventTransform_realSpectralMeasure (μ := μ N) hS.isHermitian
    (√(N : ℝ))⁻¹ hz
  calc ‖(∫ A, resolventTransform ((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • A).realSpectralMeasure z ∂μ N) -
        resolventTransform (semicircle 0 1) z‖
      = ‖∫ A, (resolventTransform ((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • A).realSpectralMeasure z -
        resolventTransform (semicircle 0 1) z) ∂μ N‖ := by
        rw [integral_sub hsint (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ _ := norm_integral_le_integral_norm _

/-- **Wigner's semicircle law, in expectation**: for every bounded continuous `f`, the mean of
`∫ f` against the spectral measure of `A / √N` converges to `∫ f` against the semicircle
distribution. -/
theorem tendsto_integral_integral_realSpectralMeasure_semicircle (hμ : ∀ N, IsWigner (μ N))
    (hL : LindebergCondition μ) (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ A, (∫ x, f x
      ∂((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • A).realSpectralMeasure) ∂μ N) atTop
      (𝓝 (∫ x, f x ∂semicircle 0 1)) :=
  tendsto_integral_integral_of_tendsto_integral_resolventTransform
    (c := fun N : ℕ ↦ (√(N : ℝ))⁻¹) (fun N ↦ (hμ N).isHermitian) (fun N ↦ (hμ N).iIndepFun)
    (fun _ hz ↦ tendsto_integral_resolventTransform_realSpectralMeasure hμ hL hz.ne') f

/-! #### Under a bound on the fourth moments

The three statements below assume that the fourth moments of the entries are bounded
independently of the size, which implies the Lindeberg condition
(`lindebergCondition_of_integral_norm_pow_four_le`). They are proved: the convergence of the
mean Stieltjes transform is in `Dyson/GlobalLaw/SelfConsistentEquation.lean`, and the rest is
`Dyson/GlobalLaw/Concentration.lean`. -/

/-- **The Stieltjes transform of a Wigner matrix converges in mean** to that of the semicircle
distribution: `𝔼 |s (z) - m (z)| → 0`, for Wigner matrices with bounded fourth moments. -/
theorem tendsto_integral_norm_resolventTransform_realSpectralMeasure_sub {M : ℝ}
    (hμ : ∀ N, IsWigner (μ N))
    (hint : ∀ N i j, Integrable (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ ‖A i j‖ ^ 4) (μ N))
    (hM : ∀ N i j, ∫ A, ‖A i j‖ ^ 4 ∂μ N ≤ M) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun N : ℕ ↦ ∫ A, ‖resolventTransform
      ((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • A).realSpectralMeasure z -
        resolventTransform (semicircle 0 1) z‖ ∂μ N) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_integral_norm_resolventTransform_sub_le hμ hint hM hz
  refine squeeze_zero' (Eventually.of_forall fun N ↦ integral_nonneg fun A ↦ norm_nonneg _)
    ((eventually_ne_atTop 0).mono fun N hN ↦ hC N hN) ?_
  exact tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- The mean Stieltjes transform of a Wigner matrix with bounded fourth moments converges to that
of the semicircle distribution. -/
theorem tendsto_integral_resolventTransform_realSpectralMeasure_of_integral_norm_pow_four_le
    {M : ℝ} (hμ : ∀ N, IsWigner (μ N))
    (hint : ∀ N i j, Integrable (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ ‖A i j‖ ^ 4) (μ N))
    (hM : ∀ N i j, ∫ A, ‖A i j‖ ^ 4 ∂μ N ≤ M) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun N : ℕ ↦ ∫ A, resolventTransform
      ((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • A).realSpectralMeasure z ∂μ N) atTop
      (𝓝 (resolventTransform (semicircle 0 1) z)) := by
  have hA := tendsto_integral_norm_resolventTransform_realSpectralMeasure_sub hμ hint hM hz
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun N ↦ norm_nonneg _) (fun N ↦ ?_) hA
  obtain ⟨S, hS, -⟩ := hμ N
  have := hS.isProbabilityMeasure
  have hsint := integrable_resolventTransform_realSpectralMeasure (μ := μ N) hS.isHermitian
    (√(N : ℝ))⁻¹ hz
  calc ‖(∫ A, resolventTransform ((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • A).realSpectralMeasure z ∂μ N) -
        resolventTransform (semicircle 0 1) z‖
      = ‖∫ A, (resolventTransform ((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • A).realSpectralMeasure z -
        resolventTransform (semicircle 0 1) z) ∂μ N‖ := by
        rw [integral_sub hsint (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ _ := norm_integral_le_integral_norm _

/-- **Wigner's semicircle law for Wigner matrices with bounded fourth moments, in probability,
for a sequence of laws**: for every bounded continuous `f` and `δ > 0`, the probability that
`∫ f` against the spectral measure of `A / √N` differs from `∫ f` against the semicircle
distribution by at least `δ` tends to `0`. -/
theorem tendsto_measure_le_abs_integral_realSpectralMeasure_sub {M : ℝ}
    (hμ : ∀ N, IsWigner (μ N))
    (hint : ∀ N i j, Integrable (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ ‖A i j‖ ^ 4) (μ N))
    (hM : ∀ N i j, ∫ A, ‖A i j‖ ^ 4 ∂μ N ≤ M) (f : BoundedContinuousFunction ℝ ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ μ N {A | δ ≤ |(∫ x, f x
      ∂((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • A).realSpectralMeasure) - ∫ x, f x ∂semicircle 0 1|}) atTop
      (𝓝 0) :=
  tendsto_measure_le_abs_integral_sub_of_tendsto_integral_resolventTransform
    (c := fun N : ℕ ↦ (√(N : ℝ))⁻¹) (fun N ↦ (hμ N).isHermitian) (fun N ↦ (hμ N).iIndepFun)
    (fun _ hz ↦ tendsto_integral_resolventTransform_realSpectralMeasure_of_integral_norm_pow_four_le
      hμ hint hM hz.ne') f hδ

/-- **Wigner's semicircle law, in expectation, for Wigner matrices with bounded fourth
moments.** -/
theorem tendsto_integral_integral_realSpectralMeasure_semicircle_of_integral_norm_pow_four_le
    {M : ℝ} (hμ : ∀ N, IsWigner (μ N))
    (hint : ∀ N i j, Integrable (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ ‖A i j‖ ^ 4) (μ N))
    (hM : ∀ N i j, ∫ A, ‖A i j‖ ^ 4 ∂μ N ≤ M) (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ A, (∫ x, f x
      ∂((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • A).realSpectralMeasure) ∂μ N) atTop
      (𝓝 (∫ x, f x ∂semicircle 0 1)) :=
  tendsto_integral_integral_of_tendsto_integral_resolventTransform
    (c := fun N : ℕ ↦ (√(N : ℝ))⁻¹) (fun N ↦ (hμ N).isHermitian) (fun N ↦ (hμ N).iIndepFun)
    (fun _ hz ↦ tendsto_integral_resolventTransform_realSpectralMeasure_of_integral_norm_pow_four_le
      hμ hint hM hz.ne') f

/-- **The semicircle law for the Gaussian orthogonal ensemble**, in expectation. -/
theorem tendsto_integral_integral_realSpectralMeasure_gaussianOrthogonalEnsemble
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ A, (∫ x, f x
      ∂((((√(N : ℝ))⁻¹ : ℝ) : ℝ) • A).realSpectralMeasure)
        ∂gaussianOrthogonalEnsemble (Fin N)) atTop (𝓝 (∫ x, f x ∂semicircle 0 1)) :=
  tendsto_integral_integral_realSpectralMeasure_semicircle_of_integral_norm_pow_four_le
    (fun _ ↦ isWigner_gaussianOrthogonalEnsemble)
    (fun _ i j ↦ (memLp_apply_gaussianOrthogonalEnsemble i j 4 (by simp)).integrable_norm_pow
      (by norm_num))
    (fun _ i j ↦ integral_norm_pow_apply_gaussianOrthogonalEnsemble_le i j 4) f

/-- **The semicircle law for the Gaussian unitary ensemble**, in expectation. -/
theorem tendsto_integral_integral_realSpectralMeasure_gaussianUnitaryEnsemble
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ A, (∫ x, f x
      ∂((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).realSpectralMeasure)
        ∂gaussianUnitaryEnsemble (Fin N)) atTop (𝓝 (∫ x, f x ∂semicircle 0 1)) :=
  tendsto_integral_integral_realSpectralMeasure_semicircle_of_integral_norm_pow_four_le
    (fun _ ↦ isWigner_gaussianUnitaryEnsemble)
    (fun _ i j ↦ (memLp_apply_gaussianUnitaryEnsemble i j 4 (by simp)).integrable_norm_pow
      (by norm_num))
    (fun _ i j ↦ integral_norm_pow_apply_gaussianUnitaryEnsemble_le i j 4) f

end Laws

/-! ### The semicircle law for random matrices on a probability space -/

section RandomMatrices

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ∀ N : ℕ, Ω → Matrix (Fin N) (Fin N) 𝕜}

/-- **Wigner's semicircle law, almost surely.** Let `X N` be Wigner matrices of size `N` on one
probability space, satisfying the Lindeberg condition. Then almost surely the spectral measure of
`X N / √N` converges weakly to the semicircle distribution.

Bai–Silverstein, Theorem 2.9, uses the same Lindeberg sum (2.2.1) and also assumes variance
`1` on the diagonal. Here the diagonal variances need only be finite, subject to that sum.
For one infinite array with a common law above the diagonal and another on it, compare Tao,
Theorem 2.4.2, which also allows a nonzero diagonal mean. -/
theorem tendstoWeaklyAE_realSpectralMeasure_semicircle (hX : ∀ N, HasWignerLaw (X N) P)
    (hL : LindebergCondition fun N ↦ P.map (X N)) :
    TendstoWeaklyAE P
      (fun (N : ℕ) ω ↦ ((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • X N ω).realSpectralMeasure) atTop
      (semicircle 0 1) :=
  tendstoWeaklyAE_of_tendsto_integral_resolventTransform (c := fun N : ℕ ↦ (√(N : ℝ))⁻¹)
    (fun N ↦ (hX N).aemeasurable) (fun N ↦ (hX N).isWigner_map.isHermitian)
    (fun N ↦ (hX N).isWigner_map.iIndepFun)
    fun _ hz ↦ tendsto_integral_resolventTransform_realSpectralMeasure
      (fun N ↦ (hX N).isWigner_map) hL hz.ne'

/-- **Wigner's semicircle law, in probability.**
For the real i.i.d. case see Anderson–Guionnet–Zeitouni, Theorems 2.1.1 and 2.1.21. -/
theorem tendstoWeaklyInProbability_realSpectralMeasure_semicircle
    (hX : ∀ N, HasWignerLaw (X N) P) (hL : LindebergCondition fun N ↦ P.map (X N)) :
    TendstoWeaklyInProbability P
      (fun (N : ℕ) ω ↦ ((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • X N ω).realSpectralMeasure) atTop
      (semicircle 0 1) :=
  tendstoWeaklyInProbability_of_tendsto_integral_resolventTransform
    (c := fun N : ℕ ↦ (√(N : ℝ))⁻¹)
    (fun N ↦ (hX N).aemeasurable) (fun N ↦ (hX N).isWigner_map.isHermitian)
    (fun N ↦ (hX N).isWigner_map.iIndepFun)
    fun _ hz ↦ tendsto_integral_resolventTransform_realSpectralMeasure
      (fun N ↦ (hX N).isWigner_map) hL hz.ne'

/-- **Wigner's semicircle law, in expectation**, for random matrices on a probability space. -/
theorem tendstoWeaklyInExpectation_realSpectralMeasure_semicircle
    (hX : ∀ N, HasWignerLaw (X N) P) (hL : LindebergCondition fun N ↦ P.map (X N)) :
    TendstoWeaklyInExpectation P
      (fun (N : ℕ) ω ↦ ((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • X N ω).realSpectralMeasure) atTop
      (semicircle 0 1) :=
  tendstoWeaklyInExpectation_of_tendsto_integral_resolventTransform
    (c := fun N : ℕ ↦ (√(N : ℝ))⁻¹)
    (fun N ↦ (hX N).aemeasurable) (fun N ↦ (hX N).isWigner_map.isHermitian)
    (fun N ↦ (hX N).isWigner_map.iIndepFun)
    fun _ hz ↦ tendsto_integral_resolventTransform_realSpectralMeasure
      (fun N ↦ (hX N).isWigner_map) hL hz.ne'

/-! #### Under a bound on the fourth moments -/

/-- The mean Stieltjes transform of Wigner matrices with bounded fourth moments on a probability
space converges to that of the semicircle distribution. -/
private theorem tendsto_integral_resolventTransform_map_of_integral_norm_pow_four_le {M : ℝ}
    (hX : ∀ N, HasWignerLaw (X N) P)
    (hint : ∀ N i j, Integrable (fun ω ↦ ‖X N ω i j‖ ^ 4) P)
    (hM : ∀ N i j, ∫ ω, ‖X N ω i j‖ ^ 4 ∂P ≤ M) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun N : ℕ ↦ ∫ A, resolventTransform
      ((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • A).realSpectralMeasure z ∂P.map (X N)) atTop
      (𝓝 (resolventTransform (semicircle 0 1) z)) := by
  have hm4 : ∀ (N : ℕ) (i j : Fin N),
      Measurable fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ ‖A i j‖ ^ 4 := fun N i j ↦
    Matrix.measurable_apply.norm.pow_const 4
  exact tendsto_integral_resolventTransform_realSpectralMeasure_of_integral_norm_pow_four_le
    (μ := fun N ↦ P.map (X N)) (fun N ↦ (hX N).isWigner_map)
    (fun N i j ↦ (integrable_map_measure (hm4 N i j).aestronglyMeasurable
      (hX N).aemeasurable).2 (hint N i j))
    (fun N i j ↦ by
      rw [integral_map (hX N).aemeasurable (hm4 N i j).aestronglyMeasurable]
      exact hM N i j) hz

/-- **The Stieltjes transform of a Wigner matrix converges almost surely** to that of the
semicircle distribution, for Wigner matrices with bounded fourth moments on one probability
space. Nothing is assumed about how the matrices of different sizes depend on each other. -/
theorem ae_tendsto_resolventTransform_realSpectralMeasure {M : ℝ}
    (hX : ∀ N, HasWignerLaw (X N) P)
    (hint : ∀ N i j, Integrable (fun ω ↦ ‖X N ω i j‖ ^ 4) P)
    (hM : ∀ N i j, ∫ ω, ‖X N ω i j‖ ^ 4 ∂P ≤ M) {z : ℂ} (hz : z.im ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ resolventTransform
      ((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • X N ω).realSpectralMeasure z) atTop
      (𝓝 (resolventTransform (semicircle 0 1) z)) :=
  ae_tendsto_resolventTransform_of_tendsto_integral_resolventTransform
    (c := fun N : ℕ ↦ (√(N : ℝ))⁻¹)
    (fun N ↦ (hX N).aemeasurable) (fun N ↦ (hX N).isWigner_map.isHermitian)
    (fun N ↦ (hX N).isWigner_map.iIndepFun) hz
    (tendsto_integral_resolventTransform_map_of_integral_norm_pow_four_le hX hint hM hz)

/-- **Wigner's semicircle law, almost surely, for Wigner matrices with bounded fourth
moments.** Let `X N` be Wigner matrices of size `N` on one probability space, whose entries have
fourth moments bounded independently of `N`. Then almost surely the spectral measure of
`X N / √N` converges weakly to the semicircle distribution. Nothing is assumed about how `X N`
and `X M` depend on each other for `N ≠ M`. -/
theorem tendstoWeaklyAE_realSpectralMeasure_semicircle_of_integral_norm_pow_four_le {M : ℝ}
    (hX : ∀ N, HasWignerLaw (X N) P)
    (hint : ∀ N i j, Integrable (fun ω ↦ ‖X N ω i j‖ ^ 4) P)
    (hM : ∀ N i j, ∫ ω, ‖X N ω i j‖ ^ 4 ∂P ≤ M) :
    TendstoWeaklyAE P
      (fun (N : ℕ) ω ↦ ((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • X N ω).realSpectralMeasure) atTop
      (semicircle 0 1) :=
  tendstoWeaklyAE_of_tendsto_integral_resolventTransform (c := fun N : ℕ ↦ (√(N : ℝ))⁻¹)
    (fun N ↦ (hX N).aemeasurable) (fun N ↦ (hX N).isWigner_map.isHermitian)
    (fun N ↦ (hX N).isWigner_map.iIndepFun)
    fun _ hz ↦ tendsto_integral_resolventTransform_map_of_integral_norm_pow_four_le hX hint hM
      hz.ne'

/-- **Wigner's semicircle law, in probability, for Wigner matrices with bounded fourth
moments.** -/
theorem tendstoWeaklyInProbability_realSpectralMeasure_semicircle_of_integral_norm_pow_four_le
    {M : ℝ} (hX : ∀ N, HasWignerLaw (X N) P)
    (hint : ∀ N i j, Integrable (fun ω ↦ ‖X N ω i j‖ ^ 4) P)
    (hM : ∀ N i j, ∫ ω, ‖X N ω i j‖ ^ 4 ∂P ≤ M) :
    TendstoWeaklyInProbability P
      (fun (N : ℕ) ω ↦ ((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • X N ω).realSpectralMeasure) atTop
      (semicircle 0 1) :=
  tendstoWeaklyInProbability_of_tendsto_integral_resolventTransform
    (c := fun N : ℕ ↦ (√(N : ℝ))⁻¹)
    (fun N ↦ (hX N).aemeasurable) (fun N ↦ (hX N).isWigner_map.isHermitian)
    (fun N ↦ (hX N).isWigner_map.iIndepFun)
    fun _ hz ↦ tendsto_integral_resolventTransform_map_of_integral_norm_pow_four_le hX hint hM
      hz.ne'

/-- **Wigner's semicircle law, in expectation, for Wigner matrices with bounded fourth moments**
on a probability space. -/
theorem tendstoWeaklyInExpectation_realSpectralMeasure_semicircle_of_integral_norm_pow_four_le
    {M : ℝ} (hX : ∀ N, HasWignerLaw (X N) P)
    (hint : ∀ N i j, Integrable (fun ω ↦ ‖X N ω i j‖ ^ 4) P)
    (hM : ∀ N i j, ∫ ω, ‖X N ω i j‖ ^ 4 ∂P ≤ M) :
    TendstoWeaklyInExpectation P
      (fun (N : ℕ) ω ↦ ((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • X N ω).realSpectralMeasure) atTop
      (semicircle 0 1) :=
  tendstoWeaklyInExpectation_of_tendsto_integral_resolventTransform
    (c := fun N : ℕ ↦ (√(N : ℝ))⁻¹)
    (fun N ↦ (hX N).aemeasurable) (fun N ↦ (hX N).isWigner_map.isHermitian)
    (fun N ↦ (hX N).isWigner_map.iIndepFun)
    fun _ hz ↦ tendsto_integral_resolventTransform_map_of_integral_norm_pow_four_le hX hint hM
      hz.ne'

/-! #### The Gaussian ensembles -/

/-- **The semicircle law for the Gaussian orthogonal ensemble, almost surely**: for random
matrices `X N` on one probability space, the `N`-th with the law of the GOE of size `N`, with no
assumption on how they depend on each other. -/
theorem tendstoWeaklyAE_realSpectralMeasure_semicircle_of_map_eq_gaussianOrthogonalEnsemble
    {X : ∀ N : ℕ, Ω → Matrix (Fin N) (Fin N) ℝ} (hX : ∀ N, AEMeasurable (X N) P)
    (hlaw : ∀ N, P.map (X N) = gaussianOrthogonalEnsemble (Fin N)) :
    TendstoWeaklyAE P
      (fun (N : ℕ) ω ↦ ((((√(N : ℝ))⁻¹ : ℝ) : ℝ) • X N ω).realSpectralMeasure) atTop
      (semicircle 0 1) :=
  tendstoWeaklyAE_realSpectralMeasure_semicircle
    (fun N ↦ ⟨hX N, by rw [hlaw N]; exact isWigner_gaussianOrthogonalEnsemble⟩)
    (by simp_rw [hlaw]; exact lindebergCondition_gaussianOrthogonalEnsemble)

/-- **The semicircle law for the Gaussian unitary ensemble, almost surely**: for random matrices
`X N` on one probability space, the `N`-th with the law of the GUE of size `N`, with no
assumption on how they depend on each other. -/
theorem tendstoWeaklyAE_realSpectralMeasure_semicircle_of_map_eq_gaussianUnitaryEnsemble
    {X : ∀ N : ℕ, Ω → Matrix (Fin N) (Fin N) ℂ} (hX : ∀ N, AEMeasurable (X N) P)
    (hlaw : ∀ N, P.map (X N) = gaussianUnitaryEnsemble (Fin N)) :
    TendstoWeaklyAE P
      (fun (N : ℕ) ω ↦ ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • X N ω).realSpectralMeasure) atTop
      (semicircle 0 1) :=
  tendstoWeaklyAE_realSpectralMeasure_semicircle
    (fun N ↦ ⟨hX N, by rw [hlaw N]; exact isWigner_gaussianUnitaryEnsemble⟩)
    (by simp_rw [hlaw]; exact lindebergCondition_gaussianUnitaryEnsemble)

/-! #### Identically distributed entries -/

/-- **Wigner's semicircle law for independent identically distributed entries**, almost surely.
Let `X i j`, `i ≤ j`, be independent random variables, real or complex. Suppose that those above
the diagonal have the same law, with mean `0` and variance `1`, and that those on the diagonal
have the same law, with mean `0` and finite variance. Let `M N` be the Hermitian matrix of size
`N` with entries `X i j` for `i < j` and the real part of `X i i` on the diagonal. Then almost
surely the spectral measure of `M N / √N` converges weakly to the semicircle distribution.

Only second moments are assumed. Tao, Theorem 2.4.2, with one more hypothesis: Tao's diagonal
entries have a mean, which need not be `0`. A common mean `a` moves the eigenvalues of
`M N / √N` by `a / √N` and does not change the limit; that reduction is not done here. -/
theorem tendstoWeaklyAE_realSpectralMeasure_semicircle_of_identDistrib {X : ℕ → ℕ → Ω → 𝕜}
    (hX : ∀ i j, Measurable (X i j))
    (hind : iIndepFun (fun (p : {p : ℕ × ℕ // p.1 ≤ p.2}) ↦ X p.1.1 p.1.2) P)
    (hoff : ∀ i j, i < j → IdentDistrib (X i j) (X 0 1) P P)
    (hdiag : ∀ i, IdentDistrib (X i i) (X 0 0) P P)
    (hL2 : MemLp (X 0 1) 2 P) (hmean : ∫ ω, X 0 1 ω ∂P = 0)
    (hvar : ∫ ω, ‖X 0 1 ω‖ ^ 2 ∂P = 1)
    (hdL2 : MemLp (X 0 0) 2 P) (hdmean : ∫ ω, X 0 0 ω ∂P = 0) :
    TendstoWeaklyAE P
      (fun (N : ℕ) ω ↦ ((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • Matrix.hermitianOfUpper
        fun p : {p : Fin N × Fin N // p.1 ≤ p.2} ↦ X p.1.1 p.1.2 ω).realSpectralMeasure) atTop
      (semicircle 0 1) := by
  have hP := hind.isProbabilityMeasure
  -- every entry on or above the diagonal is square integrable and centred
  have hXL2 : ∀ i j : ℕ, i ≤ j → MemLp (X i j) 2 P := fun i j hij ↦ by
    rcases hij.lt_or_eq with h | rfl
    · exact (hoff i j h).memLp_iff.2 hL2
    · exact (hdiag i).memLp_iff.2 hdL2
  have hXmean : ∀ i j : ℕ, i ≤ j → ∫ ω, X i j ω ∂P = 0 := fun i j hij ↦ by
    rcases hij.lt_or_eq with h | rfl
    · rw [(hoff i j h).integral_eq, hmean]
    · rw [(hdiag i).integral_eq, hdmean]
  have hXvar : ∀ i j : ℕ, i < j → ∫ ω, ‖X i j ω‖ ^ 2 ∂P = 1 := fun i j hij ↦ by
    have := ((hoff i j hij).norm.comp (measurable_id.pow_const 2)).integral_eq
    simp only [Function.comp_def, id] at this
    rw [this, hvar]
  -- the laws of the entries and of the matrices
  let ν : ∀ N : ℕ, {p : Fin N × Fin N // p.1 ≤ p.2} → Measure 𝕜 := fun N p ↦
    P.map (X p.1.1 p.1.2)
  have hlaw : ∀ N : ℕ, P.map (fun ω ↦ Matrix.hermitianOfUpper
      fun p : {p : Fin N × Fin N // p.1 ≤ p.2} ↦ X p.1.1 p.1.2 ω) = hermitianEnsemble (ν N) := by
    intro N
    refine map_hermitianOfUpper_eq_hermitianEnsemble (fun p ↦ (hX _ _).aemeasurable) ?_
    let g : {p : Fin N × Fin N // p.1 ≤ p.2} → {p : ℕ × ℕ // p.1 ≤ p.2} := fun p ↦
      ⟨((p.1.1 : ℕ), (p.1.2 : ℕ)), Fin.le_def.1 p.2⟩
    have hg : Function.Injective g := by
      intro p q hpq
      have h1 := congrArg (fun r : {p : ℕ × ℕ // p.1 ≤ p.2} ↦ r.1) hpq
      simp only [g, Prod.mk.injEq] at h1
      exact Subtype.ext (Prod.ext (Fin.ext h1.1) (Fin.ext h1.2))
    exact hind.precomp hg
  have hν2 : ∀ (N : ℕ) (p : {p : Fin N × Fin N // p.1 ≤ p.2}), MemLp id 2 (ν N p) :=
    fun N p ↦ (memLp_map_measure_iff aestronglyMeasurable_id (hX _ _).aemeasurable).2
      (hXL2 _ _ (Fin.le_def.1 p.2))
  have hνmean : ∀ (N : ℕ) (p : {p : Fin N × Fin N // p.1 ≤ p.2}), ∫ x, x ∂ν N p = 0 :=
    fun N p ↦ (integral_map (μ := P) (hX _ _).aemeasurable (f := fun x : 𝕜 ↦ x)
      measurable_id.aestronglyMeasurable).trans (hXmean _ _ (Fin.le_def.1 p.2))
  have hW : ∀ N : ℕ, HasWignerLaw (fun ω ↦ Matrix.hermitianOfUpper
      fun p : {p : Fin N × Fin N // p.1 ≤ p.2} ↦ X p.1.1 p.1.2 ω) P := by
    intro N
    refine ⟨(Matrix.measurable_hermitianOfUpper.comp
      (measurable_pi_iff.2 fun p ↦ hX _ _)).aemeasurable, ?_⟩
    rw [hlaw N]
    refine ⟨_, hasVarianceProfile_hermitianEnsemble (hν2 N) (hνmean N), fun i j hij ↦ ?_⟩
    simp only [Matrix.of_apply, hij, ↓reduceIte]
    rw [integral_map (hX _ _).aemeasurable (measurable_norm.pow_const 2).aestronglyMeasurable]
    exact hXvar _ _ (by
      change ((min i j : Fin N) : ℕ) < ((max i j : Fin N) : ℕ)
      exact Fin.lt_def.1 (min_lt_max.2 hij))
  -- the Lindeberg condition
  set ρ : Measure 𝕜 := P.map (X 0 1) with hρ
  set ρc : Measure 𝕜 := ρ.map fun x ↦ conj x with hρc
  set ρd : Measure 𝕜 := (P.map (X 0 0)).map fun x ↦ (RCLike.re x : 𝕜) with hρd
  have hconj : Measurable fun x : 𝕜 ↦ conj x := RCLike.continuous_conj.measurable
  have hre : Measurable fun x : 𝕜 ↦ (RCLike.re x : 𝕜) :=
    RCLike.measurable_ofReal.comp RCLike.measurable_re
  have hρ2 : MemLp id 2 ρ :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hX _ _).aemeasurable).2 hL2
  have hρd0 : MemLp id 2 (P.map (X 0 0)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hX _ _).aemeasurable).2 hdL2
  have hρc2 : MemLp id 2 ρc :=
    (memLp_map_measure_iff aestronglyMeasurable_id hconj.aemeasurable).2
      (hρ2.congr_norm hconj.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ (RCLike.norm_conj x).symm))
  have hρd2 : MemLp id 2 ρd :=
    (memLp_map_measure_iff aestronglyMeasurable_id hre.aemeasurable).2 (hρd0.re.ofReal (K := 𝕜))
  let T : Measure 𝕜 → ℝ → ℝ := fun σ t ↦ ∫ x in {x | t ≤ ‖x‖}, ‖x‖ ^ 2 ∂σ
  have hT0 : ∀ σ t, 0 ≤ T σ t := fun σ t ↦ integral_nonneg fun x ↦ by positivity
  have hψ : Tendsto (fun t ↦ T ρ t + T ρc t + T ρd t) atTop (𝓝 0) := by
    have := ((tendsto_setIntegral_norm_sq_atTop hρ2).add
      (tendsto_setIntegral_norm_sq_atTop hρc2)).add (tendsto_setIntegral_norm_sq_atTop hρd2)
    simpa using this
  have hL : LindebergCondition fun N : ℕ ↦ P.map (fun ω ↦ Matrix.hermitianOfUpper
      fun p : {p : Fin N × Fin N // p.1 ≤ p.2} ↦ X p.1.1 p.1.2 ω) := by
    refine lindebergCondition_of_forall_setIntegral_le hψ (fun N i j ↦
      let ⟨_, hS, _⟩ := (hW N).isWigner_map
      (hS.memLp i j).integrable_norm_pow (by norm_num)) fun N i j t ↦ ?_
    rw [hlaw N]
    have hset : MeasurableSet {x : 𝕜 | t ≤ ‖x‖} :=
      measurableSet_le measurable_const measurable_norm
    have hentry : ∫ A in {A : Matrix (Fin N) (Fin N) 𝕜 | t ≤ ‖A i j‖}, ‖A i j‖ ^ 2
        ∂hermitianEnsemble (ν N) = T ((hermitianEnsemble (ν N)).map fun A ↦ A i j) t :=
      (setIntegral_map hset (measurable_norm.pow_const 2).aestronglyMeasurable
        Matrix.measurable_apply.aemeasurable).symm
    rw [hentry]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [hermitianEnsemble_map_apply_of_lt h]
      have : ν N ⟨(i, j), h.le⟩ = ρ := (hoff _ _ (Fin.lt_def.1 h)).map_eq
      rw [this]
      linarith [hT0 ρc t, hT0 ρd t]
    · rw [hermitianEnsemble_map_apply_self]
      have : ν N ⟨(i, i), le_rfl⟩ = P.map (X 0 0) := (hdiag _).map_eq
      rw [this]
      linarith [hT0 ρ t, hT0 ρc t]
    · rw [hermitianEnsemble_map_apply_of_gt h]
      have : ν N ⟨(j, i), h.le⟩ = ρ := (hoff _ _ (Fin.lt_def.1 h)).map_eq
      rw [this]
      linarith [hT0 ρ t, hT0 ρd t]
  exact tendstoWeaklyAE_realSpectralMeasure_semicircle hW hL

/-- **Wigner's semicircle law for independent identically distributed entries**, almost surely,
with hypotheses only on what the matrix reads. The matrix `Matrix.hermitianOfUpper` reads the
entries `X i j` with `i < j` and the real parts of the entries `X i i`, and every hypothesis is
about those: measurability, independence of the family made of the entries above the diagonal
and of the real parts of the diagonal entries, and the conditions on the laws. Nothing is asked
of the entries below the diagonal or of the imaginary parts of the diagonal entries, not even
measurability.

For example, let the entries above the diagonal be independent signs and let every diagonal
entry be `i Z`, for one sign `Z` independent of the others. The matrices are those with zero
diagonal. The diagonal entries are not independent of each other, so
`tendstoWeaklyAE_realSpectralMeasure_semicircle_of_identDistrib` does not apply, and this
theorem does. -/
theorem tendstoWeaklyAE_realSpectralMeasure_semicircle_of_identDistrib_upper
    {X : ℕ → ℕ → Ω → 𝕜}
    (hX : ∀ i j, i < j → Measurable (X i j))
    (hXd : ∀ i, Measurable fun ω ↦ RCLike.re (X i i ω))
    (hind : iIndepFun (fun (p : {p : ℕ × ℕ // p.1 ≤ p.2}) ω ↦
      if p.1.1 < p.1.2 then X p.1.1 p.1.2 ω else (RCLike.re (X p.1.1 p.1.2 ω) : 𝕜)) P)
    (hoff : ∀ i j, i < j → IdentDistrib (X i j) (X 0 1) P P)
    (hdiag : ∀ i, IdentDistrib (fun ω ↦ RCLike.re (X i i ω)) (fun ω ↦ RCLike.re (X 0 0 ω)) P P)
    (hL2 : MemLp (X 0 1) 2 P) (hmean : ∫ ω, X 0 1 ω ∂P = 0)
    (hvar : ∫ ω, ‖X 0 1 ω‖ ^ 2 ∂P = 1)
    (hdL2 : MemLp (fun ω ↦ RCLike.re (X 0 0 ω)) 2 P)
    (hdmean : ∫ ω, RCLike.re (X 0 0 ω) ∂P = 0) :
    TendstoWeaklyAE P
      (fun (N : ℕ) ω ↦ ((((√(N : ℝ))⁻¹ : ℝ) : 𝕜) • Matrix.hermitianOfUpper
        fun p : {p : Fin N × Fin N // p.1 ≤ p.2} ↦ X p.1.1 p.1.2 ω).realSpectralMeasure) atTop
      (semicircle 0 1) := by
  -- the array with the unused entries replaced by `0` and the diagonal by its real part
  let Y : ℕ → ℕ → Ω → 𝕜 := fun i j ω ↦
    if i < j then X i j ω else if i = j then (RCLike.re (X i j ω) : 𝕜) else 0
  have hYlt : ∀ i j, i < j → Y i j = X i j := fun i j h ↦ by
    funext ω
    simp [Y, h]
  have hYdiag : ∀ i, Y i i = fun ω ↦ (RCLike.re (X i i ω) : 𝕜) := fun i ↦ by
    funext ω
    simp [Y]
  have hY : ∀ i j, Measurable (Y i j) := fun i j ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · rw [hYlt i j h]
      exact hX i j h
    · rw [hYdiag]
      exact RCLike.measurable_ofReal.comp (hXd i)
    · have : Y i j = fun _ ↦ 0 := by
        funext ω
        simp [Y, h.not_gt, h.ne']
      rw [this]
      exact measurable_const
  have hYind : iIndepFun (fun (p : {p : ℕ × ℕ // p.1 ≤ p.2}) ↦ Y p.1.1 p.1.2) P := by
    convert hind using 1
    funext p ω
    rcases p.2.lt_or_eq with h | h
    · simp [Y, h]
    · simp [Y, h]
  have h := tendstoWeaklyAE_realSpectralMeasure_semicircle_of_identDistrib (X := Y) hY hYind
    (fun i j hij ↦ by rw [hYlt i j hij, hYlt 0 1 zero_lt_one]; exact hoff i j hij)
    (fun i ↦ by
      rw [hYdiag, hYdiag]
      exact (hdiag i).comp RCLike.measurable_ofReal)
    (by rw [hYlt 0 1 zero_lt_one]; exact hL2) (by rw [hYlt 0 1 zero_lt_one]; exact hmean)
    (by rw [hYlt 0 1 zero_lt_one]; exact hvar)
    (by rw [hYdiag]; exact hdL2.ofReal)
    (by rw [hYdiag, integral_ofReal, hdmean, RCLike.ofReal_zero])
  have hmat : ∀ (N : ℕ) (ω : Ω),
      (Matrix.hermitianOfUpper fun p : {p : Fin N × Fin N // p.1 ≤ p.2} ↦ Y p.1.1 p.1.2 ω) =
        Matrix.hermitianOfUpper fun p : {p : Fin N × Fin N // p.1 ≤ p.2} ↦ X p.1.1 p.1.2 ω := by
    intro N ω
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [Matrix.hermitianOfUpper_apply_of_lt _ hij, Matrix.hermitianOfUpper_apply_of_lt _ hij,
        hYlt _ _ (Fin.lt_def.1 hij)]
    · rw [Matrix.hermitianOfUpper_apply_self, Matrix.hermitianOfUpper_apply_self, hYdiag]
      simp
    · rw [Matrix.hermitianOfUpper_apply_of_gt _ hij, Matrix.hermitianOfUpper_apply_of_gt _ hij,
        hYlt _ _ (Fin.lt_def.1 hij)]
  simpa only [hmat] using h

end RandomMatrices

end ProbabilityTheory
