/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.LocalLaw.Delocalization
public import Dyson.MeasureTheory.Measure.Quantile
public import Dyson.LinearAlgebra.Matrix.OrderedEigenvalues

/-!
# The density of eigenvalues on the optimal scale, and rigidity

The averaged local semicircle law controls the number of eigenvalues of a Wigner matrix in every
interval, with an error of order `1` in a count of order `N`: this is the optimal scale. With a
bound on the extreme eigenvalues, it gives the location of each eigenvalue, which is rigidity.
This file states the two results as consequences of the local law, and for the two classes of
matrices of `Dyson.LocalLaw.Semicircle`. The analytic steps are stated and not proved; the
deductions between the statements are proved.

## Main definitions

* `ProbabilityTheory.HasOptimalDensity μ`: with high probability, for all intervals `I` at once,
  the proportion of eigenvalues of `A / √N` in `I` is within `N ^ (-1 + ε)` of the mass that the
  semicircle distribution gives to `I`.
* `ProbabilityTheory.HasNoOutliers μ`: with high probability, `A / √N` has no eigenvalue farther
  than `N ^ (-2/3 + ε)` from `[-2, 2]`.
* `ProbabilityTheory.HasRigidity μ`: the `j`-th smallest eigenvalue of `A / √N` is within
  `N ^ (-2/3) * (min j (N + 1 - j)) ^ (-1/3)` of its classical location, in the sense of
  stochastic domination.

## Main statements

* `ProbabilityTheory.hasOptimalDensity_of_hasAveragedLocalLaw`: the averaged local law and a
  bound on the spectrum imply the density of eigenvalues on the optimal scale. Stated.
* `ProbabilityTheory.HasRigidity.of_hasOptimalDensity`: the density on the optimal scale and the
  absence of outliers imply rigidity. Stated.
* `ProbabilityTheory.hasOptimalDensity_of_isSubexponentialWigner`,
  `ProbabilityTheory.hasRigidity_of_isSubexponentialWigner`: the two results for Wigner matrices
  with subexponential tails. Deduced from the statements above.
* `ProbabilityTheory.eigenvalue_rigidity`: rigidity for generalized Wigner matrices with bounded
  moments. Stated.

## Main results

* `ProbabilityTheory.HasOptimalDensity.stochasticallyDominated`: the density on the optimal
  scale gives `|μ_sc I - μ_N I| ≺ 1 / N` for each interval `I`, uniformly in `I`. Proved.
* `ProbabilityTheory.HasNoOutliers.hasSpectralBound`: the absence of outliers gives the bound
  `2 + ε` on the spectrum. Proved.

## Conventions

An interval is a set of real numbers that is order connected, `Set.OrdConnected`: open, closed
or half-open, bounded or not, empty or a single point.

In `HasOptimalDensity` the estimate holds for all intervals simultaneously. This matters for
intervals with random endpoints. Benaych-Georges and Knowles make the simultaneous bound
explicit at the end of the proof of Theorem 2.8. Bourgade's Theorem 7.3 gives the bound for
each deterministic interval with uniform constants, as in
`HasOptimalDensity.stochasticallyDominated`. Erdős–Yau, Corollary 11.4, controls the supremum
over half lines `(-∞, E]` for `|E| ≤ 10`.

Bourgade and Erdős–Yau use a spectral bound in the passage from the averaged local law to
optimal density. `hasOptimalDensity_of_hasAveragedLocalLaw` retains this hypothesis to confine
the empirical spectrum to a fixed interval with high probability. Benaych-Georges and Knowles
end their proof in Section 8 by bounding the mass off `[-2, 2]` by the discrepancy on
`[-2, 2]` itself.

The eigenvalues are named through the quantile function of the spectral measure:
`quantile μ_A (j / N)` is the `j`-th smallest eigenvalue
(`Matrix.IsHermitian.quantile_realSpectralMeasure`). This avoids carrying a proof that the random
matrix is Hermitian inside the statement. The classical location of the `j`-th smallest
eigenvalue is `quantile μ_sc (j / N)`, as in Erdős–Yau (11.31). Bourgade's Definition 8.1 uses
`(j - 1/2) / N` instead. Benaych-Georges and Knowles, (2.18), use the same midpoint convention
in decreasing order. The shift is within the rigidity scale.

## Unproved statements

The following are stated here and their proofs are `sorry`:
* `ProbabilityTheory.hasOptimalDensity_of_hasAveragedLocalLaw`
* `ProbabilityTheory.HasRigidity.of_hasOptimalDensity`
* `ProbabilityTheory.hasNoOutliers_of_isSubexponentialWigner`
* `ProbabilityTheory.eigenvalue_rigidity`

## References

* Bourgade, *The local semicircle law* (January 2026), Theorem 7.3 for density, Section 8.2
  for the spectral edge and Theorem 8.2 for rigidity.
* Benaych-Georges, Knowles, *Lectures on the local semicircle law for Wigner matrices*,
  Theorems 2.8 and 2.9 for density and rigidity, Proposition 9.1 for the spectral norm.
* Erdős, Yau, *A dynamical approach to random matrix theory*, Corollary 11.4 and Theorem 11.5.
  Equation (11.32) bounds the probability that some label fails. A union bound over the `N`
  labels gives the same formulation from stochastic domination uniform in the label.
-/

@[expose] public section

open MeasureTheory Filter Topology Matrix

namespace ProbabilityTheory

/-! ### Definitions -/

/-- **The density of eigenvalues on the optimal scale**: for all `ε > 0` and `D > 0`, for large
`N`, with probability at least `1 - N ^ (-D)`, every interval `I` satisfies
`|μ_sc I - μ_N I| ≤ N ^ (-1 + ε)`, where `μ_N` is the spectral measure of `A / √N` and `μ_sc` is
the semicircle distribution.

Hermitian matrices are part of the definition. `μ_N` is `Matrix.realSpectralMeasure`, which for
a matrix that is not Hermitian is the distribution of the real parts of the eigenvalues: without
the first clause the law of the diagonal matrix with entries `√N (γ j + i N)`, `γ j` the classical
locations, would satisfy the predicate, with eigenvalues nowhere near the real line.

Probability measures are part of the definition as well. The last clause bounds the mass of a
set of matrices, which is a probability only for a probability measure: the measures
`exp (-N) • dirac 0` satisfy it, their total mass being below every power of `N`, while the law
`dirac 0` of the zero matrix does not (`not_hasOptimalDensity_dirac_zero`). -/
def HasOptimalDensity (μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℂ)) : Prop :=
  (∀ N, IsProbabilityMeasure (μ N)) ∧ (∀ N, ∀ᵐ A ∂μ N, A.IsHermitian) ∧
    ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∀ᶠ N : ℕ in atTop,
      μ N {A | ∃ I : Set ℝ, I.OrdConnected ∧ (N : ℝ) ^ (-1 + ε) <
        |(semicircle 0 1).real I - ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).realSpectralMeasure.real I|} ≤
        ENNReal.ofReal ((N : ℝ) ^ (-D))

/-- **The absence of outliers**: for all `ε > 0` and `D > 0`, for large `N`, with probability at
least `1 - N ^ (-D)` the matrix `A / √N` has no eigenvalue larger than
`2 + N ^ (-2/3 + ε)` in absolute value.

This bounds the spectrum from outside only: it does not say that there are eigenvalues near
`±2`. The eigenvalues are complex numbers, so the bound is on the spectral radius of any matrix,
Hermitian or not. The laws are probability measures, by the first clause, for the reason given
at `HasOptimalDensity`. -/
def HasNoOutliers (μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℂ)) : Prop :=
  (∀ N, IsProbabilityMeasure (μ N)) ∧ ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∀ᶠ N : ℕ in atTop,
    μ N {A | ∃ (x : ℂ) (u : Fin N → ℂ), u ≠ 0 ∧
      ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A) *ᵥ u = x • u ∧
      2 + (N : ℝ) ^ (-(2 / 3) + ε) < ‖x‖} ≤ ENNReal.ofReal ((N : ℝ) ^ (-D))

/-- **Rigidity of eigenvalues**: the `j`-th smallest eigenvalue `λ j` of `A / √N` and its
classical location `γ j`, the quantile of the semicircle distribution at `j / N`, satisfy

`|λ j - γ j| ≺ N ^ (-2/3) * (min j (N + 1 - j)) ^ (-1/3)`

uniformly in `j`. Below, `j = k + 1` with `k : Fin N`.

Hermitian matrices are part of the definition, for the same reason as in `HasOptimalDensity`:
`λ j` is a quantile of `Matrix.realSpectralMeasure`, which is the distribution of the eigenvalues
only for a Hermitian matrix. Probability measures are part of the definition too, for the
reason given there. -/
def HasRigidity (μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℂ)) : Prop :=
  (∀ N, IsProbabilityMeasure (μ N)) ∧ (∀ N, ∀ᵐ A ∂μ N, A.IsHermitian) ∧
    StochasticallyDominated μ
    (fun (N : ℕ) (k : Fin N) (A : Matrix (Fin N) (Fin N) ℂ) ↦
      |((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).realSpectralMeasure.quantile ((k + 1 : ℝ) / N) -
        (semicircle 0 1).quantile ((k + 1 : ℝ) / N)|)
    (fun (N : ℕ) (k : Fin N) _ ↦
      (N : ℝ) ^ (-(2 / 3) : ℝ) * (min (k + 1 : ℝ) (N - k)) ^ (-(1 / 3) : ℝ))

variable {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℂ)}

/-- Convergence in probability to the classical locations, uniformly over deterministic
bulk labels. There is no rate and the exceptional set may depend on the label. -/
def HasBulkEigenvalueConvergence (μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℂ)) : Prop :=
  (∀ N, IsProbabilityMeasure (μ N)) ∧ (∀ N, ∀ᵐ A ∂μ N, A.IsHermitian) ∧
    ∀ α : ℝ, 0 < α → ∀ η : ℝ, 0 < η → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ N : ℕ in atTop, ∀ j : Fin N, α * N ≤ j.val → (j.val : ℝ) ≤ (1 - α) * N →
        μ N {A | η < |A.orderedEigenvalues j / √N -
          (semicircle 0 1).quantile ((j.val + 1 : ℝ) / N)|} ≤ ENNReal.ofReal δ

/-- Normalizing a Hermitian matrix divides each ordered eigenvalue by the same factor. -/
theorem _root_.Matrix.IsHermitian.orderedEigenvalues_normalize {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (k : Fin N) :
    ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).orderedEigenvalues k = A.orderedEigenvalues k / √N := by
  have hm : Monotone ((fun x : ℝ ↦ (√(N : ℝ))⁻¹ * x) ∘ A.orderedEigenvalues) :=
    fun _ _ h ↦ mul_le_mul_of_nonneg_left (hA.monotone_orderedEigenvalues h) (by positivity)
  change ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).realSpectralMeasure.quantile
    ((k.val + 1 : ℝ) / N) = _
  have hs : ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).realSpectralMeasure =
      A.realSpectralMeasure.map ((√(N : ℝ))⁻¹ * ·) :=
    hA.realSpectralMeasure_smul (√(N : ℝ))⁻¹
  rw [hs, ← hA.empirical_orderedEigenvalues,
    Measure.empirical_map _ (g := fun x : ℝ ↦ (√(N : ℝ))⁻¹ * x) (by fun_prop),
    Measure.quantile_empirical_of_monotone hm]
  simp [div_eq_mul_inv, mul_comm]

/-- Rigidity gives bulk eigenvalue convergence even if one drops the label-dependent
improvement in the rigidity estimate. -/
theorem HasRigidity.hasBulkEigenvalueConvergence (h : HasRigidity μ) :
    HasBulkEigenvalueConvergence μ := by
  refine ⟨h.1, h.2.1, fun _ _ η hη δ hδ ↦ ?_⟩
  have ht : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.2.2 (1 / 3) (by norm_num) (1 / 3) (by norm_num),
    ht.eventually (eventually_le_nhds hη), ht.eventually (eventually_le_nhds hδ),
    eventually_gt_atTop 0] with N hN hηN hδN hp j _ _
  refine (measure_mono_ae ?_).trans ((hN j).trans (ENNReal.ofReal_le_ofReal hδN))
  have hp' : (0 : ℝ) < N := by exact_mod_cast hp
  have hj : (j.val : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
  have hc : (min (j.val + 1 : ℝ) (N - j.val)) ^ (-(1 / 3) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_min (by simp) (by linarith)) (by norm_num)
  filter_upwards [h.2.1 N] with A hA
  intro hbad
  change η < |A.orderedEigenvalues j / √N - _| at hbad
  rw [← hA.orderedEigenvalues_normalize] at hbad
  refine lt_of_le_of_lt (le_trans ?_ hηN) hbad
  rw [← mul_assoc, ← Real.rpow_add hp', show (1 / 3 : ℝ) + -(2 / 3) = -(1 / 3) by norm_num]
  exact mul_le_of_le_one_right (by positivity) hc

/-- The laws in `HasOptimalDensity` are carried by Hermitian matrices. -/
theorem HasOptimalDensity.isHermitian (h : HasOptimalDensity μ) (N : ℕ) :
    ∀ᵐ A ∂μ N, A.IsHermitian :=
  h.2.1 N

/-- The laws in `HasRigidity` are carried by Hermitian matrices. -/
theorem HasRigidity.isHermitian (h : HasRigidity μ) (N : ℕ) : ∀ᵐ A ∂μ N, A.IsHermitian :=
  h.2.1 N

/-- The laws in `HasOptimalDensity` are probability measures. -/
theorem HasOptimalDensity.isProbabilityMeasure (h : HasOptimalDensity μ) (N : ℕ) :
    IsProbabilityMeasure (μ N) :=
  h.1 N

/-- The laws in `HasNoOutliers` are probability measures. -/
theorem HasNoOutliers.isProbabilityMeasure (h : HasNoOutliers μ) (N : ℕ) :
    IsProbabilityMeasure (μ N) :=
  h.1 N

/-- The laws in `HasRigidity` are probability measures. -/
theorem HasRigidity.isProbabilityMeasure (h : HasRigidity μ) (N : ℕ) :
    IsProbabilityMeasure (μ N) :=
  h.1 N

/-! ### The density of eigenvalues -/

/-- The density of eigenvalues on the optimal scale, for each interval: `|μ_sc I - μ_N I| ≺ 1 / N`
uniformly in the interval `I`. Bourgade, chapter draft, Theorem 7.3 as stated there. -/
theorem HasOptimalDensity.stochasticallyDominated (h : HasOptimalDensity μ) :
    StochasticallyDominated μ
      (fun (N : ℕ) (I : {I : Set ℝ // I.OrdConnected}) (A : Matrix (Fin N) (Fin N) ℂ) ↦
        |(semicircle 0 1).real I -
          ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).realSpectralMeasure.real I|)
      (fun (N : ℕ) _ _ ↦ (N : ℝ)⁻¹) := by
  intro ε hε D hD
  filter_upwards [h.2.2 ε hε D hD, eventually_gt_atTop 0] with N hN hN0 I
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hpow : (N : ℝ) ^ (-1 + ε) = (N : ℝ) ^ ε * (N : ℝ)⁻¹ := by
    rw [add_comm, Real.rpow_add hN0', Real.rpow_neg_one]
  refine (measure_mono ?_).trans hN
  intro A hA
  refine ⟨I.1, I.2, ?_⟩
  rw [hpow]
  exact hA

open Set in
/-- Uniform bounds for deterministic half lines give simultaneous control of all intervals.
The threshold in the size must be uniform in the energy, since the grid varies with the size. -/
theorem hasOptimalDensity_of_forall_Iic
    (hμ : ∀ N, IsProbabilityMeasure (μ N)) (hH : ∀ N, ∀ᵐ A ∂μ N, A.IsHermitian)
    (h : ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∀ᶠ N : ℕ in atTop, ∀ x : ℝ,
      μ N {A | (N : ℝ) ^ (-1 + ε) < |(semicircle 0 1).real (Iic x) -
        ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).realSpectralMeasure.real (Iic x)|} ≤
        ENNReal.ofReal ((N : ℝ) ^ (-D))) :
    HasOptimalDensity μ := by
  refine ⟨hμ, hH, fun ε hε D hD ↦ ?_⟩
  let q (N : ℕ) (j : Fin N) := (semicircle 0 1).quantile ((j : ℝ) / N)
  have grid : StochasticallyDominated μ
      (fun (N : ℕ) (j : Fin N) A ↦ |(semicircle 0 1).real (Iic (q N j)) -
        ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).realSpectralMeasure.real (Iic (q N j))|)
      (fun (N : ℕ) _ _ ↦ (N : ℝ)⁻¹) := by
    intro e he d hd
    filter_upwards [h e he d hd, eventually_gt_atTop 0] with N hN hp j
    have hp' : (0 : ℝ) < N := by exact_mod_cast hp
    have hh := hN (q N j)
    rwa [add_comm (-1 : ℝ), Real.rpow_add hp', Real.rpow_neg_one] at hh
  have ht : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ε / 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [grid.measure_exists_lt_le (k := 1) (by simp) (half_pos hε) hD,
    ht.eventually (eventually_ge_atTop 4), eventually_gt_atTop 0] with N hg h4 hp
  have hp' : (0 : ℝ) < N := by exact_mod_cast hp
  have : NeZero N := ⟨hp.ne'⟩
  refine le_trans (measure_mono_ae ?_) hg
  filter_upwards [hH N] with A hA
  rintro ⟨I, hI, hbad⟩
  by_contra hg'
  have := (hA.smul_ofReal (√(N : ℝ))⁻¹).isProbabilityMeasure_realSpectralMeasure
  have hb : ∀ x, |(semicircle 0 1).real (Iic x) -
      ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).realSpectralMeasure.real (Iic x)| ≤
      (N : ℝ) ^ (ε / 2) * (N : ℝ)⁻¹ + 1 / N :=
    Measure.abs_real_Iic_sub_le_of_quantile_grid (semicircle_apply_singleton 0 one_ne_zero)
      hp (by positivity) fun j _ hj ↦ le_of_not_gt fun hgt ↦ hg' ⟨⟨j, hj⟩, hgt⟩
  refine hbad.not_ge ((Measure.abs_real_sub_le_of_ordConnected hb hI).trans ?_)
  rw [add_comm (-1 : ℝ), Real.rpow_add hp', Real.rpow_neg_one, one_div]
  have heq : (N : ℝ) ^ ε = (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add hp', add_halves]
  rw [heq, ← add_one_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

/-- **The averaged local semicircle law and a bound on the spectrum imply the density of
eigenvalues on the optimal scale.** Suppose that the laws `μ N` are carried by Hermitian matrices,
that the Stieltjes transform of the spectral measure of `A / √N` is within `1 / (N η)` of that of
the semicircle distribution on every spectral domain, and that with high probability `A / √N`
has no eigenvalue larger than `K` in absolute value. Then with high probability the two measures
differ by at most `N ^ (-1 + ε)` on every interval.

For Wigner matrices compare Bourgade, Theorem 7.3 and Lemma 6.1. For generalized Wigner
matrices Erdős–Yau derive half-line estimates in Lemma 11.3 and Corollary 11.4, using
Corollary 11.1 for the spectral bound. Here the implication is stated for general laws. -/
theorem hasOptimalDensity_of_hasAveragedLocalLaw
    (hLL : ∀ τ : ℝ, 0 < τ → HasAveragedLocalLaw μ τ) {K : ℝ} (hB : HasSpectralBound μ K)
    (hH : ∀ N, ∀ᵐ A ∂μ N, A.IsHermitian) : HasOptimalDensity μ := by
  sorry

/-! ### The extreme eigenvalues -/

/-- The absence of outliers gives the bound `2 + ε` on the spectrum, for every `ε > 0`. -/
theorem HasNoOutliers.hasSpectralBound (h : HasNoOutliers μ) {ε : ℝ} (hε : 0 < ε) :
    HasSpectralBound μ (2 + ε) := by
  refine ⟨h.1, fun D hD ↦ ?_⟩
  have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.2 (1 / 3) (by norm_num) D hD, hlim.eventually (eventually_le_nhds hε)]
    with N hN hNε
  refine (measure_mono ?_).trans hN
  rintro A ⟨x, u, hu0, hu, hx⟩
  refine ⟨x, u, hu0, hu, lt_of_le_of_lt ?_ hx⟩
  have he : (-(2 / 3) + 1 / 3 : ℝ) = -(1 / 3) := by norm_num
  rw [he]
  linarith

/-! ### Rigidity -/

/-- **The density of eigenvalues on the optimal scale and the absence of outliers imply
rigidity.** Compare the argument for Wigner matrices in Bourgade, Section 8.3. -/
theorem HasRigidity.of_hasOptimalDensity (hd : HasOptimalDensity μ) (ho : HasNoOutliers μ) :
    HasRigidity μ := by
  sorry

/-! ### Wigner matrices with subexponential tails -/

section Subexponential

variable {C₀ c : ℝ}

/-- **The density of eigenvalues of a Wigner matrix with subexponential tails**, on the optimal
scale. See Benaych-Georges and Knowles, Theorem 2.8 and the end of its proof in Section 8.

The deduction is complete given the averaged local law for these matrices, the bound on their
spectrum and the implication `hasOptimalDensity_of_hasAveragedLocalLaw`, none of which is proved
yet. -/
theorem hasOptimalDensity_of_isSubexponentialWigner (hC₀ : 0 < C₀) (hc : 0 < c)
    (hμ : ∀ N, IsSubexponentialWigner C₀ c (μ N)) : HasOptimalDensity μ :=
  hasOptimalDensity_of_hasAveragedLocalLaw
    (fun _ hτ ↦ hasAveragedLocalLaw_of_isSubexponentialWigner hc hμ hτ)
    (hasSpectralBound_of_isSubexponentialWigner hC₀ hc hμ one_pos) fun N ↦
    let ⟨_, hS, _⟩ := (hμ N).isWigner
    hS.isHermitian

/-- **A Wigner matrix with subexponential tails has no outliers**: it has no eigenvalue beyond
`±(2 + N ^ (-2/3 + ε))`. That the extreme eigenvalues are also at least `2 - N ^ (-2/3 + ε)` in
absolute value is part of rigidity. See Benaych-Georges and Knowles, Proposition 9.1.
Compare Bourgade's chapter draft, Section 8.2, for the upper edge. -/
theorem hasNoOutliers_of_isSubexponentialWigner (hC₀ : 0 < C₀) (hc : 0 < c)
    (hμ : ∀ N, IsSubexponentialWigner C₀ c (μ N)) : HasNoOutliers μ := by
  sorry

/-- **Rigidity of the eigenvalues of a Wigner matrix with subexponential tails.**
Compare Benaych-Georges and Knowles, Theorem 2.9, with the midpoint convention (2.18).

The deduction is complete given the density of eigenvalues, the absence of outliers and the
implication `HasRigidity.of_hasOptimalDensity`, none of which is proved yet. -/
theorem hasRigidity_of_isSubexponentialWigner (hC₀ : 0 < C₀) (hc : 0 < c)
    (hμ : ∀ N, IsSubexponentialWigner C₀ c (μ N)) : HasRigidity μ :=
  .of_hasOptimalDensity (hasOptimalDensity_of_isSubexponentialWigner hC₀ hc hμ)
    (hasNoOutliers_of_isSubexponentialWigner hC₀ hc hμ)

end Subexponential

/-! ### Generalized Wigner matrices -/

/-- **Rigidity of eigenvalues** for generalized Wigner matrices with bounded moments.
See Erdős–Yau, Theorem 11.5, and Benaych-Georges and Knowles, Theorem 2.9 and Section 12.2. -/
theorem eigenvalue_rigidity {c C : ℝ} {M : ℕ → ℝ} (hc : 0 < c)
    (hμ : ∀ N, IsGeneralizedWigner c C (μ N)) (hM : ∀ N, HasMomentBounds M (μ N)) :
    HasRigidity μ := by
  sorry

end ProbabilityTheory
