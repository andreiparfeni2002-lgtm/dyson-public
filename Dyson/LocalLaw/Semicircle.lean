/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.GlobalLaw.Semicircle
public import Dyson.LinearAlgebra.Matrix.EigenvaluePerturbation
public import Dyson.LocalLaw.StochasticDomination
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Gamma

/-!
# The local semicircle law

The local semicircle law says that the resolvent `G (z) = (A / √N - z)⁻¹` of a Wigner matrix `A`
of size `N` is close to `m (z) • 1`, with `m` the Stieltjes transform of the semicircle
distribution, for `z = E + i η` down to `η` just above `1 / N`, the spacing of the eigenvalues.

This file defines what it means for a sequence of laws of random matrices to *satisfy* the local
law, as two predicates, and states that two classes of Wigner matrices satisfy it. The predicates
are the hypotheses from which the consequences of the local law are derived in
`Dyson/LocalLaw/Delocalization.lean` and `Dyson/LocalLaw/Rigidity.lean`.

## Main definitions

* `ProbabilityTheory.HasMomentBounds M μ`: every moment of every entry is bounded, the `p`-th by
  `M p`.
* `ProbabilityTheory.HasSubexponentialTails c μ`: every entry `a` satisfies
  `ℙ (|a| > x) ≤ c⁻¹ * exp (-x ^ c)`.
* `ProbabilityTheory.IsSubexponentialWigner C₀ c μ`: a Wigner matrix with diagonal variance `C₀`
  and subexponential tails. For real symmetric matrices, and with `C₀ > 0` and `c > 0`, this
  is the Wigner matrix of Bourgade's chapter, Definition 2.1, whose conditions 3 and 4 ask for
  positive constants. The structure does not ask for them: the matrix of signs with zero
  diagonal satisfies it with `C₀ = 0` and `c = 1 / 3` and is not in the class of the chapter.
  For complex Hermitian matrices it is a larger class in another way too, see below.
* `ProbabilityTheory.spectralDomain τ N`: the set of spectral parameters `z = E + i η` with
  `|E| ≤ τ⁻¹` and `N ^ (-1 + τ) ≤ η ≤ τ⁻¹`.
* `ProbabilityTheory.greenFunctionError N z i j A`: the distance `|G i j (z) - δ i j * m (z)|`.
* `ProbabilityTheory.localLawControl N z`: the error `√(im (m z) / (N η)) + 1 / (N η)`.
* `ProbabilityTheory.HasEntrywiseLocalLaw μ τ`, `ProbabilityTheory.HasAveragedLocalLaw μ τ`: the
  entrywise and the averaged local law hold for the laws `μ N` on the spectral domain.

## Main statements

* `ProbabilityTheory.localSemicircleLaw_entrywise`, `ProbabilityTheory.localSemicircleLaw_averaged`:
  generalized Wigner matrices with bounded moments satisfy the local law.
* `ProbabilityTheory.hasEntrywiseLocalLaw_of_isWigner`,
  `ProbabilityTheory.hasAveragedLocalLaw_of_isWigner`: so do Wigner matrices with bounded
  moments, whatever the variances on their diagonal. This is the class of Benaych-Georges and
  Knowles.

## Main results

* `ProbabilityTheory.HasSubexponentialTails.hasMomentBounds`: subexponential tails give bounds
  on all moments, depending on the constant of the tails only.
* `ProbabilityTheory.hasEntrywiseLocalLaw_of_isSubexponentialWigner`,
  `ProbabilityTheory.hasAveragedLocalLaw_of_isSubexponentialWigner`: Wigner matrices with
  subexponential tails satisfy the local law, given the two statements for Wigner matrices
  with bounded moments.
* `ProbabilityTheory.hasEntrywiseLocalLaw_of_one_lt`,
  `ProbabilityTheory.hasAveragedLocalLaw_of_one_lt`: for `τ > 1` the spectral domain is empty
  and every sequence of probability laws satisfies both local laws. For `0 < τ ≤ 1` the zero
  matrix satisfies neither (`Dyson/Examples/KnownAnswers.lean`).

## Conventions

The matrices have entries of variance of order `1` and are divided by `√N` in the statements, as
everywhere in this library. The `H` of the references is `A / √N`, and conditions on `√N * H i j`
there are conditions on `A i j` here, with no power of `N`.

The statements are for laws on complex matrices. A real symmetric random matrix is covered as a
law on complex matrices carried by the real symmetric ones.

"With high probability" is stochastic domination, uniform in the spectral parameter and in the
indices. Uniform means that the probability bound holds for each `z` with a threshold in `N`
that does not depend on `z`; it does not by itself say that the bound holds for all `z` at once.

## The form of the statement, and its sources

The local law uses the rectangle `spectralDomain τ N` of Benaych-Georges and Knowles, (2.13),
with entrywise error `√(im (m z) / (N η)) + 1 / (N η)` and averaged error `1 / (N η)`.

Erdős–Yau, Theorem 6.7, gives (6.31) and (6.32) for `|E| ≤ 10` and `η` between a cutoff and
`10`. For generalized Wigner matrices their parameter `M` is comparable to `N`, and (6.29)
bounds the cutoff by `C N ^ (-1 + 2 γ)` for arbitrarily small `γ > 0`. Their moment condition
(6.2) normalizes by the standard deviation, equivalent here to `HasMomentBounds` because
the unscaled variances lie in `[c, C]` with `c > 0`. The rectangle in their isotropic law
(Theorem 6.8) agrees with ours and extends beyond `10` when `τ < 1 / 10`.

For the full rectangle the sources give the following results.

* Applying Theorem 6.8 to coordinate vectors gives the entrywise estimate. The theorem
  concerns fixed unit vectors and is stated without proof.
* For the averaged estimate on that rectangle, see Benaych-Georges and Knowles, (2.14),
  with the extension in Section 12.2 for generalized Wigner matrices.
* **For Wigner matrices**, Theorem 2.6 of Benaych-Georges and Knowles gives both estimates
  on the full rectangle. See (2.14) for the average and (2.15) with (2.16) for the entries.
  Their Definition 2.2 requires independent, centred entries on and above the diagonal,
  with `𝔼 |H i j| ^ 2 = N⁻¹ (1 + O (δ i j))` and all moments of `√N H i j` uniformly bounded.
  The real and imaginary parts need not be independent. The diagonal may have its own
  variance. This is `IsWigner` with `HasMomentBounds` here, the hypotheses of
  `hasEntrywiseLocalLaw_of_isWigner` and `hasAveragedLocalLaw_of_isWigner`. For `c > 0`,
  `IsSubexponentialWigner C₀ c` has these bounds by `HasSubexponentialTails.hasMomentBounds`.
  The moment bounds also hold for matrices of independent signs with zero diagonal. Their zero
  diagonal variance rules out both the generalized Wigner hypothesis with a positive lower
  bound and `IsSubexponentialWigner C₀ c` with `C₀ > 0`.
* **For generalized Wigner matrices**, Section 12.2 of Benaych-Georges and Knowles extends
  the results of the notes to variance matrices `S` with row sums `1` and `N S i j` bounded
  above and away from zero. Their hypothesis (iii′) bounds all moments of
  `H i j / √(S i j)` uniformly. In Dyson's normalization this is `A i j / √(N S i j)`,
  where `A = √N H`. Thus the lower bound `c ≤ N S i j` and the moment bound `M p` for
  `A i j` give the required bound `M p / (√c) ^ p`.
  The notes explain how to adapt the proof of Theorem 2.6 and refer to the original
  papers for details.

Nothing derived in this library uses spectral parameters beyond `10`: delocalization on
`[-K, K]` uses energies up to `K` and heights `N ^ (-1 + τ)`, and `K = 3` is enough once the
spectrum is bounded.

Bourgade's chapter draft, Lemma 5.7, treats the domain where `N η im (m z) ≥ N ^ ε` and
`|E| ≤ A` for fixed `A`. Its entrywise error is `√(im (m z) / (N η))`, which absorbs the
term `1 / (N η)` there. The averaged error is `1 / (N η)`. Lemma 5.8 gives a separate
averaged estimate away from `[-2, 2]` for `N ^ (-1 + ε) ≤ η ≤ 1`.
For the full rectangle we apply Benaych-Georges and Knowles, Theorem 2.6, after converting
tail bounds to moment bounds. This also covers matrices with zero diagonal variance,
such as matrices with independent signs above the diagonal and zeros on it.

Definition 2.1 of the chapter asks, for complex Hermitian matrices, that the real and imaginary
parts of the entries be independent with equal variance. `IsSubexponentialWigner` does not ask
for this, so it is a larger class than the chapter's; it is within the class of Benaych-Georges
and Knowles above, which is the source for the two statements about it.

## Unproved statements

The following are stated here and their proofs are `sorry`:
* `ProbabilityTheory.localSemicircleLaw_entrywise`
* `ProbabilityTheory.localSemicircleLaw_averaged`
* `ProbabilityTheory.hasEntrywiseLocalLaw_of_isWigner`
* `ProbabilityTheory.hasAveragedLocalLaw_of_isWigner`

## References

* Bourgade, *The local semicircle law* (chapter draft, January 2026), Definition 2.1 and
  Lemmas 5.7 and 5.8.
* Erdős, Yau, *A dynamical approach to random matrix theory*, Definition 2.1 and Theorem 6.7.
* Benaych-Georges, Knowles, *Lectures on the local semicircle law for Wigner matrices*,
  Definition 2.2 and Theorem 2.6.
-/

@[expose] public section

open MeasureTheory Filter

open scoped ENNReal

namespace ProbabilityTheory

/-! ### Conditions on the entries -/

section Entries

variable {n : Type*} {𝕜 : Type*} [RCLike 𝕜]

/-- `HasMomentBounds M μ`: under `μ`, every moment of every entry of the matrix is finite, and
the `p`-th absolute moment is at most `M p`. With the same `M` for a whole sequence of laws, this
is the moment condition under which local laws are proved.

It is meant for probability measures. For `p = 0` the condition is on the total mass, read as a
real number, which is `0` for a measure of infinite mass. -/
def HasMomentBounds (M : ℕ → ℝ) (μ : Measure (Matrix n n 𝕜)) : Prop :=
  ∀ (p : ℕ) (i j : n), MemLp (fun A : Matrix n n 𝕜 ↦ A i j) p μ ∧ ∫ A, ‖A i j‖ ^ p ∂μ ≤ M p

/-- `HasSubexponentialTails c μ`: under `μ`, every entry `a` of the matrix satisfies
`ℙ (|a| > x) ≤ c⁻¹ * exp (-x ^ c)` for all `x > 0`. Bourgade, chapter draft, (2.1).

The mass of the tail is compared in `ℝ≥0∞`, so that a tail of infinite mass does not satisfy the
bound. The constant is meant to be positive: for `c < 0` the right side of the displayed
inequality is negative, `ENNReal.ofReal` turns it into `0`, and the condition says that the
entries vanish almost surely. -/
def HasSubexponentialTails (c : ℝ) (μ : Measure (Matrix n n 𝕜)) : Prop :=
  ∀ (i j : n) (x : ℝ), 0 < x → μ {A | x < ‖A i j‖} ≤ ENNReal.ofReal (c⁻¹ * Real.exp (-x ^ c))

/-- Under `HasSubexponentialTails` every tail has finite mass. -/
theorem HasSubexponentialTails.measure_lt_top {c : ℝ} {μ : Measure (Matrix n n 𝕜)}
    (h : HasSubexponentialTails c μ) (i j : n) {x : ℝ} (hx : 0 < x) :
    μ {A | x < ‖A i j‖} < ⊤ :=
  (h i j x hx).trans_lt ENNReal.ofReal_lt_top

/-- **Subexponential tails give bounds on all moments**, which depend only on the constant of
the tails: `𝔼 |a| ^ p ≤ p c⁻² Γ (p / c)` for `p ≥ 1`, by integrating the tail. -/
theorem HasSubexponentialTails.hasMomentBounds {c : ℝ} (hc : 0 < c)
    {μ : Measure (Matrix n n 𝕜)} [IsProbabilityMeasure μ] (h : HasSubexponentialTails c μ) :
    HasMomentBounds (fun p ↦ max 1 (p * (c⁻¹ * (1 / c * Real.Gamma (p / c))))) μ := by
  intro p i j
  have hm : Measurable fun A : Matrix n n 𝕜 ↦ A i j := Matrix.measurable_apply
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · refine ⟨by simpa using hm.aestronglyMeasurable, ?_⟩
    simp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  set B : ℝ := p * (c⁻¹ * (1 / c * Real.Gamma (p / c))) with hB
  -- the moment as an integral of the tail
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ ((p : ℝ) - 1) * Real.exp (-t ^ c)) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_rpow (by linarith) hc
  have hval : ∫ t in Set.Ioi (0 : ℝ), t ^ ((p : ℝ) - 1) * Real.exp (-t ^ c) =
      1 / c * Real.Gamma (p / c) := by
    rw [integral_rpow_mul_exp_neg_rpow hc (by linarith), sub_add_cancel]
  have hbound : ∫⁻ A, ENNReal.ofReal (‖A i j‖ ^ (p : ℝ)) ∂μ ≤ ENNReal.ofReal B := by
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (Eventually.of_forall fun A ↦ norm_nonneg _)
      hm.norm.aemeasurable hp']
    calc ENNReal.ofReal p * ∫⁻ t in Set.Ioi 0, μ {A | t < ‖A i j‖} *
          ENNReal.ofReal (t ^ ((p : ℝ) - 1))
        ≤ ENNReal.ofReal p * ∫⁻ t in Set.Ioi 0,
            ENNReal.ofReal (c⁻¹ * (t ^ ((p : ℝ) - 1) * Real.exp (-t ^ c))) := by
          refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_) _
          have ht0 : (0 : ℝ) < t := ht
          have h1 := h i j t ht0
          calc μ {A | t < ‖A i j‖} * ENNReal.ofReal (t ^ ((p : ℝ) - 1))
              ≤ ENNReal.ofReal (c⁻¹ * Real.exp (-t ^ c)) * ENNReal.ofReal (t ^ ((p : ℝ) - 1)) :=
                mul_le_mul_left h1 _
            _ = ENNReal.ofReal (c⁻¹ * (t ^ ((p : ℝ) - 1) * Real.exp (-t ^ c))) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                ring
      _ = ENNReal.ofReal p * ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ),
            c⁻¹ * (t ^ ((p : ℝ) - 1) * Real.exp (-t ^ c))) := by
          rw [ofReal_integral_eq_lintegral_ofReal (hint.const_mul c⁻¹)]
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : (0 : ℝ) < t := ht
          positivity
      _ = ENNReal.ofReal B := by
          rw [integral_const_mul, hval, ← ENNReal.ofReal_mul hp'.le]
  have hpow : ∀ A : Matrix n n 𝕜, ‖A i j‖ ^ (p : ℝ) = ‖A i j‖ ^ p := fun A ↦
    Real.rpow_natCast _ _
  have hfin : ∫⁻ A, ‖A i j‖ₑ ^ ((p : ℝ≥0∞)).toReal ∂μ < ∞ := by
    have : ∀ A : Matrix n n 𝕜, ‖A i j‖ₑ ^ ((p : ℝ≥0∞)).toReal =
        ENNReal.ofReal (‖A i j‖ ^ (p : ℝ)) := fun A ↦ by
      rw [ENNReal.toReal_natCast, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
        hp'.le]
    simp_rw [this]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  have hmem : MemLp (fun A : Matrix n n 𝕜 ↦ A i j) p μ :=
    (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (by exact_mod_cast hp.ne') (ENNReal.natCast_ne_top p) hm.aestronglyMeasurable).2 hfin
  refine ⟨hmem, ?_⟩
  refine le_trans ?_ (le_max_right _ _)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun A ↦ by positivity)
    (hm.norm.pow_const p).aestronglyMeasurable]
  simp_rw [← hpow]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbound

/-- The law of a **Wigner matrix with subexponential tails**: a Wigner matrix whose diagonal
entries all have variance `C₀` and whose entries have subexponential tails with constant `c`.
With the same `C₀` and `c` for every size, this contains the Wigner matrices of Bourgade's chapter
draft, Definition 2.1, multiplied by `√N`. It is a larger class, in two ways. The chapter asks
for constants `C₀ > 0` and `c > 0`, and the structure takes any real numbers: the matrix of
signs with zero diagonal satisfies it with `C₀ = 0`. And for complex entries the chapter also
asks that the real and imaginary parts be independent with the same variance, which this
structure does not. For `c > 0` it is contained in the class of Benaych-Georges and Knowles,
Definition 2.2, tails being turned into moment bounds by
`HasSubexponentialTails.hasMomentBounds`. -/
structure IsSubexponentialWigner [LinearOrder n] (C₀ c : ℝ) (μ : Measure (Matrix n n 𝕜)) :
    Prop where
  /-- Independent centred entries, of variance `1` off the diagonal. -/
  isWigner : IsWigner μ
  /-- The diagonal entries have variance `C₀`. -/
  integral_norm_sq_diag : ∀ i, ∫ A, ‖A i i‖ ^ 2 ∂μ = C₀
  /-- The entries have subexponential tails. -/
  hasSubexponentialTails : HasSubexponentialTails c μ

end Entries

/-- The Gaussian orthogonal ensembles satisfy moment bounds that do not depend on the size. -/
theorem exists_hasMomentBounds_gaussianOrthogonalEnsemble :
    ∃ M : ℕ → ℝ, ∀ N : ℕ, HasMomentBounds M (gaussianOrthogonalEnsemble (Fin N)) :=
  ⟨fun p ↦ ∫ x, ‖x‖ ^ p ∂gaussianReal 0 1 + ∫ x, ‖x‖ ^ p ∂gaussianReal 0 2, fun _ p i j ↦
    ⟨memLp_apply_gaussianOrthogonalEnsemble i j p (ENNReal.natCast_ne_top p),
      integral_norm_pow_apply_gaussianOrthogonalEnsemble_le i j p⟩⟩

/-- The Gaussian unitary ensembles satisfy moment bounds that do not depend on the size. -/
theorem exists_hasMomentBounds_gaussianUnitaryEnsemble :
    ∃ M : ℕ → ℝ, ∀ N : ℕ, HasMomentBounds M (gaussianUnitaryEnsemble (Fin N)) :=
  ⟨fun p ↦ ∫ z, ‖z‖ ^ p ∂stdComplexGaussian + ∫ x, ‖x‖ ^ p ∂gaussianReal 0 1, fun _ p i j ↦
    ⟨memLp_apply_gaussianUnitaryEnsemble i j p (ENNReal.natCast_ne_top p),
      integral_norm_pow_apply_gaussianUnitaryEnsemble_le i j p⟩⟩

/-- Moment bounds that do not depend on the size imply the Lindeberg condition. -/
theorem lindebergCondition_of_hasMomentBounds {𝕜 : Type*} [RCLike 𝕜]
    {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) 𝕜)} {M : ℕ → ℝ}
    (hM : ∀ N, HasMomentBounds M (μ N)) : LindebergCondition μ :=
  lindebergCondition_of_integral_norm_pow_four_le
    (fun N i j ↦ ((hM N 4 i j).1.integrable_norm_pow (by norm_num)))
    (fun N i j ↦ (hM N 4 i j).2)

/-! ### The local law as a predicate -/

/-- The spectral domain of the local law: `z = E + i η` with `|E| ≤ τ⁻¹` and
`N ^ (-1 + τ) ≤ η ≤ τ⁻¹`. The lower bound on `η` is just above the typical spacing `1 / N` of the
eigenvalues.

The parameter is meant to be in `(0, 1)`. For `τ > 1` and `N ≥ 1` the domain is empty, and a
statement about all its points holds for every family of laws. -/
def spectralDomain (τ : ℝ) (N : ℕ) : Set ℂ :=
  {z : ℂ | |z.re| ≤ τ⁻¹ ∧ (N : ℝ) ^ (-1 + τ) ≤ z.im ∧ z.im ≤ τ⁻¹}

/-- The distance `|G i j (z) - δ i j * m (z)|` between an entry of the resolvent `G` of `A / √N`
and the corresponding entry of `m (z) • 1`, where `m` is the Stieltjes transform of the semicircle
distribution. -/
noncomputable def greenFunctionError (N : ℕ) (z : ℂ) (i j : Fin N)
    (A : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ‖((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).greenFunction z i j -
    if i = j then resolventTransform (semicircle 0 1) z else 0‖

/-- The error of the entrywise local law at `z = E + i η`:
`√(im (m z) / (N η)) + 1 / (N η)`. -/
noncomputable def localLawControl (N : ℕ) (z : ℂ) : ℝ :=
  √((resolventTransform (semicircle 0 1) z).im / (N * z.im)) + (N * z.im)⁻¹

/-- For `τ > 1` the spectral domain is empty: the lower bound on the height exceeds the upper
bound. A statement about all the points of the domain is then true of every family of laws. -/
theorem spectralDomain_eq_empty {τ : ℝ} (hτ : 1 < τ) {N : ℕ} (hN : 1 ≤ N) :
    spectralDomain τ N = ∅ := by
  ext z
  simp only [spectralDomain, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
    not_le]
  intro _ h
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (-1 + τ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by linarith)
  have h2 : τ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hτ
  linarith

variable {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℂ)} {c C C₀ : ℝ} {M : ℕ → ℝ} {τ : ℝ}

/-- **The entrywise local semicircle law** holds for the laws `μ N` on the spectral domain with
parameter `τ`:

`|G i j (z) - δ i j * m (z)| ≺ √(im (m z) / (N η)) + 1 / (N η)`

uniformly in `i`, `j` and in `z = E + i η` in `spectralDomain τ N`.

The laws `μ N` are probability measures: this is the first clause of the definition. Stochastic
domination bounds the mass of the set of matrices where the estimate fails, and that is a
statement "with high probability" only for a probability measure. Without the clause the
measures `exp (-N) • dirac 0` would satisfy the predicate, their total mass being smaller than
every power of `N`, while the zero matrix does not satisfy the local law. -/
def HasEntrywiseLocalLaw (μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℂ)) (τ : ℝ) : Prop :=
  (∀ N, IsProbabilityMeasure (μ N)) ∧ StochasticallyDominated μ
    (fun (N : ℕ) (u : spectralDomain τ N × Fin N × Fin N) A ↦
      greenFunctionError N (u.1 : ℂ) u.2.1 u.2.2 A)
    (fun (N : ℕ) (u : spectralDomain τ N × Fin N × Fin N) _ ↦ localLawControl N (u.1 : ℂ))

/-- **The averaged local semicircle law** holds for the laws `μ N` on the spectral domain with
parameter `τ`: the normalized trace `s (z) = N⁻¹ tr G (z)` of the resolvent of `A / √N` satisfies

`|s (z) - m (z)| ≺ 1 / (N η)`

uniformly in `z = E + i η` in `spectralDomain τ N`.

The statement is about the resolvent of the matrix, as the entrywise law is. For a Hermitian
matrix `s` is the Stieltjes transform of the spectral measure, see
`Matrix.IsHermitian.inv_mul_trace_greenFunction_smul`. For a matrix that is not Hermitian the
two differ: `Matrix.realSpectralMeasure` only sees the real parts of the eigenvalues.

The laws `μ N` are probability measures, by the first clause, for the reason given at
`HasEntrywiseLocalLaw`. -/
def HasAveragedLocalLaw (μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℂ)) (τ : ℝ) : Prop :=
  (∀ N, IsProbabilityMeasure (μ N)) ∧ StochasticallyDominated μ
    (fun (N : ℕ) (z : spectralDomain τ N) (A : Matrix (Fin N) (Fin N) ℂ) ↦
      ‖(N : ℂ)⁻¹ * (((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A).greenFunction (z : ℂ)).trace -
        resolventTransform (semicircle 0 1) (z : ℂ)‖)
    (fun (N : ℕ) (z : spectralDomain τ N) _ ↦ (N * (z : ℂ).im)⁻¹)

/-- **For `τ > 1` the entrywise local law says nothing**: every sequence of probability laws
satisfies it, the spectral domain being empty. The parameter is meant to be in `(0, 1)`; for
`0 < τ ≤ 1` the predicate has content (`not_hasEntrywiseLocalLaw_dirac_zero` in
`Dyson/Examples/KnownAnswers.lean`). -/
theorem hasEntrywiseLocalLaw_of_one_lt (hμ : ∀ N, IsProbabilityMeasure (μ N)) (hτ : 1 < τ) :
    HasEntrywiseLocalLaw μ τ := by
  refine ⟨hμ, fun ε _ D _ ↦ ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN u
  exact absurd ((Set.ext_iff.1 (spectralDomain_eq_empty hτ hN) _).1 u.1.2) (Set.notMem_empty _)

/-- **For `τ > 1` the averaged local law says nothing**: every sequence of probability laws
satisfies it, the spectral domain being empty. For `0 < τ ≤ 1` the predicate has content
(`not_hasAveragedLocalLaw_dirac_zero` in `Dyson/Examples/KnownAnswers.lean`). -/
theorem hasAveragedLocalLaw_of_one_lt (hμ : ∀ N, IsProbabilityMeasure (μ N)) (hτ : 1 < τ) :
    HasAveragedLocalLaw μ τ := by
  refine ⟨hμ, fun ε _ D _ ↦ ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN z
  exact absurd ((Set.ext_iff.1 (spectralDomain_eq_empty hτ hN) _).1 z.2) (Set.notMem_empty _)

/-- The laws in `HasEntrywiseLocalLaw` are probability measures. -/
theorem HasEntrywiseLocalLaw.isProbabilityMeasure (h : HasEntrywiseLocalLaw μ τ) (N : ℕ) :
    IsProbabilityMeasure (μ N) :=
  h.1 N

/-- The laws in `HasAveragedLocalLaw` are probability measures. -/
theorem HasAveragedLocalLaw.isProbabilityMeasure (h : HasAveragedLocalLaw μ τ) (N : ℕ) :
    IsProbabilityMeasure (μ N) :=
  h.1 N

/-- For a Hermitian matrix, the normalized trace of the resolvent of `A / √N` is the Stieltjes
transform of its spectral measure. -/
theorem _root_.Matrix.IsHermitian.inv_mul_trace_greenFunction_smul {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (r : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    (N : ℂ)⁻¹ * (((r : ℂ) • A).greenFunction z).trace =
      resolventTransform ((r : ℂ) • A).realSpectralMeasure z := by
  have h := (Matrix.IsHermitian.smul_ofReal hA r).resolventTransform_realSpectralMeasure_eq_trace hz
  rw [Fintype.card_fin] at h
  exact h.symm

/-! ### Matrices that satisfy the local law -/

/-- **The local semicircle law, entrywise, for generalized Wigner matrices** with bounded
moments. Erdős–Yau, Theorem 6.7.
On the whole rectangle: Benaych-Georges and Knowles, Theorem 2.6, (2.15), extended to
generalized Wigner matrices in their Section 12.2. -/
theorem localSemicircleLaw_entrywise (hc : 0 < c) (hμ : ∀ N, IsGeneralizedWigner c C (μ N))
    (hM : ∀ N, HasMomentBounds M (μ N)) (hτ : 0 < τ) : HasEntrywiseLocalLaw μ τ := by
  sorry

/-- **The local semicircle law, averaged, for generalized Wigner matrices** with bounded
moments. Erdős–Yau, Theorem 6.7.
On the whole rectangle: Benaych-Georges and Knowles, Theorem 2.6, (2.14), extended to
generalized Wigner matrices in their Section 12.2. -/
theorem localSemicircleLaw_averaged (hc : 0 < c) (hμ : ∀ N, IsGeneralizedWigner c C (μ N))
    (hM : ∀ N, HasMomentBounds M (μ N)) (hτ : 0 < τ) : HasAveragedLocalLaw μ τ := by
  sorry

/-- **The local semicircle law, entrywise, for Wigner matrices with bounded moments.**
Benaych-Georges and Knowles, Theorem 2.6, (2.15), for the Wigner matrices of their
Definition 2.2: Hermitian, with independent centred entries on and above the diagonal, of
variance `1` off the diagonal in the normalization of this library, and with every moment of
every entry bounded uniformly.

Nothing is asked of the variances on the diagonal beyond the bound on second moments. They may
vanish, as for the matrix of independent signs with zero diagonal, which is not a generalized
Wigner matrix in the sense of `IsGeneralizedWigner` (its variance profile has zeros and rows
summing to `N - 1`); and they may differ from one diagonal entry to another. -/
theorem hasEntrywiseLocalLaw_of_isWigner (hμ : ∀ N, IsWigner (μ N))
    (hM : ∀ N, HasMomentBounds M (μ N)) (hτ : 0 < τ) : HasEntrywiseLocalLaw μ τ := by
  sorry

/-- **The local semicircle law, averaged, for Wigner matrices with bounded moments.**
Benaych-Georges and Knowles, Theorem 2.6, (2.14), for the Wigner matrices of their
Definition 2.2. See `hasEntrywiseLocalLaw_of_isWigner` for the class of matrices. -/
theorem hasAveragedLocalLaw_of_isWigner (hμ : ∀ N, IsWigner (μ N))
    (hM : ∀ N, HasMomentBounds M (μ N)) (hτ : 0 < τ) : HasAveragedLocalLaw μ τ := by
  sorry

/-- **The local semicircle law, entrywise, for Wigner matrices with subexponential tails.**
Benaych-Georges and Knowles, (2.15). Compare Bourgade, Lemma 5.7, on its smaller domain.

It follows from the law for Wigner matrices with bounded moments,
`hasEntrywiseLocalLaw_of_isWigner`, which is not proved: subexponential tails give bounds on
all moments (`HasSubexponentialTails.hasMomentBounds`). The diagonal variance `C₀` plays no
role and may be `0`. -/
theorem hasEntrywiseLocalLaw_of_isSubexponentialWigner (hc : 0 < c)
    (hμ : ∀ N, IsSubexponentialWigner C₀ c (μ N)) (hτ : 0 < τ) : HasEntrywiseLocalLaw μ τ :=
  hasEntrywiseLocalLaw_of_isWigner (fun N ↦ (hμ N).isWigner)
    (fun N ↦ have := (hμ N).isWigner.isProbabilityMeasure
      (hμ N).hasSubexponentialTails.hasMomentBounds hc) hτ

/-- **The local semicircle law, averaged, for Wigner matrices with subexponential tails.**
Benaych-Georges and Knowles, (2.14). Compare Bourgade, Lemmas 5.7 and 5.8, on their
respective domains.

It follows from `hasAveragedLocalLaw_of_isWigner`, which is not proved, as in the entrywise
case. -/
theorem hasAveragedLocalLaw_of_isSubexponentialWigner (hc : 0 < c)
    (hμ : ∀ N, IsSubexponentialWigner C₀ c (μ N)) (hτ : 0 < τ) : HasAveragedLocalLaw μ τ :=
  hasAveragedLocalLaw_of_isWigner (fun N ↦ (hμ N).isWigner)
    (fun N ↦ have := (hμ N).isWigner.isProbabilityMeasure
      (hμ N).hasSubexponentialTails.hasMomentBounds hc) hτ

end ProbabilityTheory
