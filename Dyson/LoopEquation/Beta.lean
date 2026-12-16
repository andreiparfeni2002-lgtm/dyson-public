/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.Ensemble.Beta.OneParticle
public import Dyson.MeasureTheory.Measure.StieltjesTransform
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The loop equations of a β-ensemble

The loop equations of a β-ensemble, also called Dyson–Schwinger or Schwinger–Dyson equations, are
the identities obtained by integrating by parts against its density. This file proves the first
one, its form with a multiplier, and from that the equations of higher rank in moment form.

Write `μ` for `betaEnsemble V β N` and `L` for the empirical measure `N⁻¹ ∑ i, δ_{x i}` of a
configuration `x`. For a bounded continuously differentiable `f` with bounded derivative,

`𝔼 ∫ V' f dL = 𝔼 ∬ (f u - f v) / (u - v) dL(u) dL(v) + (2 / β - 1) * N⁻¹ * 𝔼 ∫ f' dL`,

where the integrand of the double integral is read as `f' u` on the diagonal `u = v`.
In this file the integrals against `L` are written out as sums over the particles, and the divided
difference with its diagonal convention is mathlib's `dslope`.

With a multiplier `Φ`, a bounded continuously differentiable function of the configuration with
bounded partial derivatives, the same integration by parts gives

`𝔼 [Φ ∫ V' f dL] = 𝔼 [Φ ∬ (f u - f v) / (u - v) dL dL] + (2 / β - 1) * N⁻¹ * 𝔼 [Φ ∫ f' dL]`
`  + 2 / β * N⁻¹ * 𝔼 [N⁻¹ ∑ i, ∂ᵢ Φ * f (x i)]`.

The equations of higher rank are the case `Φ = ∏ k, ∫ g k dL`, for which the last term is
`2 / β * N⁻² * ∑ k, 𝔼 [∫ (g k)' f dL * ∏ l ≠ k, ∫ g l dL]`. This is their moment form: products
of linear statistics, not cumulants, and nothing is centred.

## Main statements

* `ProbabilityTheory.betaEnsemble_loopEquation_smul`: the first loop equation for a test function
  with values in a real normed space.
* `ProbabilityTheory.betaEnsemble_loopEquation`: the first loop equation for a real test function.
* `ProbabilityTheory.betaEnsemble_loopEquation_resolvent`: its form for the Stieltjes transform
  `s z = N⁻¹ ∑ i, (x i - z)⁻¹`, namely
  `𝔼 [s z ^ 2] + (2 / β - 1) * N⁻¹ * 𝔼 [s' z] + 𝔼 [N⁻¹ ∑ i, V' (x i) / (x i - z)] = 0`.
* `ProbabilityTheory.gaussianBetaEnsemble_loopEquation_resolventTransform`: the same in terms of
  the Stieltjes transform of the empirical measure of the particles.
* `ProbabilityTheory.gaussianBetaEnsemble_loopEquation`: for the potential `x ^ 2 / 2` this reads
  `𝔼 [s z ^ 2] + z * 𝔼 [s z] + 1 + (2 / β - 1) * N⁻¹ * 𝔼 [s' z] = 0`. At `β = 2` the last term
  vanishes, and what remains is the equation `s ^ 2 + z * s + 1 = 0` of the semicircle law, up to
  the variance of `s z`.
* `ProbabilityTheory.betaEnsemble_loopEquation_smul_multiplier`: the loop equation with a
  multiplier `Φ` with real or complex values. Every other equation of this file is a special case.
* `ProbabilityTheory.betaEnsemble_loopEquation_smul_prod`: the equations of higher rank, for a
  test function with values in a normed space and linear statistics with real or complex values.
* `ProbabilityTheory.betaEnsemble_loopEquation_prod`: the same for real functions.
* `ProbabilityTheory.betaEnsemble_loopEquation_resolvent_prod`: the equations of higher rank in
  resolvent form,
  `𝔼 [s z ^ 2 * P] + (2 / β - 1) * N⁻¹ * 𝔼 [s' z * P] + 𝔼 [N⁻¹ ∑ i, V' (x i) / (x i - z) * P]`
  `  + 2 / β * N⁻² * ∑ k, 𝔼 [N⁻¹ ∑ i, (x i - z)⁻¹ * (x i - w k)⁻¹ ^ 2 * ∏ l ≠ k, s (w l)] = 0`
  with `P = ∏ k, s (w k)`.
* `ProbabilityTheory.gaussianBetaEnsemble_loopEquation_prod`: for the potential `x ^ 2 / 2`,
  where the potential term is `𝔼 [(1 + z * s z) * P]`.

## Implementation notes

The integration by parts is done once, in
`ProbabilityTheory.integral_betaEnsembleWeight_cutoff_loopEquation`, with a compactly supported
cutoff. The cutoff is removed in
`ProbabilityTheory.integral_betaEnsembleWeight_smul_multiplier_loopEquation_real`, where it is
taken to be a bump function times the multiplier. A multiplier with complex values is split into
its real and imaginary parts, the imaginary part being paired with `I • f`.

The multiplier does not have to be symmetric in the particles: the symmetrization that produces
the divided differences is pointwise in the configuration.

## Hypotheses

The equation is stated under the hypotheses that make both sides meaningful: `β > 0`, a
continuously differentiable potential, an integrable weight, and integrability of `V' f`. No growth
condition on the potential is assumed beyond these.

Integrability of `V' f` does not follow from the others, and the equation can fail without it.
For `N = 1`, `β = 2` and the confining potential `V x = x ^ 2 + sin (exp (2 * x ^ 2))`, the weight
is integrable and `V' x / (x - z)` is not; Lean's integral of it is then `0`, and the resolvent
equation would read `𝔼 [(x - z)⁻¹ ^ 2] = 0`, which is false for `z = I * y` with `y` large.

The test function may take values in any real normed space `E`. If `E` is not complete, mathlib's
Bochner integral is `0` by convention, every integral in these statements is `0`, and the
equations hold for that reason alone: they say something only for a Banach space. For `E = ℝ`
and `E = ℂ`, which is every use in this library, nothing is lost. Where a statement also asserts
that a function is integrable, that part does not depend on completeness.

## References

* Bourgade, Mody, Pain, *Optimal local law and central limit theorem for β-ensembles*,
  Theorem A.1, equation (A.4), for the resolvent form, and Proposition A.3 for the equations of
  higher rank in resolvent form. The equations for cumulants of Theorem A.1 and the centred form
  of Corollary A.4 are not in this file.
* Guionnet, *Asymptotics of random matrices and related models: the uses of Dyson–Schwinger
  equations*, Lemma 4.17, for a general test function. The potential there is half of the
  potential here. The equations of higher rank of this file are the identity displayed in the
  proof of that lemma, before it is linearized around the equilibrium measure; the lemma itself,
  with centred linear statistics, is not stated here.
* Anderson, Guionnet, Zeitouni, *An introduction to random matrices*, (2.4.6), for the limiting
  equation `s ^ 2 + z * s + 1 = 0`. Their finite-size identity (2.4.5) for a real symmetric
  Gaussian matrix specializes to the GOE when the unscaled diagonal variance is `2`. This
  removes the diagonal correction but leaves the derivative term of order `1 / N`. In (A.4)
  of Bourgade, Mody and Pain that term vanishes for `β = 2`.
-/

@[expose] public section

open MeasureTheory Finset Filter Topology

namespace ProbabilityTheory

variable {V : ℝ → ℝ} {β : ℝ} {N : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Integration by parts against the weight, with a cutoff -/

/-- The integrand of the integration by parts in the position of particle `i` is integrable. -/
theorem integrable_betaEnsembleWeight_partialDeriv_cutoff (hβ : 0 < β) (hV : ContDiff ℝ 1 V)
    (i : Fin N) {g : (Fin N → ℝ) → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    {f : ℝ → E} (hf : ContDiff ℝ 1 f) :
    Integrable fun x : Fin N → ℝ ↦ betaEnsembleWeight V β N x •
          (fderiv ℝ g x (Pi.single i 1) • f (x i) + g x • deriv f (x i)) +
        (betaEnsembleWeight V β N x *
          (β * ∑ j ∈ univ.erase i, (x i - x j)⁻¹ - β * N / 2 * deriv V (x i))) •
            g x • f (x i) := by
  have hw := continuous_betaEnsembleWeight hV.continuous hβ.le N
  have hfi : Continuous fun x : Fin N → ℝ ↦ f (x i) := hf.continuous.comp (continuous_apply i)
  have hψ : Continuous fun x : Fin N → ℝ ↦ g x • f (x i) := hg.continuous.smul hfi
  have hψc : HasCompactSupport fun x : Fin N → ℝ ↦ g x • f (x i) :=
    hgc.mono fun x hx hgx ↦ hx (by simp [hgx])
  have hdg : Continuous fun x : Fin N → ℝ ↦ fderiv ℝ g x (Pi.single i 1) := by
    exact
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdgc : HasCompactSupport fun x : Fin N → ℝ ↦ fderiv ℝ g x (Pi.single i 1) :=
    (hgc.fderiv (𝕜 := ℝ)).mono fun x hx hgx ↦ hx (by simp [hgx])
  have hV' : Continuous (deriv V) := hV.continuous_deriv le_rfl
  have hf' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have h1 : Integrable fun x : Fin N → ℝ ↦ betaEnsembleWeight V β N x •
      (fderiv ℝ g x (Pi.single i 1) • f (x i) + g x • deriv f (x i)) := by
    refine (hw.smul ((hdg.smul hfi).add (hg.continuous.smul
      (hf'.comp (continuous_apply i))))).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hgc.isCompact fun x hx ↦ ?_)
    simp [image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport (𝕜 := ℝ) hx]
  have h2 : Integrable fun x : Fin N → ℝ ↦ ∑ j ∈ univ.erase i,
      β • ((betaEnsembleWeight V β N x * (x i - x j)⁻¹) • g x • f (x i)) :=
    integrable_finsetSum _ fun j _ ↦
      (integrable_betaEnsembleWeight_mul_inv_sub_smul hV.continuous hβ i j hψ hψc).smul β
  have h3 : Integrable fun x : Fin N → ℝ ↦
      (β * N / 2) • ((betaEnsembleWeight V β N x * deriv V (x i)) • g x • f (x i)) := by
    refine Integrable.smul _ (((hw.mul (hV'.comp (continuous_apply i))).smul
      hψ).integrable_of_hasCompactSupport (hψc.mono fun x hx h0 ↦ hx (by simp [h0])))
  refine (h1.add (h2.sub h3)).congr (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  congr 1
  rw [mul_sub, sub_smul, mul_sum, mul_sum, sum_smul]
  simp only [smul_smul]
  congr 1
  · refine sum_congr rfl fun j _ ↦ ?_
    congr 1
    ring
  · congr 1
    ring

/-- Integration by parts against the weight in the position of one particle, with a cutoff. -/
theorem integral_betaEnsembleWeight_partialDeriv_cutoff (hβ : 0 < β) (hV : ContDiff ℝ 1 V)
    (i : Fin N) {g : (Fin N → ℝ) → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    {f : ℝ → E} (hf : ContDiff ℝ 1 f) :
    ∫ x, (betaEnsembleWeight V β N x •
          (fderiv ℝ g x (Pi.single i 1) • f (x i) + g x • deriv f (x i)) +
        (betaEnsembleWeight V β N x *
          (β * ∑ j ∈ univ.erase i, (x i - x j)⁻¹ - β * N / 2 * deriv V (x i))) •
            g x • f (x i)) = 0 := by
  have hw := continuous_betaEnsembleWeight hV.continuous hβ.le N
  have hψ : Continuous fun x : Fin N → ℝ ↦ g x • f (x i) :=
    hg.continuous.smul (hf.continuous.comp (continuous_apply i))
  refine integral_eq_zero_of_hasDerivAt_update i
    (F := fun x ↦ betaEnsembleWeight V β N x • g x • f (x i)) (hw.smul hψ)
    (hgc.mono fun x hx h0 ↦ hx (by simp [h0]))
    (integrable_betaEnsembleWeight_partialDeriv_cutoff hβ hV i hg hgc hf)
    fun x ↦ ⟨Set.range x, Set.countable_range x, ?_⟩
  intro t ht
  have htx : ∀ j, j ≠ i → x j ≠ t := fun j _ h ↦ ht ⟨j, h⟩
  have h1 := hasDerivAt_betaEnsembleWeight_update β x i
    (hV.differentiable one_ne_zero).differentiableAt htx
  have h2 : HasDerivAt (fun u ↦ g (Function.update x i u))
      (fderiv ℝ g (Function.update x i t) (Pi.single i 1)) t :=
    ((hg.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      (hasDerivAt_update x i t)
  have h3 : HasDerivAt (fun u ↦ f (Function.update x i u i)) (deriv f t) t := by
    simpa using (hf.differentiable one_ne_zero).differentiableAt.hasDerivAt (x := t)
  have hsum : ∑ j ∈ univ.erase i, (t - Function.update x i t j)⁻¹ =
      ∑ j ∈ univ.erase i, (t - x j)⁻¹ :=
    sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  refine (h1.smul (h2.smul h3)).congr_deriv ?_
  simp only [Function.update_self, hsum]
  rw [add_comm (g (Function.update x i t) • deriv f t)]
  rfl

/-- A divided difference is bounded by a bound on the derivative. -/
theorem _root_.norm_dslope_le {f : ℝ → E} (hf : Differentiable ℝ f) {C : ℝ}
    (hC : ∀ u, ‖deriv f u‖ ≤ C) (a b : ℝ) : ‖dslope f a b‖ ≤ C := by
  rcases eq_or_ne b a with rfl | hab
  · rw [dslope_same]
    exact hC _
  · rw [dslope_of_ne _ hab, slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs]
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hf x) (fun x _ ↦ hC x)
      convex_univ (Set.mem_univ a) (Set.mem_univ b)
    rw [Real.norm_eq_abs] at h
    rw [inv_mul_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hab))]
    linarith [mul_comm C |b - a|]

/-- The divided difference of a continuously differentiable function between two coordinates is
strongly measurable. -/
theorem _root_.stronglyMeasurable_dslope_apply {N : ℕ} {f : ℝ → E} (hf : ContDiff ℝ 1 f)
    (i j : Fin N) :
    StronglyMeasurable fun x : Fin N → ℝ ↦ dslope f (x i) (x j) := by
  have hfc := hf.continuous
  have h1 : StronglyMeasurable fun x : Fin N → ℝ ↦ deriv f (x i) :=
    ((hf.continuous_deriv le_rfl).comp (continuous_apply i)).stronglyMeasurable
  have h2 : StronglyMeasurable fun x : Fin N → ℝ ↦ (x j - x i)⁻¹ • (f (x j) - f (x i)) :=
    (((measurable_pi_apply j).sub (measurable_pi_apply i)).inv).stronglyMeasurable.smul
      ((hfc.comp (continuous_apply j)).sub (hfc.comp (continuous_apply i))).stronglyMeasurable
  have hs : MeasurableSet {x : Fin N → ℝ | x j = x i} :=
    measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)
  have key : (fun x : Fin N → ℝ ↦ dslope f (x i) (x j)) = fun x ↦
      if x j = x i then deriv f (x i) else (x j - x i)⁻¹ • (f (x j) - f (x i)) := by
    funext x
    split_ifs with h
    · rw [h, dslope_same]
    · rw [dslope_of_ne _ h, slope_def_module]
  rw [key]
  exact StronglyMeasurable.ite hs h1 h2

/-- Symmetrizing the interaction term: against the weight, `∑ j ≠ i, (x i - x j)⁻¹ • f (x i)`
summed over `i` is half the sum of the divided differences of `f` over pairs `i ≠ j`. -/
theorem betaEnsembleWeight_smul_sum_inv_sub_smul (V : ℝ → ℝ) (hβ : β ≠ 0) (f : ℝ → E)
    (x : Fin N → ℝ) :
    betaEnsembleWeight V β N x • ∑ i, (∑ j ∈ univ.erase i, (x i - x j)⁻¹) • f (x i) =
      betaEnsembleWeight V β N x •
        ((1 / 2 : ℝ) • ∑ i, ∑ j ∈ univ.erase i, dslope f (x i) (x j)) := by
  by_cases hx : Function.Injective x
  swap
  · rw [betaEnsembleWeight_eq_zero_of_not_injective V hβ hx, zero_smul, zero_smul]
  congr 1
  have hds : ∀ i, ∀ j ∈ univ.erase i, dslope f (x i) (x j) =
      (x j - x i)⁻¹ • f (x j) + (x i - x j)⁻¹ • f (x i) := by
    intro i j hj
    have hne : x j ≠ x i := fun h ↦ ne_of_mem_erase hj (hx h)
    rw [dslope_of_ne _ hne, slope_def_module, smul_sub, sub_eq_add_neg, ← neg_smul, ← inv_neg,
      neg_sub]
  have hswap : ∑ i, ∑ j ∈ univ.erase i, (x j - x i)⁻¹ • f (x j) =
      ∑ i, ∑ j ∈ univ.erase i, (x i - x j)⁻¹ • f (x i) :=
    sum_comm' (by simp [ne_comm])
  have h2 : ∑ i, ∑ j ∈ univ.erase i, dslope f (x i) (x j) =
      (2 : ℝ) • ∑ i, (∑ j ∈ univ.erase i, (x i - x j)⁻¹) • f (x i) :=
    calc ∑ i, ∑ j ∈ univ.erase i, dslope f (x i) (x j)
        = ∑ i, ∑ j ∈ univ.erase i, ((x j - x i)⁻¹ • f (x j) + (x i - x j)⁻¹ • f (x i)) :=
          sum_congr rfl fun i _ ↦ sum_congr rfl (hds i)
      _ = ∑ i, ∑ j ∈ univ.erase i, (x j - x i)⁻¹ • f (x j) +
            ∑ i, ∑ j ∈ univ.erase i, (x i - x j)⁻¹ • f (x i) := by
          simp only [sum_add_distrib]
      _ = (2 : ℝ) • ∑ i, (∑ j ∈ univ.erase i, (x i - x j)⁻¹) • f (x i) := by
          rw [hswap, ← two_smul ℝ]
          simp only [sum_smul]
  rw [h2, smul_smul]
  norm_num

/-- The sum over the particles of the integrands of the one-particle integrations by parts. -/
theorem sum_betaEnsembleWeight_partialDeriv_cutoff (V : ℝ → ℝ) (hβ : β ≠ 0)
    (g : (Fin N → ℝ) → ℝ) (f : ℝ → E) (x : Fin N → ℝ) :
    ∑ i, (betaEnsembleWeight V β N x •
          (fderiv ℝ g x (Pi.single i 1) • f (x i) + g x • deriv f (x i)) +
        (betaEnsembleWeight V β N x *
          (β * ∑ j ∈ univ.erase i, (x i - x j)⁻¹ - β * N / 2 * deriv V (x i))) •
            g x • f (x i)) =
      g x • betaEnsembleWeight V β N x •
          (∑ i, deriv f (x i) + (β / 2) • ∑ i, ∑ j ∈ univ.erase i, dslope f (x i) (x j) -
            (β * N / 2) • ∑ i, deriv V (x i) • f (x i)) +
        betaEnsembleWeight V β N x • ∑ i, fderiv ℝ g x (Pi.single i 1) • f (x i) := by
  have hP := betaEnsembleWeight_smul_sum_inv_sub_smul V hβ f x
  have hterm : ∀ i, betaEnsembleWeight V β N x •
        (fderiv ℝ g x (Pi.single i 1) • f (x i) + g x • deriv f (x i)) +
      (betaEnsembleWeight V β N x *
        (β * ∑ j ∈ univ.erase i, (x i - x j)⁻¹ - β * N / 2 * deriv V (x i))) • g x • f (x i) =
      betaEnsembleWeight V β N x • fderiv ℝ g x (Pi.single i 1) • f (x i) +
        (g x * betaEnsembleWeight V β N x) • deriv f (x i) +
        (β * g x) • betaEnsembleWeight V β N x •
          ((∑ j ∈ univ.erase i, (x i - x j)⁻¹) • f (x i)) -
        (β * N / 2 * g x * betaEnsembleWeight V β N x) • deriv V (x i) • f (x i) :=
    fun i ↦ by module
  simp only [hterm, sum_add_distrib, sum_sub_distrib, ← smul_sum]
  rw [hP]
  module

/-- The cutoff identity: the sum over the particles of the integrations by parts. -/
theorem integral_betaEnsembleWeight_cutoff_loopEquation (hβ : 0 < β) (hV : ContDiff ℝ 1 V)
    {g : (Fin N → ℝ) → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    {f : ℝ → E} (hf : ContDiff ℝ 1 f) :
    Integrable (fun x : Fin N → ℝ ↦ g x • betaEnsembleWeight V β N x •
          (∑ i, deriv f (x i) + (β / 2) • ∑ i, ∑ j ∈ univ.erase i, dslope f (x i) (x j) -
            (β * N / 2) • ∑ i, deriv V (x i) • f (x i)) +
        betaEnsembleWeight V β N x • ∑ i, fderiv ℝ g x (Pi.single i 1) • f (x i)) ∧
      ∫ x, (g x • betaEnsembleWeight V β N x •
          (∑ i, deriv f (x i) + (β / 2) • ∑ i, ∑ j ∈ univ.erase i, dslope f (x i) (x j) -
            (β * N / 2) • ∑ i, deriv V (x i) • f (x i)) +
        betaEnsembleWeight V β N x • ∑ i, fderiv ℝ g x (Pi.single i 1) • f (x i)) = 0 := by
  simp_rw [← sum_betaEnsembleWeight_partialDeriv_cutoff V hβ.ne' g f]
  have hint := fun i : Fin N ↦ integrable_betaEnsembleWeight_partialDeriv_cutoff hβ hV i hg hgc hf
  refine ⟨integrable_finsetSum _ fun i _ ↦ hint i, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  exact sum_eq_zero fun i _ ↦ integral_betaEnsembleWeight_partialDeriv_cutoff hβ hV i hg hgc hf

/-- The three terms of the loop equation are integrable against the weight. -/
theorem integrable_betaEnsembleWeight_smul_loopEquation
    (hZ : Integrable (betaEnsembleWeight V β N)) {f : ℝ → E} (hf : ContDiff ℝ 1 f)
    (hf'_bdd : ∃ C, ∀ u, ‖deriv f u‖ ≤ C)
    (hVf : ∀ i, Integrable fun x : Fin N → ℝ ↦
      betaEnsembleWeight V β N x • deriv V (x i) • f (x i)) :
    Integrable fun x : Fin N → ℝ ↦ betaEnsembleWeight V β N x •
      (∑ i, deriv f (x i) + (β / 2) • ∑ i, ∑ j ∈ univ.erase i, dslope f (x i) (x j) -
        (β * N / 2) • ∑ i, deriv V (x i) • f (x i)) := by
  obtain ⟨Cf', hCf'⟩ := hf'_bdd
  have hbdd : ∀ {Ψ : (Fin N → ℝ) → E} (C : ℝ), AEStronglyMeasurable Ψ volume →
      (∀ x, ‖Ψ x‖ ≤ C) → Integrable fun x ↦ betaEnsembleWeight V β N x • Ψ x :=
    fun C hΨ hC ↦ hZ.smul_of_top_left (memLp_top_of_bound hΨ C (ae_of_all _ hC))
  have hI1 : Integrable fun x : Fin N → ℝ ↦
      betaEnsembleWeight V β N x • ∑ i, deriv f (x i) := by
    simp_rw [smul_sum]
    exact integrable_finsetSum _ fun i _ ↦ hbdd Cf'
      ((hf.continuous_deriv le_rfl).comp (continuous_apply i)).aestronglyMeasurable
      fun x ↦ hCf' _
  have hI2 : Integrable fun x : Fin N → ℝ ↦
      betaEnsembleWeight V β N x • ∑ i, ∑ j ∈ univ.erase i, dslope f (x i) (x j) := by
    simp_rw [smul_sum]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hbdd Cf'
      (stronglyMeasurable_dslope_apply hf i j).aestronglyMeasurable
      fun x ↦ norm_dslope_le (hf.differentiable one_ne_zero) hCf' _ _
  have hI3 : Integrable fun x : Fin N → ℝ ↦
      betaEnsembleWeight V β N x • ∑ i, deriv V (x i) • f (x i) := by
    simp_rw [smul_sum]
    exact integrable_finsetSum _ fun i _ ↦ hVf i
  refine ((hI1.add (hI2.smul (β / 2))).sub (hI3.smul (β * N / 2))).congr (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  module

/-- **The loop equation with a multiplier, against the weight.** For a bounded continuously
differentiable `Φ` of the configuration with bounded partial derivatives, the integral of the
weight against `Φ • (∑ f' + (β / 2) ∑ (divided differences over pairs i ≠ j) - (β N / 2) ∑ V' f)`
plus `∑ i, ∂ᵢ Φ • f (x i)` vanishes. -/
theorem integral_betaEnsembleWeight_smul_multiplier_loopEquation_real (hβ : 0 < β)
    (hV : ContDiff ℝ 1 V)
    (hZ : Integrable (betaEnsembleWeight V β N)) {f : ℝ → E} (hf : ContDiff ℝ 1 f)
    (hf_bdd : ∃ C, ∀ u, ‖f u‖ ≤ C) (hf'_bdd : ∃ C, ∀ u, ‖deriv f u‖ ≤ C)
    (hVf : ∀ i, Integrable fun x : Fin N → ℝ ↦
      betaEnsembleWeight V β N x • deriv V (x i) • f (x i))
    {Φ : (Fin N → ℝ) → ℝ} (hΦ : ContDiff ℝ 1 Φ) (hΦ_bdd : ∃ C, ∀ x, |Φ x| ≤ C)
    (hΦ'_bdd : ∃ C, ∀ x i, |fderiv ℝ Φ x (Pi.single i 1)| ≤ C) :
    Integrable (fun x : Fin N → ℝ ↦ betaEnsembleWeight V β N x •
      (Φ x • (∑ i, deriv f (x i) + (β / 2) • ∑ i, ∑ j ∈ univ.erase i, dslope f (x i) (x j) -
          (β * N / 2) • ∑ i, deriv V (x i) • f (x i)) +
        ∑ i, fderiv ℝ Φ x (Pi.single i 1) • f (x i))) ∧
    ∫ x, betaEnsembleWeight V β N x •
      (Φ x • (∑ i, deriv f (x i) + (β / 2) • ∑ i, ∑ j ∈ univ.erase i, dslope f (x i) (x j) -
          (β * N / 2) • ∑ i, deriv V (x i) • f (x i)) +
        ∑ i, fderiv ℝ Φ x (Pi.single i 1) • f (x i)) = 0 := by
  have hint := integrable_betaEnsembleWeight_smul_loopEquation (β := β) hZ hf hf'_bdd hVf
  obtain ⟨Cf, hCf⟩ := hf_bdd
  obtain ⟨CΦ, hCΦ⟩ := hΦ_bdd
  obtain ⟨CΦ', hCΦ'⟩ := hΦ'_bdd
  have hCf0 : 0 ≤ Cf := (norm_nonneg _).trans (hCf 0)
  have hCΦ0 : 0 ≤ CΦ := (abs_nonneg _).trans (hCΦ 0)
  have hw0 : ∀ x, 0 ≤ betaEnsembleWeight V β N x := betaEnsembleWeight_nonneg V β
  let T : (Fin N → ℝ) → E := fun x ↦
    ∑ i, deriv f (x i) + (β / 2) • ∑ i, ∑ j ∈ univ.erase i, dslope f (x i) (x j) -
      (β * N / 2) • ∑ i, deriv V (x i) • f (x i)
  have hint : Integrable fun x : Fin N → ℝ ↦ betaEnsembleWeight V β N x • T x := hint
  change Integrable (fun x : Fin N → ℝ ↦ betaEnsembleWeight V β N x •
      (Φ x • T x + ∑ i, fderiv ℝ Φ x (Pi.single i 1) • f (x i))) ∧
    ∫ x, betaEnsembleWeight V β N x •
      (Φ x • T x + ∑ i, fderiv ℝ Φ x (Pi.single i 1) • f (x i)) = 0
  have hΦc : Continuous Φ := hΦ.continuous
  have hdΦ : ∀ i, Continuous fun x : Fin N → ℝ ↦ fderiv ℝ Φ x (Pi.single i 1) := fun i ↦
    (hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- the two parts of the limit are integrable
  have hJ1 : Integrable fun x : Fin N → ℝ ↦ Φ x • betaEnsembleWeight V β N x • T x :=
    hint.bdd_smul CΦ hΦc.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact hCΦ x)
  have hJ2 : Integrable fun x : Fin N → ℝ ↦
      betaEnsembleWeight V β N x • ∑ i, fderiv ℝ Φ x (Pi.single i 1) • f (x i) := by
    simp_rw [smul_sum]
    refine integrable_finsetSum _ fun i _ ↦ hZ.smul_of_top_left (memLp_top_of_bound
      ((hdΦ i).smul (hf.continuous.comp (continuous_apply i))).aestronglyMeasurable (CΦ' * Cf)
      (ae_of_all _ fun x ↦ ?_))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hCΦ' x i) (hCf _) (norm_nonneg _) ((abs_nonneg _).trans (hCΦ' x i))
  have hsplit : ∀ x : Fin N → ℝ, betaEnsembleWeight V β N x •
      (Φ x • T x + ∑ i, fderiv ℝ Φ x (Pi.single i 1) • f (x i)) =
      Φ x • betaEnsembleWeight V β N x • T x +
        betaEnsembleWeight V β N x • ∑ i, fderiv ℝ Φ x (Pi.single i 1) • f (x i) := fun x ↦ by
    rw [smul_add, smul_comm]
  simp_rw [hsplit]
  refine ⟨hJ1.add hJ2, ?_⟩
  -- The cutoffs: a fixed bump function, rescaled, times `Φ`.
  let φ : ContDiffBump (0 : Fin N → ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  obtain ⟨B, hB⟩ := (φ.contDiff.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (φ.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have ha0 : ∀ n, 0 < a n := fun n ↦ by positivity
  have ha1 : ∀ n, a n ≤ 1 := fun n ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hat : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hχ : ∀ n, ContDiff ℝ 1 fun x : Fin N → ℝ ↦ φ (a n • x) :=
    fun n ↦ φ.contDiff.comp (contDiff_const_smul (a n))
  have hχc : ∀ n, HasCompactSupport fun x : Fin N → ℝ ↦ φ (a n • x) :=
    fun n ↦ φ.hasCompactSupport.comp_smul (ha0 n).ne'
  have hχd : ∀ n x i, fderiv ℝ (fun x : Fin N → ℝ ↦ φ (a n • x)) x (Pi.single i 1) =
      a n * fderiv ℝ φ (a n • x) (Pi.single i 1) := fun n x i ↦ by
    have h := ((φ.contDiff.differentiable one_ne_zero (a n • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul (a n))).fderiv
    simp only [Function.comp_def] at h
    rw [h]
    simp
  have hχd_le : ∀ n x i, |fderiv ℝ (fun x : Fin N → ℝ ↦ φ (a n • x)) x (Pi.single i 1)| ≤
      a n * B := fun n x i ↦ by
    rw [hχd, abs_mul, abs_of_nonneg (ha0 n).le]
    refine mul_le_mul_of_nonneg_left ?_ (ha0 n).le
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ φ (a n • x) (Pi.single i 1)‖
        ≤ ‖fderiv ℝ φ (a n • x)‖ * ‖(Pi.single i 1 : Fin N → ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ B := by
          rw [Pi.norm_single, norm_one, mul_one]
          exact hB _
  -- the cutoff functions and their partial derivatives
  have hg : ∀ n, ContDiff ℝ 1 fun x : Fin N → ℝ ↦ φ (a n • x) * Φ x := fun n ↦ (hχ n).mul hΦ
  have hgc : ∀ n, HasCompactSupport fun x : Fin N → ℝ ↦ φ (a n • x) * Φ x :=
    fun n ↦ (hχc n).mul_right
  have hgd : ∀ n x i, fderiv ℝ (fun x : Fin N → ℝ ↦ φ (a n • x) * Φ x) x (Pi.single i 1) =
      φ (a n • x) * fderiv ℝ Φ x (Pi.single i 1) +
        fderiv ℝ (fun x : Fin N → ℝ ↦ φ (a n • x)) x (Pi.single i 1) * Φ x := fun n x i ↦ by
    have h : fderiv ℝ (fun x : Fin N → ℝ ↦ φ (a n • x) * Φ x) x = _ :=
      (((hχ n).differentiable one_ne_zero x).hasFDerivAt.mul
        ((hΦ.differentiable one_ne_zero x).hasFDerivAt)).fderiv
    rw [h]
    simp [mul_comm]
  have hid := fun n ↦ integral_betaEnsembleWeight_cutoff_loopEquation hβ hV (hg n) (hgc n) hf
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence
    (fun x ↦ CΦ * ‖betaEnsembleWeight V β N x • T x‖ +
      betaEnsembleWeight V β N x * (N * ((CΦ' + B * CΦ) * Cf)))
    (fun n ↦ (hid n).1.aestronglyMeasurable) ((hint.norm.const_mul CΦ).add (hZ.mul_const _))
    (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_))
    (by simp_rw [fun n ↦ (hid n).2]; exact tendsto_const_nhds)
  · -- the bound
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg φ.nonneg]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (mul_le_of_le_one_left (abs_nonneg _) φ.le_one).trans (hCΦ x)
    · rw [norm_smul, Real.norm_of_nonneg (hw0 x)]
      refine mul_le_mul_of_nonneg_left ?_ (hw0 x)
      calc ‖∑ i, fderiv ℝ (fun x : Fin N → ℝ ↦ φ (a n • x) * Φ x) x (Pi.single i 1) • f (x i)‖
          ≤ ∑ i : Fin N, (CΦ' + B * CΦ) * Cf := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
            rw [norm_smul, Real.norm_eq_abs, hgd]
            refine mul_le_mul ?_ (hCf _) (norm_nonneg _)
              (add_nonneg ((abs_nonneg _).trans (hCΦ' x i)) (mul_nonneg hB0 hCΦ0))
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg φ.nonneg]
              exact (mul_le_of_le_one_left (abs_nonneg _) φ.le_one).trans (hCΦ' x i)
            · rw [abs_mul]
              exact mul_le_mul ((hχd_le n x i).trans (mul_le_of_le_one_left hB0 (ha1 n)))
                (hCΦ x) (abs_nonneg _) hB0
        _ = N * ((CΦ' + B * CΦ) * Cf) := by simp
  · -- the limit
    have h1 : Tendsto (fun n ↦ φ (a n • x)) atTop (𝓝 1) := by
      have h := (φ.continuous.tendsto (0 : Fin N → ℝ)).comp
        (by simpa using hat.smul_const x : Tendsto (fun n ↦ a n • x) atTop (𝓝 0))
      rwa [φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)] at h
    have h2 : ∀ i, Tendsto (fun n ↦ fderiv ℝ (fun x : Fin N → ℝ ↦ φ (a n • x)) x
        (Pi.single i 1)) atTop (𝓝 0) := fun i ↦
      squeeze_zero_norm (fun n ↦ (Real.norm_eq_abs _).trans_le (hχd_le n x i))
        (by simpa using hat.mul_const B)
    have h3 : ∀ i, Tendsto (fun n ↦ fderiv ℝ (fun x : Fin N → ℝ ↦ φ (a n • x) * Φ x) x
        (Pi.single i 1)) atTop (𝓝 (fderiv ℝ Φ x (Pi.single i 1))) := fun i ↦ by
      simp_rw [hgd]
      simpa using (h1.mul_const (fderiv ℝ Φ x (Pi.single i 1))).add ((h2 i).mul_const (Φ x))
    have h4 : Tendsto (fun n ↦ (φ (a n • x) * Φ x) • betaEnsembleWeight V β N x • T x)
        atTop (𝓝 (Φ x • betaEnsembleWeight V β N x • T x)) := by
      simpa using (h1.mul_const (Φ x)).smul_const (betaEnsembleWeight V β N x • T x)
    exact h4.add ((tendsto_finsetSum univ fun i _ ↦
      (h3 i).smul_const (f (x i))).const_smul (betaEnsembleWeight V β N x))

/-- **The first loop equation against the weight**, before normalization: the integral of the
weight against `∑ f' + (β / 2) ∑ (divided differences over pairs i ≠ j) - (β N / 2) ∑ V' f`
vanishes. -/
theorem integral_betaEnsembleWeight_smul_loopEquation (hβ : 0 < β) (hV : ContDiff ℝ 1 V)
    (hZ : Integrable (betaEnsembleWeight V β N)) {f : ℝ → E} (hf : ContDiff ℝ 1 f)
    (hf_bdd : ∃ C, ∀ u, ‖f u‖ ≤ C) (hf'_bdd : ∃ C, ∀ u, ‖deriv f u‖ ≤ C)
    (hVf : ∀ i, Integrable fun x : Fin N → ℝ ↦
      betaEnsembleWeight V β N x • deriv V (x i) • f (x i)) :
    (β * N / 2) • (∫ x, betaEnsembleWeight V β N x • ∑ i, deriv V (x i) • f (x i)) =
      (β / 2) • (∫ x, betaEnsembleWeight V β N x • ∑ i, ∑ j, dslope f (x i) (x j)) +
        (1 - β / 2) • (∫ x, betaEnsembleWeight V β N x • ∑ i, deriv f (x i)) := by
  obtain ⟨Cf, hCf⟩ := hf_bdd
  obtain ⟨Cf', hCf'⟩ := hf'_bdd
  have hCf0 : 0 ≤ Cf := (norm_nonneg _).trans (hCf 0)
  have hw0 : ∀ x, 0 ≤ betaEnsembleWeight V β N x := betaEnsembleWeight_nonneg V β
  -- Bounded strongly measurable functions are integrable against the weight.
  have hbdd : ∀ {Φ : (Fin N → ℝ) → E} (C : ℝ), AEStronglyMeasurable Φ volume →
      (∀ x, ‖Φ x‖ ≤ C) → Integrable fun x ↦ betaEnsembleWeight V β N x • Φ x :=
    fun C hΦ hC ↦ hZ.smul_of_top_left (memLp_top_of_bound hΦ C (ae_of_all _ hC))
  -- The three terms of the loop equation are integrable against the weight.
  have hI1 : Integrable fun x : Fin N → ℝ ↦
      betaEnsembleWeight V β N x • ∑ i, deriv f (x i) := by
    simp_rw [smul_sum]
    exact integrable_finsetSum _ fun i _ ↦ hbdd Cf'
      ((hf.continuous_deriv le_rfl).comp (continuous_apply i)).aestronglyMeasurable
      fun x ↦ hCf' _
  have hI2 : Integrable fun x : Fin N → ℝ ↦
      betaEnsembleWeight V β N x • ∑ i, ∑ j, dslope f (x i) (x j) := by
    simp_rw [smul_sum]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hbdd Cf'
      (stronglyMeasurable_dslope_apply hf i j).aestronglyMeasurable
      fun x ↦ norm_dslope_le (hf.differentiable one_ne_zero) hCf' _ _
  have hI3 : Integrable fun x : Fin N → ℝ ↦
      betaEnsembleWeight V β N x • ∑ i, deriv V (x i) • f (x i) := by
    simp_rw [smul_sum]
    exact integrable_finsetSum _ fun i _ ↦ hVf i
  -- The sum over pairs `i ≠ j` is the sum over all pairs minus the diagonal.
  have hpairs : ∀ x : Fin N → ℝ, ∑ i, ∑ j ∈ univ.erase i, dslope f (x i) (x j) =
      ∑ i, ∑ j, dslope f (x i) (x j) - ∑ i, deriv f (x i) := fun x ↦ by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_erase_eq_sub (mem_univ i), dslope_same]
  have hsplit : ∀ x : Fin N → ℝ, betaEnsembleWeight V β N x •
      (∑ i, deriv f (x i) + (β / 2) • ∑ i, ∑ j ∈ univ.erase i, dslope f (x i) (x j) -
        (β * N / 2) • ∑ i, deriv V (x i) • f (x i)) =
      (1 - β / 2) • betaEnsembleWeight V β N x • ∑ i, deriv f (x i) +
        (β / 2) • betaEnsembleWeight V β N x • ∑ i, ∑ j, dslope f (x i) (x j) -
        (β * N / 2) • betaEnsembleWeight V β N x • ∑ i, deriv V (x i) • f (x i) := fun x ↦ by
    rw [hpairs]
    module
  have hint : Integrable fun x : Fin N → ℝ ↦ betaEnsembleWeight V β N x •
      (∑ i, deriv f (x i) + (β / 2) • ∑ i, ∑ j ∈ univ.erase i, dslope f (x i) (x j) -
        (β * N / 2) • ∑ i, deriv V (x i) • f (x i)) := by
    simp_rw [hsplit]
    exact ((hI1.smul _).add (hI2.smul _)).sub (hI3.smul _)
  -- It suffices to show that the integral of the whole combination vanishes.
  suffices main : ∫ x, betaEnsembleWeight V β N x •
      (∑ i, deriv f (x i) + (β / 2) • ∑ i, ∑ j ∈ univ.erase i, dslope f (x i) (x j) -
        (β * N / 2) • ∑ i, deriv V (x i) • f (x i)) = 0 by
    have hJ1 : Integrable fun x : Fin N → ℝ ↦
        (1 - β / 2) • betaEnsembleWeight V β N x • ∑ i, deriv f (x i) := hI1.smul _
    have hJ2 : Integrable fun x : Fin N → ℝ ↦
        (β / 2) • betaEnsembleWeight V β N x • ∑ i, ∑ j, dslope f (x i) (x j) := hI2.smul _
    have hJ3 : Integrable fun x : Fin N → ℝ ↦
        (β * N / 2) • betaEnsembleWeight V β N x • ∑ i, deriv V (x i) • f (x i) := hI3.smul _
    simp_rw [hsplit] at main
    have hJ12 : Integrable fun x : Fin N → ℝ ↦
        (1 - β / 2) • betaEnsembleWeight V β N x • ∑ i, deriv f (x i) +
          (β / 2) • betaEnsembleWeight V β N x • ∑ i, ∑ j, dslope f (x i) (x j) :=
      hJ1.add hJ2
    rw [integral_sub hJ12 hJ3, integral_add hJ1 hJ2, integral_smul, integral_smul,
      integral_smul, sub_eq_zero] at main
    rw [← main, add_comm]
  -- This is the loop equation with the multiplier `1`.
  simpa using (integral_betaEnsembleWeight_smul_multiplier_loopEquation_real hβ hV hZ hf
    ⟨Cf, hCf⟩ ⟨Cf', hCf'⟩ hVf (Φ := fun _ ↦ 1) contDiff_const ⟨1, by simp⟩ ⟨0, by simp⟩).2

/-! ### The loop equation -/

/-- **The first loop equation** of a β-ensemble, for a test function `f` with values in a real
normed space that is bounded and continuously differentiable with bounded derivative.

The three integrals are the expectations of `∫ V' f dL`, of `∬ (f u - f v) / (u - v) dL dL` and of
`∫ f' dL`, where `L` is the empirical measure of the configuration.

Allowing vector values costs nothing in the proof, and makes the resolvent form the special case
`f u = (u - z)⁻¹` with values in `ℂ`. -/
theorem betaEnsemble_loopEquation_smul (hβ : 0 < β) (hV : ContDiff ℝ 1 V)
    (hZ : Integrable (betaEnsembleWeight V β N))
    {f : ℝ → E} (hf : ContDiff ℝ 1 f) (hf_bdd : ∃ C, ∀ u, ‖f u‖ ≤ C)
    (hf'_bdd : ∃ C, ∀ u, ‖deriv f u‖ ≤ C)
    (hVf : ∀ i, Integrable (fun x : Fin N → ℝ ↦ deriv V (x i) • f (x i)) (betaEnsemble V β N)) :
    ∫ x, (N : ℝ)⁻¹ • ∑ i, deriv V (x i) • f (x i) ∂(betaEnsemble V β N) =
      ∫ x, (N : ℝ)⁻¹ ^ 2 • ∑ i, ∑ j, dslope f (x i) (x j) ∂(betaEnsemble V β N) +
        ((2 / β - 1) * (N : ℝ)⁻¹) •
          ∫ x, (N : ℝ)⁻¹ • ∑ i, deriv f (x i) ∂(betaEnsemble V β N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hc : β * N / 2 ≠ 0 := div_ne_zero (mul_ne_zero hβ.ne' hN') two_ne_zero
  have key := integral_betaEnsembleWeight_smul_loopEquation hβ hV hZ hf hf_bdd hf'_bdd
    fun i ↦ (integrable_betaEnsemble_iff hV.continuous hβ.le hZ).mp (hVf i)
  -- Constants come out of integrals against the weight.
  have hsmul : ∀ (k : ℝ) (S : (Fin N → ℝ) → E),
      ∫ x, betaEnsembleWeight V β N x • k • S x = k • ∫ x, betaEnsembleWeight V β N x • S x :=
    fun k S ↦ by
      simp_rw [smul_comm (betaEnsembleWeight V β N _) k]
      exact integral_smul k _
  have hA : (∫ x, betaEnsembleWeight V β N x • ∑ i, deriv V (x i) • f (x i)) =
      (N : ℝ)⁻¹ • (∫ x, betaEnsembleWeight V β N x • ∑ i, ∑ j, dslope f (x i) (x j)) +
        ((2 / β - 1) * (N : ℝ)⁻¹) •
          (∫ x, betaEnsembleWeight V β N x • ∑ i, deriv f (x i)) := by
    have h := congrArg (fun v ↦ (β * N / 2)⁻¹ • v) key
    simp only [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_add] at h
    rw [h]
    congr 2 <;> field_simp
  simp only [integral_betaEnsemble hV.continuous hβ.le, hsmul]
  rw [hA]
  module

/-- **The first loop equation** of a β-ensemble, for a real test function `f` that is bounded and
continuously differentiable with bounded derivative.

The three integrals are the expectations of `∫ V' f dL`, of `∬ (f u - f v) / (u - v) dL dL` and of
`∫ f' dL`, where `L` is the empirical measure of the configuration. -/
theorem betaEnsemble_loopEquation (hβ : 0 < β) (hV : ContDiff ℝ 1 V)
    (hZ : Integrable (betaEnsembleWeight V β N))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf_bdd : ∃ C, ∀ u, |f u| ≤ C)
    (hf'_bdd : ∃ C, ∀ u, |deriv f u| ≤ C)
    (hVf : ∀ i, Integrable (fun x : Fin N → ℝ ↦ deriv V (x i) * f (x i)) (betaEnsemble V β N)) :
    ∫ x, (N : ℝ)⁻¹ * ∑ i, deriv V (x i) * f (x i) ∂(betaEnsemble V β N) =
      ∫ x, (N : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, dslope f (x i) (x j) ∂(betaEnsemble V β N) +
        (2 / β - 1) * (N : ℝ)⁻¹ * ∫ x, (N : ℝ)⁻¹ * ∑ i, deriv f (x i) ∂(betaEnsemble V β N) :=
  betaEnsemble_loopEquation_smul hβ hV hZ hf hf_bdd hf'_bdd hVf

/-- The mean force on the particles of a β-ensemble vanishes. This is the first loop equation for
the constant test function `1`, and serves as a sanity check of it. -/
theorem integral_sum_deriv_betaEnsemble_eq_zero (hβ : 0 < β) (hV : ContDiff ℝ 1 V)
    (hZ : Integrable (betaEnsembleWeight V β N))
    (hV' : ∀ i, Integrable (fun x : Fin N → ℝ ↦ deriv V (x i)) (betaEnsemble V β N)) :
    ∫ x, ∑ i, deriv V (x i) ∂(betaEnsemble V β N) = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hd : ∀ a b : ℝ, dslope (fun _ : ℝ ↦ (1 : ℝ)) a b = 0 := fun a b ↦ by
    by_cases hab : b = a
    · rw [hab, dslope_same]
      simp
    · rw [dslope_of_ne _ hab, slope_def_field]
      simp
  have h := betaEnsemble_loopEquation hβ hV hZ (f := fun _ ↦ (1 : ℝ)) contDiff_const
    ⟨1, fun u ↦ by simp⟩ ⟨0, fun u ↦ by simp⟩ (by simpa using hV')
  simpa [hd, integral_const_mul, hN.ne'] using h

/-- **The first loop equation in resolvent form.** With `s z = N⁻¹ ∑ i, (x i - z)⁻¹` the Stieltjes
transform of the empirical measure of the configuration, and `s' z = N⁻¹ ∑ i, (x i - z)⁻¹ ^ 2` its
derivative in `z`,

`𝔼 [s z ^ 2] + (2 / β - 1) * N⁻¹ * 𝔼 [s' z] + 𝔼 [N⁻¹ ∑ i, V' (x i) * (x i - z)⁻¹] = 0`

for every `z` off the real axis. This is Bourgade–Mody–Pain, equation (A.4). -/
theorem betaEnsemble_loopEquation_resolvent (hβ : 0 < β) (hV : ContDiff ℝ 1 V)
    (hZ : Integrable (betaEnsembleWeight V β N)) {z : ℂ} (hz : z.im ≠ 0)
    (hVz : ∀ i, Integrable (fun x : Fin N → ℝ ↦ ((deriv V (x i) : ℝ) : ℂ) * ((x i : ℂ) - z)⁻¹)
      (betaEnsemble V β N)) :
    ∫ x, ((N : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - z)⁻¹) ^ 2 ∂(betaEnsemble V β N) +
      ((2 / β - 1 : ℝ) : ℂ) * (N : ℂ)⁻¹ *
        ∫ x, (N : ℂ)⁻¹ * ∑ i, (((x i : ℂ) - z)⁻¹) ^ 2 ∂(betaEnsemble V β N) +
      ∫ x, (N : ℂ)⁻¹ * ∑ i, ((deriv V (x i) : ℝ) : ℂ) * ((x i : ℂ) - z)⁻¹ ∂(betaEnsemble V β N) =
      0 := by
  -- The resolvent `r u = (u - z)⁻¹` is a bounded test function with values in `ℂ`.
  set r : ℝ → ℂ := fun u ↦ ((u : ℂ) - z)⁻¹ with hr
  have hne : ∀ u : ℝ, (u : ℂ) - z ≠ 0 := Complex.ofReal_sub_ne_zero hz
  have hderiv : ∀ u : ℝ, HasDerivAt r (-(r u) ^ 2) u := fun u ↦ by
    refine ((((hasDerivAt_id u).ofReal_comp).sub_const z).inv (hne u)).congr_deriv ?_
    simp [hr, div_eq_mul_inv]
  have hcont : ContDiff ℝ 1 r := (Complex.ofRealCLM.contDiff.sub contDiff_const).inv hne
  have hbdd : ∀ u, ‖r u‖ ≤ |z.im|⁻¹ := Complex.norm_inv_ofReal_sub_le hz
  -- Its divided difference is `-r a * r b`, including on the diagonal.
  have hds : ∀ a b : ℝ, dslope r a b = -(r a * r b) := fun a b ↦ by
    by_cases hab : b = a
    · rw [hab, dslope_same, (hderiv a).deriv]
      ring
    · rw [dslope_of_ne _ hab, slope_def_module, Complex.real_smul]
      have h1 := hne a
      have h2 := hne b
      have h3 : (b : ℂ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
      simp only [hr, Complex.ofReal_inv, Complex.ofReal_sub]
      field_simp
      ring
  have key := betaEnsemble_loopEquation_smul hβ hV hZ hcont ⟨_, hbdd⟩
    ⟨|z.im|⁻¹ ^ 2, fun u ↦ by
      rw [(hderiv u).deriv, norm_neg, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbdd u) 2⟩
    fun i ↦ by simpa only [Complex.real_smul] using hVz i
  have h1 : ∀ x : Fin N → ℝ, (N : ℝ)⁻¹ ^ 2 • ∑ i, ∑ j, dslope r (x i) (x j) =
      -((N : ℂ)⁻¹ * ∑ i, r (x i)) ^ 2 := fun x ↦ by
    simp_rw [hds, sum_neg_distrib, ← sum_mul_sum, Complex.real_smul]
    push_cast
    ring
  have h2 : ∀ x : Fin N → ℝ, (N : ℝ)⁻¹ • ∑ i, deriv r (x i) =
      -((N : ℂ)⁻¹ * ∑ i, r (x i) ^ 2) := fun x ↦ by
    simp_rw [fun u ↦ (hderiv u).deriv, sum_neg_distrib, Complex.real_smul]
    push_cast
    ring
  have h3 : ∀ x : Fin N → ℝ, (N : ℝ)⁻¹ • ∑ i, deriv V (x i) • r (x i) =
      (N : ℂ)⁻¹ * ∑ i, ((deriv V (x i) : ℝ) : ℂ) * r (x i) := fun x ↦ by
    simp_rw [Complex.real_smul]
    push_cast
    rfl
  simp_rw [h1, h2, h3, integral_neg, Complex.real_smul] at key
  simp only [hr] at key
  push_cast at key ⊢
  linear_combination key

/-- **The first loop equation of the Gaussian β-ensemble**, exact for every `N ≠ 0`:

`𝔼 [s z ^ 2] + z * 𝔼 [s z] + 1 + (2 / β - 1) * N⁻¹ * 𝔼 [s' z] = 0`,

with `s z = N⁻¹ ∑ i, (x i - z)⁻¹` and `s' z = N⁻¹ ∑ i, (x i - z)⁻¹ ^ 2`. At `β = 2` the last term
vanishes by the factor `1 - 2 / β` in Bourgade–Mody–Pain, (A.4). At `β = 1`, compare
Anderson–Guionnet–Zeitouni, (2.4.5), with unscaled diagonal variance `2`.

The hypothesis `N ≠ 0` is needed: for `N = 0` every sum is empty and the left side is `1`. -/
theorem gaussianBetaEnsemble_loopEquation (hβ : 0 < β) (hN : N ≠ 0) {z : ℂ} (hz : z.im ≠ 0) :
    ∫ x, ((N : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - z)⁻¹) ^ 2 ∂(gaussianBetaEnsemble β N) +
      z * ∫ x, (N : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - z)⁻¹ ∂(gaussianBetaEnsemble β N) + 1 +
      ((2 / β - 1 : ℝ) : ℂ) * (N : ℂ)⁻¹ *
        ∫ x, (N : ℂ)⁻¹ * ∑ i, (((x i : ℂ) - z)⁻¹) ^ 2 ∂(gaussianBetaEnsemble β N) =
      0 := by
  have hconf := isConfiningPotential_sq_div_two
  have hZ := integrable_betaEnsembleWeight hconf hβ N
  have := isProbabilityMeasure_betaEnsemble hconf hβ N
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hderiv : ∀ u : ℝ, deriv (fun x : ℝ ↦ x ^ 2 / 2) u = u := fun u ↦ by
    rw [((hasDerivAt_pow 2 u).div_const 2).deriv]
    norm_num
  -- The resolvent is bounded and continuous, hence integrable.
  have hint : ∀ i : Fin N,
      Integrable (fun x : Fin N → ℝ ↦ ((x i : ℂ) - z)⁻¹) (gaussianBetaEnsemble β N) := fun i ↦
    Integrable.of_bound
      (((Complex.continuous_ofReal.comp (continuous_apply i)).sub continuous_const).inv₀
        fun x : Fin N → ℝ ↦ Complex.ofReal_sub_ne_zero hz (x i)).aestronglyMeasurable
      |z.im|⁻¹ (Filter.Eventually.of_forall fun x ↦ Complex.norm_inv_ofReal_sub_le hz (x i))
  have hS : Integrable (fun x : Fin N → ℝ ↦ (N : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - z)⁻¹)
      (gaussianBetaEnsemble β N) :=
    (integrable_finsetSum _ fun i _ ↦ hint i).const_mul _
  -- Since `V' u = u`, the potential term is `1 + z * s`.
  have hmul : ∀ u : ℝ, (u : ℂ) * ((u : ℂ) - z)⁻¹ = 1 + z * ((u : ℂ) - z)⁻¹ := fun u ↦ by
    have h := Complex.ofReal_sub_ne_zero hz u
    field_simp
    ring
  have hpt : ∀ x : Fin N → ℝ, (N : ℂ)⁻¹ * ∑ i, (1 + z * ((x i : ℂ) - z)⁻¹) =
      1 + z * ((N : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - z)⁻¹) := fun x ↦ by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      ← mul_sum, mul_add, inv_mul_cancel₀ hN', mul_left_comm]
  have h3 : ∫ x, (N : ℂ)⁻¹ * ∑ i, ((deriv (fun x : ℝ ↦ x ^ 2 / 2) (x i) : ℝ) : ℂ) *
        ((x i : ℂ) - z)⁻¹ ∂(gaussianBetaEnsemble β N) =
      1 + z * ∫ x, (N : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - z)⁻¹ ∂(gaussianBetaEnsemble β N) := by
    simp_rw [hderiv, hmul, hpt]
    rw [integral_add (integrable_const _) (hS.const_mul z), integral_const_mul, integral_const]
    simp
  have hV : ContDiff ℝ 1 fun x : ℝ ↦ x ^ 2 / 2 := (contDiff_id.pow 2).div_const 2
  have h := betaEnsemble_loopEquation_resolvent hβ hV hZ hz fun i ↦ by
    simp_rw [hderiv, hmul]
    exact (integrable_const _).add ((hint i).const_mul z)
  rw [h3] at h
  linear_combination h

/-- **The first loop equation of the Gaussian β-ensemble, for the Stieltjes transform** of the
empirical measure `L` of the particles: with `s = resolventTransform L`,

`𝔼 [s z ^ 2] + z * 𝔼 [s z] + 1 + (2 / β - 1) * N⁻¹ * 𝔼 [s' z] = 0`.

This is `gaussianBetaEnsemble_loopEquation` with the sums over the particles read as integrals
against their empirical measure. -/
theorem gaussianBetaEnsemble_loopEquation_resolventTransform (hβ : 0 < β) (hN : N ≠ 0) {z : ℂ}
    (hz : z.im ≠ 0) :
    ∫ x, resolventTransform (Measure.empirical x) z ^ 2 ∂(gaussianBetaEnsemble β N) +
      z * ∫ x, resolventTransform (Measure.empirical x) z ∂(gaussianBetaEnsemble β N) + 1 +
      ((2 / β - 1 : ℝ) : ℂ) * (N : ℂ)⁻¹ *
        ∫ x, deriv (resolventTransform (Measure.empirical x)) z ∂(gaussianBetaEnsemble β N) =
      0 := by
  have hderiv : ∀ x : Fin N → ℝ, deriv (resolventTransform (Measure.empirical x)) z =
      (N : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - z)⁻¹ ^ 2 := fun x ↦ by
    rw [(hasDerivAt_resolventTransform_of_im_ne_zero _ hz).deriv, Measure.integral_empirical,
      Fintype.card_fin, Complex.real_smul]
    push_cast
    rfl
  simp_rw [hderiv, resolventTransform_empirical, Fintype.card_fin]
  exact gaussianBetaEnsemble_loopEquation hβ hN hz

/-! ### The loop equation with a multiplier, and the equations of higher rank -/

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]

/-- The divided difference of a constant multiple. -/
theorem _root_.dslope_const_smul (c : 𝕜) {f : ℝ → E} (hf : Differentiable ℝ f) (a b : ℝ) :
    dslope (fun u ↦ c • f u) a b = c • dslope f a b := by
  rcases eq_or_ne b a with rfl | hab
  · rw [dslope_same, dslope_same]
    exact deriv_const_smul _ (hf b)
  · rw [dslope_of_ne _ hab, dslope_of_ne _ hab, slope_def_module, slope_def_module, ← smul_sub,
      smul_comm]

/-- **The loop equation with a multiplier, against the weight**, for a multiplier with real or
complex values. -/
theorem integral_betaEnsembleWeight_smul_multiplier_loopEquation (hβ : 0 < β)
    (hV : ContDiff ℝ 1 V)
    (hZ : Integrable (betaEnsembleWeight V β N)) {f : ℝ → E} (hf : ContDiff ℝ 1 f)
    (hf_bdd : ∃ C, ∀ u, ‖f u‖ ≤ C) (hf'_bdd : ∃ C, ∀ u, ‖deriv f u‖ ≤ C)
    (hVf : ∀ i, Integrable fun x : Fin N → ℝ ↦
      betaEnsembleWeight V β N x • deriv V (x i) • f (x i))
    {Φ : (Fin N → ℝ) → 𝕜} (hΦ : ContDiff ℝ 1 Φ) (hΦ_bdd : ∃ C, ∀ x, ‖Φ x‖ ≤ C)
    (hΦ'_bdd : ∃ C, ∀ x i, ‖fderiv ℝ Φ x (Pi.single i 1)‖ ≤ C) :
    Integrable (fun x : Fin N → ℝ ↦ betaEnsembleWeight V β N x •
      (Φ x • (∑ i, deriv f (x i) + (β / 2) • ∑ i, ∑ j ∈ univ.erase i, dslope f (x i) (x j) -
          (β * N / 2) • ∑ i, deriv V (x i) • f (x i)) +
        ∑ i, fderiv ℝ Φ x (Pi.single i 1) • f (x i))) ∧
    ∫ x, betaEnsembleWeight V β N x •
      (Φ x • (∑ i, deriv f (x i) + (β / 2) • ∑ i, ∑ j ∈ univ.erase i, dslope f (x i) (x j) -
          (β * N / 2) • ∑ i, deriv V (x i) • f (x i)) +
        ∑ i, fderiv ℝ Φ x (Pi.single i 1) • f (x i)) = 0 := by
  obtain ⟨Cf, hCf⟩ := hf_bdd
  obtain ⟨Cf', hCf'⟩ := hf'_bdd
  obtain ⟨CΦ, hCΦ⟩ := hΦ_bdd
  obtain ⟨CΦ', hCΦ'⟩ := hΦ'_bdd
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
    rw [RCLike.norm_I]
    split_ifs <;> norm_num
  -- real and imaginary parts of the multiplier
  have hre : ContDiff ℝ 1 fun x ↦ RCLike.re (Φ x) := (RCLike.reCLM (K := 𝕜)).contDiff.comp hΦ
  have him : ContDiff ℝ 1 fun x ↦ RCLike.im (Φ x) := (RCLike.imCLM (K := 𝕜)).contDiff.comp hΦ
  have hdre : ∀ x v, fderiv ℝ (fun x ↦ RCLike.re (Φ x)) x v = RCLike.re (fderiv ℝ Φ x v) :=
    fun x v ↦ by
      have h : fderiv ℝ (fun x ↦ RCLike.re (Φ x)) x = _ :=
        ((RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp x
          (hΦ.differentiable one_ne_zero x).hasFDerivAt).fderiv
      rw [h]
      rfl
  have hdim : ∀ x v, fderiv ℝ (fun x ↦ RCLike.im (Φ x)) x v = RCLike.im (fderiv ℝ Φ x v) :=
    fun x v ↦ by
      have h : fderiv ℝ (fun x ↦ RCLike.im (Φ x)) x = _ :=
        ((RCLike.imCLM (K := 𝕜)).hasFDerivAt.comp x
          (hΦ.differentiable one_ne_zero x).hasFDerivAt).fderiv
      rw [h]
      rfl
  -- the test function multiplied by `I`
  have hf2 : ContDiff ℝ 1 fun u ↦ (RCLike.I : 𝕜) • f u := hf.const_smul _
  have hdf2 : ∀ u, deriv (fun u ↦ (RCLike.I : 𝕜) • f u) u = (RCLike.I : 𝕜) • deriv f u :=
    fun u ↦ deriv_const_smul _ (hf.differentiable one_ne_zero u)
  have hnI : ∀ v : E, ‖(RCLike.I : 𝕜) • v‖ ≤ ‖v‖ := fun v ↦ by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hI
  have h1 := integral_betaEnsembleWeight_smul_multiplier_loopEquation_real hβ hV hZ hf ⟨Cf, hCf⟩
    ⟨Cf', hCf'⟩ hVf hre
    ⟨CΦ, fun x ↦ (RCLike.abs_re_le_norm _).trans (hCΦ x)⟩
    ⟨CΦ', fun x i ↦ by rw [hdre]; exact (RCLike.abs_re_le_norm _).trans (hCΦ' x i)⟩
  have h2 := integral_betaEnsembleWeight_smul_multiplier_loopEquation_real hβ hV hZ hf2
    ⟨Cf, fun u ↦ (hnI _).trans (hCf u)⟩
    ⟨Cf', fun u ↦ by rw [hdf2]; exact (hnI _).trans (hCf' u)⟩
    (fun i ↦ ((hVf i).smul (RCLike.I : 𝕜)).congr (ae_of_all _ fun x ↦ by
      simp only [Pi.smul_apply]
      rw [smul_comm (RCLike.I : 𝕜), smul_comm (RCLike.I : 𝕜)])) him
    ⟨CΦ, fun x ↦ (RCLike.abs_im_le_norm _).trans (hCΦ x)⟩
    ⟨CΦ', fun x i ↦ by rw [hdim]; exact (RCLike.abs_im_le_norm _).trans (hCΦ' x i)⟩
  -- a scalar is its real part plus `I` times its imaginary part
  have hc : ∀ (c : 𝕜) (v : E), c • v = RCLike.re c • v + RCLike.im c • (RCLike.I : 𝕜) • v :=
    fun c v ↦ by
      conv_lhs => rw [← RCLike.re_add_im c]
      rw [add_smul, mul_smul]
      congr 1
      · exact algebraMap_smul 𝕜 _ v
      · exact algebraMap_smul 𝕜 _ _
  have key : ∀ x : Fin N → ℝ, betaEnsembleWeight V β N x •
      (Φ x • (∑ i, deriv f (x i) + (β / 2) • ∑ i, ∑ j ∈ univ.erase i, dslope f (x i) (x j) -
          (β * N / 2) • ∑ i, deriv V (x i) • f (x i)) +
        ∑ i, fderiv ℝ Φ x (Pi.single i 1) • f (x i)) =
      betaEnsembleWeight V β N x •
        (RCLike.re (Φ x) • (∑ i, deriv f (x i) +
            (β / 2) • ∑ i, ∑ j ∈ univ.erase i, dslope f (x i) (x j) -
            (β * N / 2) • ∑ i, deriv V (x i) • f (x i)) +
          ∑ i, fderiv ℝ (fun x ↦ RCLike.re (Φ x)) x (Pi.single i 1) • f (x i)) +
      betaEnsembleWeight V β N x •
        (RCLike.im (Φ x) • (∑ i, deriv (fun u ↦ (RCLike.I : 𝕜) • f u) (x i) +
            (β / 2) • ∑ i, ∑ j ∈ univ.erase i,
              dslope (fun u ↦ (RCLike.I : 𝕜) • f u) (x i) (x j) -
            (β * N / 2) • ∑ i, deriv V (x i) • (RCLike.I : 𝕜) • f (x i)) +
          ∑ i, fderiv ℝ (fun x ↦ RCLike.im (Φ x)) x (Pi.single i 1) •
            (RCLike.I : 𝕜) • f (x i)) := fun x ↦ by
    rw [← smul_add]
    congr 1
    simp only [hdf2, dslope_const_smul _ (hf.differentiable one_ne_zero), hdre, hdim]
    have hT : ∑ i, (RCLike.I : 𝕜) • deriv f (x i) +
        (β / 2) • ∑ i, ∑ j ∈ univ.erase i, (RCLike.I : 𝕜) • dslope f (x i) (x j) -
        (β * N / 2) • ∑ i, deriv V (x i) • (RCLike.I : 𝕜) • f (x i) =
        (RCLike.I : 𝕜) • (∑ i, deriv f (x i) +
          (β / 2) • ∑ i, ∑ j ∈ univ.erase i, dslope f (x i) (x j) -
          (β * N / 2) • ∑ i, deriv V (x i) • f (x i)) := by
      simp only [smul_sub, smul_add, smul_sum, smul_comm (RCLike.I : 𝕜)]
    rw [hT, hc (Φ x)]
    simp only [fun i ↦ hc (fderiv ℝ Φ x (Pi.single i 1)) (f (x i)), sum_add_distrib]
    abel
  simp_rw [key]
  refine ⟨h1.1.add h2.1, ?_⟩
  rw [integral_add h1.1 h2.1, h1.2, h2.2, add_zero]

/-- **The loop equation with a multiplier**: the first loop equation with every integrand
multiplied by a function `Φ` of the configuration, and one more term, which contains the partial
derivatives `∂ᵢ Φ = fderiv ℝ Φ x (Pi.single i 1)`. Here `Φ` has real or complex values, is
continuously differentiable and bounded, and has bounded partial derivatives. It is not assumed
symmetric in the particles.

With `L` the empirical measure of the configuration, the equation reads

`𝔼 [Φ ∫ V' f dL] = 𝔼 [Φ ∬ (f u - f v) / (u - v) dL dL] + (2 / β - 1) * N⁻¹ * 𝔼 [Φ ∫ f' dL]`
`  + 2 / β * N⁻¹ * 𝔼 [N⁻¹ ∑ i, ∂ᵢ Φ • f (x i)]`. -/
theorem betaEnsemble_loopEquation_smul_multiplier (hβ : 0 < β) (hV : ContDiff ℝ 1 V)
    (hZ : Integrable (betaEnsembleWeight V β N))
    {f : ℝ → E} (hf : ContDiff ℝ 1 f) (hf_bdd : ∃ C, ∀ u, ‖f u‖ ≤ C)
    (hf'_bdd : ∃ C, ∀ u, ‖deriv f u‖ ≤ C)
    (hVf : ∀ i, Integrable (fun x : Fin N → ℝ ↦ deriv V (x i) • f (x i)) (betaEnsemble V β N))
    {Φ : (Fin N → ℝ) → 𝕜} (hΦ : ContDiff ℝ 1 Φ) (hΦ_bdd : ∃ C, ∀ x, ‖Φ x‖ ≤ C)
    (hΦ'_bdd : ∃ C, ∀ x i, ‖fderiv ℝ Φ x (Pi.single i 1)‖ ≤ C) :
    ∫ x, Φ x • (N : ℝ)⁻¹ • ∑ i, deriv V (x i) • f (x i) ∂(betaEnsemble V β N) =
      ∫ x, Φ x • (N : ℝ)⁻¹ ^ 2 • ∑ i, ∑ j, dslope f (x i) (x j) ∂(betaEnsemble V β N) +
        ((2 / β - 1) * (N : ℝ)⁻¹) •
          ∫ x, Φ x • (N : ℝ)⁻¹ • ∑ i, deriv f (x i) ∂(betaEnsemble V β N) +
        (2 / β * (N : ℝ)⁻¹) •
          ∫ x, (N : ℝ)⁻¹ • ∑ i, fderiv ℝ Φ x (Pi.single i 1) • f (x i)
            ∂(betaEnsemble V β N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hVf' := fun i ↦ (integrable_betaEnsemble_iff hV.continuous hβ.le hZ).mp (hVf i)
  obtain ⟨hint, key⟩ := integral_betaEnsembleWeight_smul_multiplier_loopEquation hβ hV hZ hf
    hf_bdd hf'_bdd hVf' hΦ hΦ_bdd hΦ'_bdd
  obtain ⟨Cf, hCf⟩ := hf_bdd
  obtain ⟨Cf', hCf'⟩ := hf'_bdd
  obtain ⟨CΦ, hCΦ⟩ := hΦ_bdd
  obtain ⟨CΦ', hCΦ'⟩ := hΦ'_bdd
  have hΦc : Continuous Φ := hΦ.continuous
  -- Bounded strongly measurable functions are integrable against the weight.
  have hbdd : ∀ {Ψ : (Fin N → ℝ) → E} (C : ℝ), AEStronglyMeasurable Ψ volume →
      (∀ x, ‖Ψ x‖ ≤ C) → Integrable fun x ↦ betaEnsembleWeight V β N x • Ψ x :=
    fun C hΨ hC ↦ hZ.smul_of_top_left (memLp_top_of_bound hΨ C (ae_of_all _ hC))
  -- A bounded continuous multiplier keeps integrability against the weight.
  have hmul : ∀ {Ψ : (Fin N → ℝ) → E}, Integrable (fun x ↦ betaEnsembleWeight V β N x • Ψ x) →
      Integrable fun x ↦ betaEnsembleWeight V β N x • Φ x • Ψ x := fun {Ψ} hΨ ↦ by
    simp_rw [smul_comm (betaEnsembleWeight V β N _) (Φ _)]
    exact hΨ.bdd_smul CΦ hΦc.aestronglyMeasurable (ae_of_all _ hCΦ)
  have hI1 : Integrable fun x : Fin N → ℝ ↦
      betaEnsembleWeight V β N x • Φ x • ∑ i, deriv f (x i) := by
    refine hmul ?_
    simp_rw [smul_sum]
    exact integrable_finsetSum _ fun i _ ↦ hbdd Cf'
      ((hf.continuous_deriv le_rfl).comp (continuous_apply i)).aestronglyMeasurable
      fun x ↦ hCf' _
  have hI2 : Integrable fun x : Fin N → ℝ ↦
      betaEnsembleWeight V β N x • Φ x • ∑ i, ∑ j, dslope f (x i) (x j) := by
    refine hmul ?_
    simp_rw [smul_sum]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hbdd Cf'
      (stronglyMeasurable_dslope_apply hf i j).aestronglyMeasurable
      fun x ↦ norm_dslope_le (hf.differentiable one_ne_zero) hCf' _ _
  have hI3 : Integrable fun x : Fin N → ℝ ↦
      betaEnsembleWeight V β N x • Φ x • ∑ i, deriv V (x i) • f (x i) := by
    refine hmul ?_
    simp_rw [smul_sum]
    exact integrable_finsetSum _ fun i _ ↦ hVf' i
  have hI4 : Integrable fun x : Fin N → ℝ ↦
      betaEnsembleWeight V β N x • ∑ i, fderiv ℝ Φ x (Pi.single i 1) • f (x i) := by
    simp_rw [smul_sum]
    refine integrable_finsetSum _ fun i _ ↦ hbdd (CΦ' * Cf)
      ((((hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const).smul
        (hf.continuous.comp (continuous_apply i))).aestronglyMeasurable) fun x ↦ ?_
    rw [norm_smul]
    exact mul_le_mul (hCΦ' x i) (hCf _) (norm_nonneg _) ((norm_nonneg _).trans (hCΦ' x i))
  -- The sum over pairs `i ≠ j` is the sum over all pairs minus the diagonal.
  have hpairs : ∀ x : Fin N → ℝ, ∑ i, ∑ j ∈ univ.erase i, dslope f (x i) (x j) =
      ∑ i, ∑ j, dslope f (x i) (x j) - ∑ i, deriv f (x i) := fun x ↦ by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_erase_eq_sub (mem_univ i), dslope_same]
  have hsplit : ∀ x : Fin N → ℝ, betaEnsembleWeight V β N x •
      (Φ x • (∑ i, deriv f (x i) + (β / 2) • ∑ i, ∑ j ∈ univ.erase i, dslope f (x i) (x j) -
          (β * N / 2) • ∑ i, deriv V (x i) • f (x i)) +
        ∑ i, fderiv ℝ Φ x (Pi.single i 1) • f (x i)) =
      (1 - β / 2) • betaEnsembleWeight V β N x • Φ x • ∑ i, deriv f (x i) +
        (β / 2) • betaEnsembleWeight V β N x • Φ x • ∑ i, ∑ j, dslope f (x i) (x j) -
        (β * N / 2) • betaEnsembleWeight V β N x • Φ x • ∑ i, deriv V (x i) • f (x i) +
        betaEnsembleWeight V β N x • ∑ i, fderiv ℝ Φ x (Pi.single i 1) • f (x i) := fun x ↦ by
    rw [hpairs]
    simp only [smul_add, smul_sub, smul_comm (Φ x) (β / 2), smul_comm (Φ x) (β * N / 2),
      smul_comm (betaEnsembleWeight V β N x) (β / 2),
      smul_comm (betaEnsembleWeight V β N x) (β * N / 2)]
    module
  simp_rw [hsplit] at key
  have hJ1 : Integrable fun x : Fin N → ℝ ↦
      (1 - β / 2) • betaEnsembleWeight V β N x • Φ x • ∑ i, deriv f (x i) := hI1.smul _
  have hJ2 : Integrable fun x : Fin N → ℝ ↦
      (β / 2) • betaEnsembleWeight V β N x • Φ x • ∑ i, ∑ j, dslope f (x i) (x j) := hI2.smul _
  have hJ3 : Integrable fun x : Fin N → ℝ ↦
      (β * N / 2) • betaEnsembleWeight V β N x • Φ x • ∑ i, deriv V (x i) • f (x i) :=
    hI3.smul _
  have hJ12 : Integrable fun x : Fin N → ℝ ↦
      (1 - β / 2) • betaEnsembleWeight V β N x • Φ x • ∑ i, deriv f (x i) +
        (β / 2) • betaEnsembleWeight V β N x • Φ x • ∑ i, ∑ j, dslope f (x i) (x j) :=
    hJ1.add hJ2
  have hJ123 : Integrable fun x : Fin N → ℝ ↦
      (1 - β / 2) • betaEnsembleWeight V β N x • Φ x • ∑ i, deriv f (x i) +
        (β / 2) • betaEnsembleWeight V β N x • Φ x • ∑ i, ∑ j, dslope f (x i) (x j) -
        (β * N / 2) • betaEnsembleWeight V β N x • Φ x • ∑ i, deriv V (x i) • f (x i) :=
    hJ12.sub hJ3
  rw [integral_add hJ123 hI4, integral_sub hJ12 hJ3, integral_add hJ1 hJ2, integral_smul,
    integral_smul, integral_smul] at key
  -- Constants come out of integrals against the weight.
  have hsmul : ∀ (k : ℝ) (S : (Fin N → ℝ) → E),
      ∫ x, betaEnsembleWeight V β N x • k • S x = k • ∫ x, betaEnsembleWeight V β N x • S x :=
    fun k S ↦ by
      simp_rw [smul_comm (betaEnsembleWeight V β N _) k]
      exact integral_smul k _
  simp only [integral_betaEnsemble hV.continuous hβ.le, smul_comm (Φ _) ((N : ℝ)⁻¹),
    smul_comm (Φ _) ((N : ℝ)⁻¹ ^ 2), hsmul]
  have hA : (∫ x, betaEnsembleWeight V β N x • Φ x • ∑ i, deriv V (x i) • f (x i)) =
      (N : ℝ)⁻¹ • (∫ x, betaEnsembleWeight V β N x • Φ x • ∑ i, ∑ j, dslope f (x i) (x j)) +
        ((2 / β - 1) * (N : ℝ)⁻¹) •
          (∫ x, betaEnsembleWeight V β N x • Φ x • ∑ i, deriv f (x i)) +
        (2 / β * (N : ℝ)⁻¹) •
          ∫ x, betaEnsembleWeight V β N x • ∑ i, fderiv ℝ Φ x (Pi.single i 1) • f (x i) := by
    have hc : β * N / 2 ≠ 0 := div_ne_zero (mul_ne_zero hβ.ne' hN') two_ne_zero
    have h := congrArg (fun v ↦ (β * N / 2)⁻¹ • v) key
    simp only [smul_zero, smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul] at h
    rw [sub_add_eq_add_sub, sub_eq_zero] at h
    rw [← h]
    have e1 : (β * N / 2)⁻¹ * (1 - β / 2) = (2 / β - 1) * (N : ℝ)⁻¹ := by field_simp
    have e2 : (β * N / 2)⁻¹ * (β / 2) = (N : ℝ)⁻¹ := by field_simp
    have e3 : (β * N / 2)⁻¹ = 2 / β * (N : ℝ)⁻¹ := by field_simp
    rw [e1, e2, ← e3]
    abel
  rw [hA]
  module

/-! ### Products of linear statistics -/

omit [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] in
/-- A constant multiple of a linear statistic of the configuration is continuously
differentiable. -/
theorem contDiff_mul_sum_apply (c : 𝕜) {g : ℝ → 𝕜} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 fun x : Fin N → ℝ ↦ c * ∑ j, g (x j) :=
  contDiff_const.mul (ContDiff.sum fun j _ ↦ hg.comp (contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) j))

omit [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] in
/-- The partial derivative of a constant multiple of a linear statistic. -/
theorem fderiv_mul_sum_apply_single (c : 𝕜) {g : ℝ → 𝕜} (hg : Differentiable ℝ g)
    (x : Fin N → ℝ) (i : Fin N) :
    fderiv ℝ (fun x : Fin N → ℝ ↦ c * ∑ j, g (x j)) x (Pi.single i 1) = c * deriv g (x i) := by
  have h : HasFDerivAt (fun x : Fin N → ℝ ↦ c * ∑ j, g (x j))
      (c • ∑ j, (fderiv ℝ g (x j)).comp (ContinuousLinearMap.proj j)) x := by
    refine HasFDerivAt.const_mul ?_ c
    have h := HasFDerivAt.sum (u := univ) (A := fun j (x : Fin N → ℝ) ↦ g (x j))
      (fun j _ ↦ (hg (x j)).hasFDerivAt.comp x (hasFDerivAt_apply j x))
    convert h using 1
    ext y
    simp
  rw [h.fderiv]
  simp [Pi.single_apply]

variable {ι : Type*} [DecidableEq ι]

omit [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] in
/-- The partial derivative of a product of linear statistics. -/
theorem fderiv_prod_mul_sum_apply_single (s : Finset ι) (c : 𝕜) {g : ι → ℝ → 𝕜}
    (hg : ∀ k ∈ s, ContDiff ℝ 1 (g k)) (x : Fin N → ℝ) (i : Fin N) :
    fderiv ℝ (fun x : Fin N → ℝ ↦ ∏ k ∈ s, c * ∑ j, g k (x j)) x (Pi.single i 1) =
      ∑ k ∈ s, (∏ l ∈ s.erase k, c * ∑ j, g l (x j)) * (c * deriv (g k) (x i)) := by
  have h : fderiv ℝ (fun x : Fin N → ℝ ↦ ∏ k ∈ s, c * ∑ j, g k (x j)) x = _ :=
    fderiv_finsetProd (g := fun k (x : Fin N → ℝ) ↦ c * ∑ j, g k (x j)) fun k hk ↦
      (contDiff_mul_sum_apply c (hg k hk)).differentiable one_ne_zero x
  rw [h]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun k hk ↦ by
    rw [fderiv_mul_sum_apply_single c ((hg k hk).differentiable one_ne_zero)]

/-- **The loop equations of higher rank**, in moment form: the first loop equation with every
integrand multiplied by a product of linear statistics `N⁻¹ ∑ j, g k (x j)`, and one more term for
each factor, in which that factor is replaced by `N⁻¹ ∑ i, (g k)' (x i) • f (x i)`.

This is the identity in the proof of Lemma 4.17 of Guionnet's lecture notes, before it is
linearized around the equilibrium measure. -/
theorem betaEnsemble_loopEquation_smul_prod (hβ : 0 < β) (hV : ContDiff ℝ 1 V)
    (hZ : Integrable (betaEnsembleWeight V β N))
    {f : ℝ → E} (hf : ContDiff ℝ 1 f) (hf_bdd : ∃ C, ∀ u, ‖f u‖ ≤ C)
    (hf'_bdd : ∃ C, ∀ u, ‖deriv f u‖ ≤ C)
    (hVf : ∀ i, Integrable (fun x : Fin N → ℝ ↦ deriv V (x i) • f (x i)) (betaEnsemble V β N))
    (s : Finset ι) {g : ι → ℝ → 𝕜} (hg : ∀ k ∈ s, ContDiff ℝ 1 (g k))
    (hg_bdd : ∀ k ∈ s, ∃ C, ∀ u, ‖g k u‖ ≤ C)
    (hg'_bdd : ∀ k ∈ s, ∃ C, ∀ u, ‖deriv (g k) u‖ ≤ C) :
    ∫ x, (∏ k ∈ s, (N : 𝕜)⁻¹ * ∑ j, g k (x j)) • (N : ℝ)⁻¹ • ∑ i, deriv V (x i) • f (x i)
        ∂(betaEnsemble V β N) =
      ∫ x, (∏ k ∈ s, (N : 𝕜)⁻¹ * ∑ j, g k (x j)) •
          (N : ℝ)⁻¹ ^ 2 • ∑ i, ∑ j, dslope f (x i) (x j) ∂(betaEnsemble V β N) +
        ((2 / β - 1) * (N : ℝ)⁻¹) •
          ∫ x, (∏ k ∈ s, (N : 𝕜)⁻¹ * ∑ j, g k (x j)) • (N : ℝ)⁻¹ • ∑ i, deriv f (x i)
            ∂(betaEnsemble V β N) +
        (2 / β * (N : ℝ)⁻¹ ^ 2) • ∑ k ∈ s,
          ∫ x, (∏ l ∈ s.erase k, (N : 𝕜)⁻¹ * ∑ j, g l (x j)) •
            (N : ℝ)⁻¹ • ∑ i, deriv (g k) (x i) • f (x i) ∂(betaEnsemble V β N) := by
  choose! C hC using hg_bdd
  choose! C' hC' using hg'_bdd
  obtain ⟨Cf, hCf⟩ := hf_bdd
  set c : 𝕜 := (N : 𝕜)⁻¹ with hc
  -- each factor is bounded
  have hfac : ∀ k ∈ s, ∀ x : Fin N → ℝ, ‖c * ∑ j, g k (x j)‖ ≤ ‖c‖ * (N * C k) :=
    fun k hk x ↦ by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖∑ j, g k (x j)‖ ≤ ∑ _j : Fin N, C k :=
            (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ hC k hk _)
        _ = N * C k := by simp
  have hprod : ∀ t ⊆ s, ∀ x : Fin N → ℝ,
      ‖∏ k ∈ t, c * ∑ j, g k (x j)‖ ≤ ∏ k ∈ t, ‖c‖ * (N * C k) := fun t ht x ↦
    (Finset.norm_prod_le _ _).trans
      (prod_le_prod₀ (fun k _ ↦ norm_nonneg _) fun k hk ↦ hfac k (ht hk) x)
  have hΦ : ContDiff ℝ 1 fun x : Fin N → ℝ ↦ ∏ k ∈ s, c * ∑ j, g k (x j) :=
    contDiff_prod fun k hk ↦ contDiff_mul_sum_apply c (hg k hk)
  have key := betaEnsemble_loopEquation_smul_multiplier hβ hV hZ hf ⟨Cf, hCf⟩ hf'_bdd hVf hΦ
    ⟨_, hprod s subset_rfl⟩
    ⟨∑ k ∈ s, (∏ l ∈ s.erase k, ‖c‖ * (N * C l)) * (‖c‖ * C' k), fun x i ↦ by
      rw [fderiv_prod_mul_sum_apply_single s c hg]
      refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
      rw [norm_mul, norm_mul]
      exact mul_le_mul (hprod _ (erase_subset k s) x)
        (mul_le_mul_of_nonneg_left (hC' k hk _) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (prod_nonneg fun l hl ↦ (norm_nonneg _).trans (hfac l (mem_of_mem_erase hl) x))⟩
  rw [key]
  congr 1
  -- the last term
  have hterm : ∀ x : Fin N → ℝ, (N : ℝ)⁻¹ • ∑ i,
      fderiv ℝ (fun x : Fin N → ℝ ↦ ∏ k ∈ s, c * ∑ j, g k (x j)) x (Pi.single i 1) • f (x i) =
      (N : ℝ)⁻¹ • ∑ k ∈ s, (∏ l ∈ s.erase k, c * ∑ j, g l (x j)) •
        (N : ℝ)⁻¹ • ∑ i, deriv (g k) (x i) • f (x i) := fun x ↦ by
    congr 1
    simp_rw [fderiv_prod_mul_sum_apply_single s c hg, sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    simp_rw [smul_sum, mul_smul]
    refine sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [hc, ← RCLike.ofReal_natCast, ← RCLike.ofReal_inv, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  simp_rw [hterm]
  have hint : ∀ k ∈ s, Integrable (fun x : Fin N → ℝ ↦ (∏ l ∈ s.erase k, c * ∑ j, g l (x j)) •
      (N : ℝ)⁻¹ • ∑ i, deriv (g k) (x i) • f (x i)) (betaEnsemble V β N) := fun k hk ↦ by
    rw [integrable_betaEnsemble_iff hV.continuous hβ.le hZ]
    refine hZ.smul_of_top_left (memLp_top_of_bound ?_
      ((∏ l ∈ s.erase k, ‖c‖ * (N * C l)) * (|(N : ℝ)⁻¹| * (N * (C' k * Cf))))
      (ae_of_all _ fun x ↦ ?_))
    · refine (Continuous.smul ?_ (continuous_const.smul (continuous_finsetSum _ fun i _ ↦
        (((hg k hk).continuous_deriv le_rfl).comp (continuous_apply i)).smul
          (hf.continuous.comp (continuous_apply i))))).aestronglyMeasurable
      exact continuous_finsetProd _ fun l hl ↦ continuous_const.mul (continuous_finsetSum _
        fun j _ ↦ (hg l (mem_of_mem_erase hl)).continuous.comp (continuous_apply j))
    · rw [norm_smul, norm_smul, Real.norm_eq_abs]
      refine mul_le_mul (hprod _ (erase_subset k s) x) (mul_le_mul_of_nonneg_left ?_
        (abs_nonneg _)) (by positivity)
        (prod_nonneg fun l hl ↦ (norm_nonneg _).trans (hfac l (mem_of_mem_erase hl) x))
      calc ‖∑ i, deriv (g k) (x i) • f (x i)‖ ≤ ∑ _i : Fin N, C' k * Cf := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
            rw [norm_smul]
            exact mul_le_mul (hC' k hk _) (hCf _) (norm_nonneg _)
              ((norm_nonneg _).trans (hC' k hk 0))
        _ = N * (C' k * Cf) := by simp
  rw [integral_smul, integral_finsetSum _ hint, smul_smul]
  congr 1
  ring

end RCLike

/-! ### The equations of higher rank for real test functions and for resolvents -/

/-- The derivative of the resolvent `u ↦ (u - z)⁻¹` along the real line. -/
theorem _root_.Complex.hasDerivAt_inv_ofReal_sub {z : ℂ} (hz : z.im ≠ 0) (u : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ((u : ℂ) - z)⁻¹) (-(((u : ℂ) - z)⁻¹) ^ 2) u := by
  refine ((((hasDerivAt_id u).ofReal_comp).sub_const z).inv
    (Complex.ofReal_sub_ne_zero hz u)).congr_deriv ?_
  simp [div_eq_mul_inv]

/-- The resolvent `u ↦ (u - z)⁻¹` is continuously differentiable on the real line. -/
theorem _root_.Complex.contDiff_inv_ofReal_sub {z : ℂ} (hz : z.im ≠ 0) :
    ContDiff ℝ 1 fun u : ℝ ↦ ((u : ℂ) - z)⁻¹ :=
  (Complex.ofRealCLM.contDiff.sub contDiff_const).inv (Complex.ofReal_sub_ne_zero hz)

/-- The divided difference of the resolvent `r u = (u - z)⁻¹` is `-(r a * r b)`, also on the
diagonal. -/
theorem _root_.Complex.dslope_inv_ofReal_sub {z : ℂ} (hz : z.im ≠ 0) (a b : ℝ) :
    dslope (fun u : ℝ ↦ ((u : ℂ) - z)⁻¹) a b = -(((a : ℂ) - z)⁻¹ * ((b : ℂ) - z)⁻¹) := by
  by_cases hab : b = a
  · rw [hab, dslope_same, (Complex.hasDerivAt_inv_ofReal_sub hz a).deriv]
    ring
  · rw [dslope_of_ne _ hab, slope_def_module, Complex.real_smul]
    have h1 := Complex.ofReal_sub_ne_zero hz a
    have h2 := Complex.ofReal_sub_ne_zero hz b
    have h3 : (b : ℂ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
    simp only [Complex.ofReal_inv, Complex.ofReal_sub]
    field_simp
    ring

variable {ι : Type*} [DecidableEq ι]

/-- **The loop equations of higher rank**, for real functions: with `L` the empirical measure of
the configuration and `P = ∏ k ∈ s, ∫ g k dL`,

`𝔼 [P ∫ V' f dL] = 𝔼 [P ∬ (f u - f v) / (u - v) dL dL] + (2 / β - 1) * N⁻¹ * 𝔼 [P ∫ f' dL]`
`  + 2 / β * N⁻² * ∑ k ∈ s, 𝔼 [∫ (g k)' f dL * ∏ l ∈ s.erase k, ∫ g l dL]`.

For `s = ∅` this is the first loop equation. -/
theorem betaEnsemble_loopEquation_prod (hβ : 0 < β) (hV : ContDiff ℝ 1 V)
    (hZ : Integrable (betaEnsembleWeight V β N))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf_bdd : ∃ C, ∀ u, |f u| ≤ C)
    (hf'_bdd : ∃ C, ∀ u, |deriv f u| ≤ C)
    (hVf : ∀ i, Integrable (fun x : Fin N → ℝ ↦ deriv V (x i) * f (x i)) (betaEnsemble V β N))
    (s : Finset ι) {g : ι → ℝ → ℝ} (hg : ∀ k ∈ s, ContDiff ℝ 1 (g k))
    (hg_bdd : ∀ k ∈ s, ∃ C, ∀ u, |g k u| ≤ C)
    (hg'_bdd : ∀ k ∈ s, ∃ C, ∀ u, |deriv (g k) u| ≤ C) :
    ∫ x, (∏ k ∈ s, (N : ℝ)⁻¹ * ∑ j, g k (x j)) * ((N : ℝ)⁻¹ * ∑ i, deriv V (x i) * f (x i))
        ∂(betaEnsemble V β N) =
      ∫ x, (∏ k ∈ s, (N : ℝ)⁻¹ * ∑ j, g k (x j)) *
          ((N : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, dslope f (x i) (x j)) ∂(betaEnsemble V β N) +
        (2 / β - 1) * (N : ℝ)⁻¹ *
          ∫ x, (∏ k ∈ s, (N : ℝ)⁻¹ * ∑ j, g k (x j)) * ((N : ℝ)⁻¹ * ∑ i, deriv f (x i))
            ∂(betaEnsemble V β N) +
        2 / β * (N : ℝ)⁻¹ ^ 2 * ∑ k ∈ s,
          ∫ x, (∏ l ∈ s.erase k, (N : ℝ)⁻¹ * ∑ j, g l (x j)) *
            ((N : ℝ)⁻¹ * ∑ i, deriv (g k) (x i) * f (x i)) ∂(betaEnsemble V β N) :=
  betaEnsemble_loopEquation_smul_prod (𝕜 := ℝ) hβ hV hZ hf hf_bdd hf'_bdd hVf s hg hg_bdd hg'_bdd

/-- The divided difference of the Stieltjes transform `s z = N⁻¹ ∑ i, (x i - z)⁻¹` of the
empirical measure of a configuration. -/
theorem inv_mul_sum_inv_ofReal_sub_sub_div {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0)
    (hzw : z ≠ w) (x : Fin N → ℝ) :
    ((N : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - z)⁻¹ - (N : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - w)⁻¹) / (z - w) =
      (N : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - z)⁻¹ * ((x i : ℂ) - w)⁻¹ := by
  have hzw' : z - w ≠ 0 := sub_ne_zero.mpr hzw
  rw [← mul_sub, ← sum_sub_distrib, mul_div_assoc, sum_div]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  have h1 := Complex.ofReal_sub_ne_zero hz (x i)
  have h2 := Complex.ofReal_sub_ne_zero hw (x i)
  field_simp
  ring

/-- The derivative in `w` of `N⁻¹ ∑ i, (x i - z)⁻¹ * (x i - w)⁻¹`. -/
theorem hasDerivAt_inv_mul_sum_inv_mul_inv_ofReal_sub (z : ℂ) {w : ℂ} (hw : w.im ≠ 0)
    (x : Fin N → ℝ) :
    HasDerivAt (fun w : ℂ ↦ (N : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - z)⁻¹ * ((x i : ℂ) - w)⁻¹)
      ((N : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - z)⁻¹ * (((x i : ℂ) - w)⁻¹) ^ 2) w := by
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.const_mul _ ?_)
  have h := ((hasDerivAt_id w).const_sub (x i : ℂ)).inv (Complex.ofReal_sub_ne_zero hw (x i))
  refine h.congr_deriv ?_
  simp only [id_eq]
  field_simp

/-- **The loop equations of higher rank in resolvent form.** With
`s z = N⁻¹ ∑ i, (x i - z)⁻¹` the Stieltjes transform of the empirical measure of the configuration,
`s' z = N⁻¹ ∑ i, (x i - z)⁻¹ ^ 2` and `P = ∏ k ∈ s, s (w k)`,

`𝔼 [s z ^ 2 * P] + (2 / β - 1) * N⁻¹ * 𝔼 [s' z * P] + 𝔼 [N⁻¹ ∑ i, V' (x i) * (x i - z)⁻¹ * P]`
`  + 2 / β * N⁻² * ∑ k ∈ s, 𝔼 [N⁻¹ ∑ i, (x i - z)⁻¹ * (x i - w k)⁻¹ ^ 2 * ∏ l ∈ s.erase k, s (w l)]`
`  = 0`

for `z` and all the `w k` off the real axis. For `s = ∅` this is
`betaEnsemble_loopEquation_resolvent`.

For a nonempty product this is Bourgade–Mody–Pain, Proposition A.3. There the last integrand is
written as the derivative in `w k` of the divided difference `(s z - s (w k)) / (z - w k)`. For
`z ≠ w k` it is the same function, by `inv_mul_sum_inv_ofReal_sub_sub_div` and
`hasDerivAt_inv_mul_sum_inv_mul_inv_ofReal_sub`. -/
theorem betaEnsemble_loopEquation_resolvent_prod (hβ : 0 < β) (hV : ContDiff ℝ 1 V)
    (hZ : Integrable (betaEnsembleWeight V β N)) {z : ℂ} (hz : z.im ≠ 0)
    (hVz : ∀ i, Integrable (fun x : Fin N → ℝ ↦ ((deriv V (x i) : ℝ) : ℂ) * ((x i : ℂ) - z)⁻¹)
      (betaEnsemble V β N))
    (s : Finset ι) {w : ι → ℂ} (hw : ∀ k ∈ s, (w k).im ≠ 0) :
    ∫ x, ((N : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - z)⁻¹) ^ 2 *
          ∏ k ∈ s, (N : ℂ)⁻¹ * ∑ j, ((x j : ℂ) - w k)⁻¹ ∂(betaEnsemble V β N) +
      ((2 / β - 1 : ℝ) : ℂ) * (N : ℂ)⁻¹ *
        ∫ x, ((N : ℂ)⁻¹ * ∑ i, (((x i : ℂ) - z)⁻¹) ^ 2) *
          ∏ k ∈ s, (N : ℂ)⁻¹ * ∑ j, ((x j : ℂ) - w k)⁻¹ ∂(betaEnsemble V β N) +
      ∫ x, ((N : ℂ)⁻¹ * ∑ i, ((deriv V (x i) : ℝ) : ℂ) * ((x i : ℂ) - z)⁻¹) *
          ∏ k ∈ s, (N : ℂ)⁻¹ * ∑ j, ((x j : ℂ) - w k)⁻¹ ∂(betaEnsemble V β N) +
      ((2 / β : ℝ) : ℂ) * (N : ℂ)⁻¹ ^ 2 * ∑ k ∈ s,
        ∫ x, ((N : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - z)⁻¹ * (((x i : ℂ) - w k)⁻¹) ^ 2) *
          ∏ l ∈ s.erase k, (N : ℂ)⁻¹ * ∑ j, ((x j : ℂ) - w l)⁻¹ ∂(betaEnsemble V β N) = 0 := by
  have hbd : ∀ {y : ℂ} (hy : y.im ≠ 0),
      ∃ C, ∀ u : ℝ, ‖deriv (fun u : ℝ ↦ ((u : ℂ) - y)⁻¹) u‖ ≤ C := fun {y} hy ↦
    ⟨|y.im|⁻¹ ^ 2, fun u ↦ by
      rw [(Complex.hasDerivAt_inv_ofReal_sub hy u).deriv, norm_neg, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (Complex.norm_inv_ofReal_sub_le hy u) 2⟩
  have key := betaEnsemble_loopEquation_smul_prod (𝕜 := ℂ) (E := ℂ) hβ hV hZ
    (Complex.contDiff_inv_ofReal_sub hz) ⟨_, Complex.norm_inv_ofReal_sub_le hz⟩ (hbd hz)
    (fun i ↦ by simpa only [Complex.real_smul] using hVz i) s
    (g := fun k u ↦ ((u : ℂ) - w k)⁻¹) (fun k hk ↦ Complex.contDiff_inv_ofReal_sub (hw k hk))
    (fun k hk ↦ ⟨_, Complex.norm_inv_ofReal_sub_le (hw k hk)⟩) (fun k hk ↦ hbd (hw k hk))
  simp only [Complex.dslope_inv_ofReal_sub hz, (Complex.hasDerivAt_inv_ofReal_sub hz _).deriv]
    at key
  have hlast : ∑ k ∈ s, ∫ x : Fin N → ℝ, (∏ l ∈ s.erase k, (N : ℂ)⁻¹ * ∑ j, ((x j : ℂ) - w l)⁻¹) •
        (N : ℝ)⁻¹ • ∑ i, deriv (fun u : ℝ ↦ ((u : ℂ) - w k)⁻¹) (x i) • ((x i : ℂ) - z)⁻¹
          ∂(betaEnsemble V β N) =
      -∑ k ∈ s, ∫ x : Fin N → ℝ,
        ((N : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - z)⁻¹ * (((x i : ℂ) - w k)⁻¹) ^ 2) *
          ∏ l ∈ s.erase k, (N : ℂ)⁻¹ * ∑ j, ((x j : ℂ) - w l)⁻¹ ∂(betaEnsemble V β N) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [(Complex.hasDerivAt_inv_ofReal_sub (hw k hk) _).deriv, Complex.real_smul,
      smul_eq_mul, neg_mul, sum_neg_distrib]
    push_cast
    simp_rw [mul_comm ((((x _ : ℝ) : ℂ) - w k)⁻¹ ^ 2)]
    ring
  rw [hlast] at key
  have h1 : ∀ x : Fin N → ℝ, (∏ k ∈ s, (N : ℂ)⁻¹ * ∑ j, ((x j : ℂ) - w k)⁻¹) •
      (N : ℝ)⁻¹ ^ 2 • ∑ i, ∑ j, -(((x i : ℂ) - z)⁻¹ * ((x j : ℂ) - z)⁻¹) =
      -(((N : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - z)⁻¹) ^ 2 *
        ∏ k ∈ s, (N : ℂ)⁻¹ * ∑ j, ((x j : ℂ) - w k)⁻¹) := fun x ↦ by
    simp_rw [sum_neg_distrib, ← sum_mul_sum, Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  have h2 : ∀ x : Fin N → ℝ, (∏ k ∈ s, (N : ℂ)⁻¹ * ∑ j, ((x j : ℂ) - w k)⁻¹) •
      (N : ℝ)⁻¹ • ∑ i, -(((x i : ℂ) - z)⁻¹) ^ 2 =
      -(((N : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - z)⁻¹ ^ 2) *
        ∏ k ∈ s, (N : ℂ)⁻¹ * ∑ j, ((x j : ℂ) - w k)⁻¹) := fun x ↦ by
    simp_rw [sum_neg_distrib, Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  have h3 : ∀ x : Fin N → ℝ, (∏ k ∈ s, (N : ℂ)⁻¹ * ∑ j, ((x j : ℂ) - w k)⁻¹) •
      (N : ℝ)⁻¹ • ∑ i, deriv V (x i) • ((x i : ℂ) - z)⁻¹ =
      ((N : ℂ)⁻¹ * ∑ i, ((deriv V (x i) : ℝ) : ℂ) * ((x i : ℂ) - z)⁻¹) *
        ∏ k ∈ s, (N : ℂ)⁻¹ * ∑ j, ((x j : ℂ) - w k)⁻¹ := fun x ↦ by
    simp_rw [Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  simp_rw [h1, h2, h3, integral_neg, Complex.real_smul] at key
  push_cast at key ⊢
  linear_combination key

/-- The normalized sum of resolvents of the particles is bounded. -/
theorem norm_inv_mul_sum_inv_ofReal_sub_le {z : ℂ} (hz : z.im ≠ 0) (x : Fin N → ℝ) :
    ‖(N : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hN']
  calc ‖∑ i, ((x i : ℂ) - z)⁻¹‖ ≤ ∑ _i : Fin N, |z.im|⁻¹ :=
        (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ Complex.norm_inv_ofReal_sub_le hz (x i))
    _ = N * |z.im|⁻¹ := by simp

omit [DecidableEq ι] in
/-- A product of normalized sums of resolvents of the particles is integrable for every finite
measure. -/
theorem integrable_prod_inv_mul_sum_inv_ofReal_sub (μ : Measure (Fin N → ℝ)) [IsFiniteMeasure μ]
    (s : Finset ι) {w : ι → ℂ} (hw : ∀ k ∈ s, (w k).im ≠ 0) :
    Integrable (fun x : Fin N → ℝ ↦ ∏ k ∈ s, (N : ℂ)⁻¹ * ∑ j, ((x j : ℂ) - w k)⁻¹) μ := by
  refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) (∏ k ∈ s, |(w k).im|⁻¹)
    (ae_of_all _ fun x ↦ ?_)
  · exact Finset.measurable_prod _ fun k _ ↦ measurable_const.mul (Finset.measurable_sum _
      fun j _ ↦ ((Complex.measurable_ofReal.comp (measurable_pi_apply j)).sub_const _).inv)
  · exact (Finset.norm_prod_le _ _).trans (prod_le_prod₀ (fun k _ ↦ norm_nonneg _)
      fun k hk ↦ norm_inv_mul_sum_inv_ofReal_sub_le (hw k hk) x)

/-- **The loop equations of higher rank of the Gaussian β-ensemble**, exact for every `N ≠ 0`:
with `s z = N⁻¹ ∑ i, (x i - z)⁻¹`, `s' z = N⁻¹ ∑ i, (x i - z)⁻¹ ^ 2` and `P = ∏ k ∈ s, s (w k)`,

`𝔼 [s z ^ 2 * P] + z * 𝔼 [s z * P] + 𝔼 [P] + (2 / β - 1) * N⁻¹ * 𝔼 [s' z * P]`
`  + 2 / β * N⁻² * ∑ k ∈ s, 𝔼 [N⁻¹ ∑ i, (x i - z)⁻¹ * (x i - w k)⁻¹ ^ 2 * ∏ l ∈ s.erase k, s (w l)]`
`  = 0`.

For `s = ∅` this is `gaussianBetaEnsemble_loopEquation`. -/
theorem gaussianBetaEnsemble_loopEquation_prod (hβ : 0 < β) (hN : N ≠ 0) {z : ℂ}
    (hz : z.im ≠ 0) (s : Finset ι) {w : ι → ℂ} (hw : ∀ k ∈ s, (w k).im ≠ 0) :
    ∫ x, ((N : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - z)⁻¹) ^ 2 *
          ∏ k ∈ s, (N : ℂ)⁻¹ * ∑ j, ((x j : ℂ) - w k)⁻¹ ∂(gaussianBetaEnsemble β N) +
      z * ∫ x, ((N : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - z)⁻¹) *
          ∏ k ∈ s, (N : ℂ)⁻¹ * ∑ j, ((x j : ℂ) - w k)⁻¹ ∂(gaussianBetaEnsemble β N) +
      ∫ x, ∏ k ∈ s, (N : ℂ)⁻¹ * ∑ j, ((x j : ℂ) - w k)⁻¹ ∂(gaussianBetaEnsemble β N) +
      ((2 / β - 1 : ℝ) : ℂ) * (N : ℂ)⁻¹ *
        ∫ x, ((N : ℂ)⁻¹ * ∑ i, (((x i : ℂ) - z)⁻¹) ^ 2) *
          ∏ k ∈ s, (N : ℂ)⁻¹ * ∑ j, ((x j : ℂ) - w k)⁻¹ ∂(gaussianBetaEnsemble β N) +
      ((2 / β : ℝ) : ℂ) * (N : ℂ)⁻¹ ^ 2 * ∑ k ∈ s,
        ∫ x, ((N : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - z)⁻¹ * (((x i : ℂ) - w k)⁻¹) ^ 2) *
          ∏ l ∈ s.erase k, (N : ℂ)⁻¹ * ∑ j, ((x j : ℂ) - w l)⁻¹ ∂(gaussianBetaEnsemble β N) =
      0 := by
  have hconf := isConfiningPotential_sq_div_two
  have hZ := integrable_betaEnsembleWeight hconf hβ N
  have := isProbabilityMeasure_betaEnsemble hconf hβ N
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hderiv : ∀ u : ℝ, deriv (fun x : ℝ ↦ x ^ 2 / 2) u = u := fun u ↦ by
    rw [((hasDerivAt_pow 2 u).div_const 2).deriv]
    norm_num
  have hint : ∀ i : Fin N,
      Integrable (fun x : Fin N → ℝ ↦ ((x i : ℂ) - z)⁻¹) (gaussianBetaEnsemble β N) := fun i ↦
    Integrable.of_bound
      (((Complex.continuous_ofReal.comp (continuous_apply i)).sub continuous_const).inv₀
        fun x : Fin N → ℝ ↦ Complex.ofReal_sub_ne_zero hz (x i)).aestronglyMeasurable
      |z.im|⁻¹ (Filter.Eventually.of_forall fun x ↦ Complex.norm_inv_ofReal_sub_le hz (x i))
  -- Since `V' u = u`, the potential term is `1 + z * s`.
  have hmul : ∀ u : ℝ, (u : ℂ) * ((u : ℂ) - z)⁻¹ = 1 + z * ((u : ℂ) - z)⁻¹ := fun u ↦ by
    have h := Complex.ofReal_sub_ne_zero hz u
    field_simp
    ring
  have hpt : ∀ x : Fin N → ℝ, (N : ℂ)⁻¹ * ∑ i, (1 + z * ((x i : ℂ) - z)⁻¹) =
      1 + z * ((N : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - z)⁻¹) := fun x ↦ by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      ← mul_sum, mul_add, inv_mul_cancel₀ hN', mul_left_comm]
  have hP := integrable_prod_inv_mul_sum_inv_ofReal_sub (gaussianBetaEnsemble β N) s hw
  have hsP : Integrable (fun x : Fin N → ℝ ↦ ((N : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - z)⁻¹) *
      ∏ k ∈ s, (N : ℂ)⁻¹ * ∑ j, ((x j : ℂ) - w k)⁻¹) (gaussianBetaEnsemble β N) :=
    hP.bdd_mul (c := |z.im|⁻¹)
      (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
        ((Complex.measurable_ofReal.comp (measurable_pi_apply j)).sub_const
          _).inv)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ norm_inv_mul_sum_inv_ofReal_sub_le hz x)
  have h3 : ∫ x, ((N : ℂ)⁻¹ * ∑ i, ((deriv (fun x : ℝ ↦ x ^ 2 / 2) (x i) : ℝ) : ℂ) *
        ((x i : ℂ) - z)⁻¹) * ∏ k ∈ s, (N : ℂ)⁻¹ * ∑ j, ((x j : ℂ) - w k)⁻¹
        ∂(gaussianBetaEnsemble β N) =
      ∫ x, ∏ k ∈ s, (N : ℂ)⁻¹ * ∑ j, ((x j : ℂ) - w k)⁻¹ ∂(gaussianBetaEnsemble β N) +
      z * ∫ x, ((N : ℂ)⁻¹ * ∑ i, ((x i : ℂ) - z)⁻¹) *
        ∏ k ∈ s, (N : ℂ)⁻¹ * ∑ j, ((x j : ℂ) - w k)⁻¹ ∂(gaussianBetaEnsemble β N) := by
    simp_rw [hderiv, hmul, hpt, add_mul, one_mul, mul_assoc z]
    rw [integral_add hP (hsP.const_mul z), integral_const_mul]
  have hV : ContDiff ℝ 1 fun x : ℝ ↦ x ^ 2 / 2 := (contDiff_id.pow 2).div_const 2
  have h := betaEnsemble_loopEquation_resolvent_prod hβ hV hZ hz (fun i ↦ by
    simp_rw [hderiv, hmul]
    exact (integrable_const _).add ((hint i).const_mul z)) s hw
  rw [h3] at h
  linear_combination h

/-- **The mean force against a product of linear statistics.** This is the case `f = 1` of the
loop equations of higher rank: with `L` the empirical measure of the configuration,

`𝔼 [∫ V' dL * ∏ k ∈ s, ∫ g k dL]`
`  = 2 / β * N⁻² * ∑ k ∈ s, 𝔼 [∫ (g k)' dL * ∏ l ∈ s.erase k, ∫ g l dL]`.

For `s = ∅` it says that the mean force vanishes. -/
theorem integral_prod_mul_sum_deriv_betaEnsemble (hβ : 0 < β) (hV : ContDiff ℝ 1 V)
    (hZ : Integrable (betaEnsembleWeight V β N))
    (hV' : ∀ i, Integrable (fun x : Fin N → ℝ ↦ deriv V (x i)) (betaEnsemble V β N))
    (s : Finset ι) {g : ι → ℝ → ℝ} (hg : ∀ k ∈ s, ContDiff ℝ 1 (g k))
    (hg_bdd : ∀ k ∈ s, ∃ C, ∀ u, |g k u| ≤ C)
    (hg'_bdd : ∀ k ∈ s, ∃ C, ∀ u, |deriv (g k) u| ≤ C) :
    ∫ x, (∏ k ∈ s, (N : ℝ)⁻¹ * ∑ j, g k (x j)) * ((N : ℝ)⁻¹ * ∑ i, deriv V (x i))
        ∂(betaEnsemble V β N) =
      2 / β * (N : ℝ)⁻¹ ^ 2 * ∑ k ∈ s,
        ∫ x, (∏ l ∈ s.erase k, (N : ℝ)⁻¹ * ∑ j, g l (x j)) * ((N : ℝ)⁻¹ * ∑ i, deriv (g k) (x i))
          ∂(betaEnsemble V β N) := by
  have hd : ∀ a b : ℝ, dslope (fun _ : ℝ ↦ (1 : ℝ)) a b = 0 := fun a b ↦ by
    by_cases hab : b = a
    · rw [hab, dslope_same]
      simp
    · rw [dslope_of_ne _ hab, slope_def_field]
      simp
  have h := betaEnsemble_loopEquation_prod hβ hV hZ (f := fun _ ↦ (1 : ℝ)) contDiff_const
    ⟨1, fun u ↦ by simp⟩ ⟨0, fun u ↦ by simp⟩ (by simpa using hV') s hg hg_bdd hg'_bdd
  simpa [hd] using h

/-- The first loop equation is the loop equation with the multiplier `1`. -/
example (hβ : 0 < β) (hV : ContDiff ℝ 1 V) (hZ : Integrable (betaEnsembleWeight V β N))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf_bdd : ∃ C, ∀ u, |f u| ≤ C)
    (hf'_bdd : ∃ C, ∀ u, |deriv f u| ≤ C)
    (hVf : ∀ i, Integrable (fun x : Fin N → ℝ ↦ deriv V (x i) * f (x i)) (betaEnsemble V β N)) :
    ∫ x, (N : ℝ)⁻¹ * ∑ i, deriv V (x i) * f (x i) ∂(betaEnsemble V β N) =
      ∫ x, (N : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, dslope f (x i) (x j) ∂(betaEnsemble V β N) +
        (2 / β - 1) * (N : ℝ)⁻¹ * ∫ x, (N : ℝ)⁻¹ * ∑ i, deriv f (x i) ∂(betaEnsemble V β N) := by
  simpa using betaEnsemble_loopEquation_smul_multiplier (𝕜 := ℝ) hβ hV hZ hf hf_bdd hf'_bdd hVf
    (Φ := fun _ ↦ 1) contDiff_const ⟨1, by simp⟩ ⟨0, by simp⟩

/-- The first loop equation is the loop equation of higher rank for the empty product. -/
example (hβ : 0 < β) (hV : ContDiff ℝ 1 V) (hZ : Integrable (betaEnsembleWeight V β N))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf_bdd : ∃ C, ∀ u, |f u| ≤ C)
    (hf'_bdd : ∃ C, ∀ u, |deriv f u| ≤ C)
    (hVf : ∀ i, Integrable (fun x : Fin N → ℝ ↦ deriv V (x i) * f (x i)) (betaEnsemble V β N)) :
    ∫ x, (N : ℝ)⁻¹ * ∑ i, deriv V (x i) * f (x i) ∂(betaEnsemble V β N) =
      ∫ x, (N : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, dslope f (x i) (x j) ∂(betaEnsemble V β N) +
        (2 / β - 1) * (N : ℝ)⁻¹ * ∫ x, (N : ℝ)⁻¹ * ∑ i, deriv f (x i) ∂(betaEnsemble V β N) := by
  simpa using betaEnsemble_loopEquation_prod hβ hV hZ hf hf_bdd hf'_bdd hVf
    (∅ : Finset ℕ) (g := fun _ _ ↦ 0) (by simp) (by simp) (by simp)

end ProbabilityTheory
