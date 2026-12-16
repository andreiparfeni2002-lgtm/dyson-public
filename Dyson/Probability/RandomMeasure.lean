/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.MeasureTheory.Measure.StieltjesTransform
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Weak convergence of random measures

A random measure is a family of measures `ξ ω` indexed by the points of a probability space. The
spectral measure of a random matrix is the example this library is about. This file defines what
it means for a sequence of random measures `ξ i` to converge weakly to a deterministic measure
`ν`, in three senses. All three are defined through bounded continuous test functions `f`, by
asking that the random variables `ω ↦ ∫ x, f x ∂ξ i ω` converge to the number `∫ x, f x ∂ν`.

## Main definitions

* `ProbabilityTheory.TendstoWeaklyAE P ξ l ν`: almost surely, `ξ i ω` converges weakly to `ν`.
* `ProbabilityTheory.TendstoWeaklyInProbability P ξ l ν`: for every test function `f`,
  `∫ x, f x ∂ξ i ω` converges to `∫ x, f x ∂ν` in probability.
* `ProbabilityTheory.TendstoWeaklyInExpectation P ξ l ν`: for every test function `f`, the
  expectation of `∫ x, f x ∂ξ i ω` converges to `∫ x, f x ∂ν`.

* `ProbabilityTheory.IsRandomProbabilityMeasure P ξ`: `ξ` is a random probability measure over
  `P`. This is the hypothesis under which the three modes mean what their names say.

## Main results

* `ProbabilityTheory.TendstoWeaklyAE.tendstoWeaklyInProbability`,
  `ProbabilityTheory.TendstoWeaklyInProbability.tendstoWeaklyInExpectation`: almost sure
  convergence implies convergence in probability, which implies convergence in expectation, for
  sequences of random probability measures.
* `ProbabilityTheory.IsRandomProbabilityMeasure.aemeasurable_apply`: on a metric space, a
  random probability measure in the sense of this file, where measurability is asked against
  bounded continuous functions, gives to every Borel set a mass which is an almost everywhere
  measurable function of `ω`. Almost everywhere cannot be removed.
* `ProbabilityTheory.tendstoWeaklyAE_iff_probabilityMeasure`: for random probability measures,
  almost sure weak convergence is almost sure convergence in the topology of
  `MeasureTheory.ProbabilityMeasure`.
* `ProbabilityTheory.tendstoWeaklyAE_of_forall_ae_tendsto_resolventTransform`,
  `ProbabilityTheory.tendstoWeaklyInProbability_of_forall_tendstoInMeasure_resolventTransform`:
  on the real line, both follow from the corresponding convergence of the Stieltjes transforms
  at each point of the upper half plane.
* `ProbabilityTheory.tendsto_integral_integral_of_tendsto_integral_norm_resolventTransform_sub`:
  convergence of the Stieltjes transforms in mean gives convergence in expectation, for random
  measures on a sequence of probability spaces.
* `ProbabilityTheory.ae_tendsto_of_integral_norm_sub_integral_pow_four_le`: random variables
  whose means converge and whose centred fourth moments are summable converge almost surely.

## Conventions and junk values

The measures `ξ i ω` are plain measures, with no measurability in `ω` built in, and no
requirement that they be probability measures. This lets the definitions apply directly to
`Matrix.realSpectralMeasure`.

`TendstoWeaklyAE` and `TendstoWeaklyInProbability` make sense for any `ξ`: the first uses a null
set and the second the outer measure of a set. `TendstoWeaklyInExpectation` uses a Bochner
integral over `ω`, which is `0` when `ω ↦ ∫ x, f x ∂ξ i ω` is not integrable; statements about it
should be read together with that integrability.

All three test the measures through the Bochner integral `∫ x, f x ∂ξ i ω`, which is `0` when `f`
is not integrable. A bounded continuous function is integrable against a finite measure, and
need not be against an infinite one: the constant sequence `∞ • dirac 0` satisfies all three
predicates with limit `0`. So the predicates say what they are meant to say for finite measures
only, on a space whose open sets are measurable, and for `TendstoWeaklyInExpectation` only when
`ω ↦ ∫ x, f x ∂ξ i ω` is measurable and the total mass is integrable in `ω`. The predicates do
not ask for any of this. `IsRandomProbabilityMeasure` packages what is needed of the values
`ξ ω`, for random probability measures: under it the test integrals are measurable and bounded.
It says nothing about the base measure `P`, and the base measure matters:

* for a finite `P` the test integrals are integrable
  (`IsRandomProbabilityMeasure.integrable_integral`), and almost sure convergence implies
  convergence in probability;
* for a probability measure `P` convergence in probability implies convergence in expectation.

Neither holds without the hypothesis on `P`. For `P = 2 • dirac ω₀` and `ξ i ω = dirac 0` the
predicate holds and `ξ` converges to `dirac 0` almost surely and in probability, and the
expectation of the test function `1` is `2`, not `1`. For `P` the counting measure on `ℕ` the
same test integral is not integrable. The two implications are stated with `[IsFiniteMeasure P]`
and `[IsProbabilityMeasure P]`. The spectral measure of a random Hermitian matrix of positive
size is a random probability measure (`isRandomProbabilityMeasure_realSpectralMeasure`).

The theorems of this library about spectral measures carry the conditions on the values as
hypotheses, eventually and almost surely, and are stated for a probability measure `P`. The
equivalences for deterministic sequences in this file are stated for arbitrary measures and are
equalities of conventions outside that case.

Random finite measures that are not probability measures are not given an interface. The
library does produce them: `Matrix.realSpectralMeasure` of a real matrix that is not symmetric
can have mass less than `1`, so a random real matrix equal to the identity or to the rotation by
a quarter turn with probability `1 / 2` each has spectral measure `dirac 1` or `0`. The theorems
of the library about spectral measures are for Hermitian matrices, where this does not happen,
and that is the only reason for leaving the interface out. For random finite measures the
expectation mode would need, in addition, that the total mass is integrable in `ω`.

The limit `ν` is deterministic.

## References

* Tao, *Topics in random matrix theory*, Section 2.4, for the three modes.
* Anderson, Guionnet, Zeitouni, *An introduction to random matrices*, Theorem 2.4.4, for the
  criterion in terms of Stieltjes transforms.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace ProbabilityTheory

variable {ι Ω α : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace α] [MeasurableSpace α]
  {P : Measure Ω} {ξ : ι → Ω → Measure α} {l : Filter ι} {ν : Measure α}

/-- `TendstoWeaklyAE P ξ l ν`: almost surely, the random measures `ξ i` converge weakly to `ν`,
in the sense that `∫ x, f x ∂ξ i ω` tends to `∫ x, f x ∂ν` for every bounded continuous `f`. -/
def TendstoWeaklyAE (P : Measure Ω) (ξ : ι → Ω → Measure α) (l : Filter ι) (ν : Measure α) :
    Prop :=
  ∀ᵐ ω ∂P, ∀ f : α →ᵇ ℝ, Tendsto (fun i ↦ ∫ x, f x ∂ξ i ω) l (𝓝 (∫ x, f x ∂ν))

/-- `TendstoWeaklyInProbability P ξ l ν`: the random measures `ξ i` converge weakly to `ν` in
probability, in the sense that for every bounded continuous `f` the random variables
`∫ x, f x ∂ξ i ω` tend to `∫ x, f x ∂ν` in probability. -/
def TendstoWeaklyInProbability (P : Measure Ω) (ξ : ι → Ω → Measure α) (l : Filter ι)
    (ν : Measure α) : Prop :=
  ∀ f : α →ᵇ ℝ, TendstoInMeasure P (fun i ω ↦ ∫ x, f x ∂ξ i ω) l fun _ ↦ ∫ x, f x ∂ν

/-- `TendstoWeaklyInExpectation P ξ l ν`: the random measures `ξ i` converge weakly to `ν` in
expectation, in the sense that for every bounded continuous `f` the expectation of
`∫ x, f x ∂ξ i ω` tends to `∫ x, f x ∂ν`. -/
def TendstoWeaklyInExpectation (P : Measure Ω) (ξ : ι → Ω → Measure α) (l : Filter ι)
    (ν : Measure α) : Prop :=
  ∀ f : α →ᵇ ℝ, Tendsto (fun i ↦ ∫ ω, ∫ x, f x ∂ξ i ω ∂P) l (𝓝 (∫ x, f x ∂ν))

/-- For deterministic measures, weak convergence almost surely is weak convergence. -/
theorem tendstoWeaklyAE_const [NeZero P] {μ : ι → Measure α} :
    TendstoWeaklyAE P (fun i _ ↦ μ i) l ν ↔
      ∀ f : α →ᵇ ℝ, Tendsto (fun i ↦ ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν)) := by
  simp [TendstoWeaklyAE]

/-- For deterministic measures, weak convergence in expectation is weak convergence. -/
theorem tendstoWeaklyInExpectation_const [IsProbabilityMeasure P] {μ : ι → Measure α} :
    TendstoWeaklyInExpectation P (fun i _ ↦ μ i) l ν ↔
      ∀ f : α →ᵇ ℝ, Tendsto (fun i ↦ ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν)) := by
  simp [TendstoWeaklyInExpectation]

/-- For random probability measures, almost sure weak convergence is almost sure convergence in
the topology of weak convergence of probability measures. -/
theorem tendstoWeaklyAE_iff_probabilityMeasure [OpensMeasurableSpace α]
    {ξ : ι → Ω → ProbabilityMeasure α} {ν : ProbabilityMeasure α} :
    TendstoWeaklyAE P (fun i ω ↦ (ξ i ω : Measure α)) l (ν : Measure α) ↔
      ∀ᵐ ω ∂P, Tendsto (fun i ↦ ξ i ω) l (𝓝 ν) := by
  simp only [TendstoWeaklyAE, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]

/-! ### Random probability measures -/

/-- `IsRandomProbabilityMeasure P ξ`: `ξ` is a **random probability measure** over `P`. Almost
every `ξ ω` is a probability measure, and the integral of each bounded continuous function
against `ξ ω` is a random variable, in the sense of being almost everywhere strongly measurable
in `ω`.

These are the two conditions under which `TendstoWeaklyAE`, `TendstoWeaklyInProbability` and
`TendstoWeaklyInExpectation` say what their names say, on a space whose open sets are
measurable: the integrals `∫ x, f x ∂ξ ω` are then bounded random variables. The three
predicates do not ask for them; see the header of this file for what they accept otherwise.

**The measurability asked for is against bounded continuous functions**, which is what weak
convergence uses. In general it is weaker than the measurability of `ω ↦ ξ ω B` for measurable
sets `B`, the usual definition of a random measure. On a two-point space with the indiscrete
topology and the discrete σ-algebra the bounded continuous functions are the constants, so
`ξ ω = dirac ω` satisfies the predicate over any σ-algebra on the base, the trivial one
included, for which `ω ↦ ξ ω {a}` is not measurable. On a space where the indicator of a closed
set is a decreasing limit of bounded continuous functions and the σ-algebra is the Borel one,
a metric space for instance, the predicate gives that `ω ↦ ξ ω B` is almost everywhere
measurable for each Borel set `B` (`IsRandomProbabilityMeasure.aemeasurable_apply`).

Almost everywhere measurable is all that can be concluded, since the predicate itself asks for
almost everywhere strong measurability. On a base `{a, b, c}` with the σ-algebra generated by
`{a, b}`, a null set, let `ξ a = dirac 1` and `ξ b = ξ c = dirac 0` on a discrete two-point
space. Every test integral agrees almost everywhere with a constant, and `ω ↦ ξ ω {1}` is the
indicator of `{a}`, which is not measurable. -/
structure IsRandomProbabilityMeasure (P : Measure Ω) (ξ : Ω → Measure α) : Prop where
  /-- Almost every realization is a probability measure. -/
  ae_isProbabilityMeasure : ∀ᵐ ω ∂P, IsProbabilityMeasure (ξ ω)
  /-- The integral of a bounded continuous function is a random variable. -/
  aestronglyMeasurable_integral :
    ∀ f : α →ᵇ ℝ, AEStronglyMeasurable (fun ω ↦ ∫ x, f x ∂ξ ω) P

namespace IsRandomProbabilityMeasure

variable {ζ : Ω → Measure α}

/-- A deterministic probability measure is a random probability measure. -/
theorem const (P : Measure Ω) (μ : Measure α) [IsProbabilityMeasure μ] :
    IsRandomProbabilityMeasure P fun _ ↦ μ :=
  ⟨Eventually.of_forall fun _ ↦ inferInstance, fun _ ↦ aestronglyMeasurable_const⟩

/-- Against a random probability measure, the integral of a bounded continuous function is
bounded by its norm, almost surely. -/
theorem ae_abs_integral_le [OpensMeasurableSpace α] (h : IsRandomProbabilityMeasure P ζ)
    (f : α →ᵇ ℝ) : ∀ᵐ ω ∂P, |∫ x, f x ∂ζ ω| ≤ ‖f‖ := by
  filter_upwards [h.ae_isProbabilityMeasure] with ω hω
  rw [← Real.norm_eq_abs]
  exact f.norm_integral_le_norm _

/-- Against a random probability measure, the integral of a bounded continuous function is an
integrable random variable. In particular the expectation in `TendstoWeaklyInExpectation` is not
a junk value. -/
theorem integrable_integral [OpensMeasurableSpace α] [IsFiniteMeasure P]
    (h : IsRandomProbabilityMeasure P ζ) (f : α →ᵇ ℝ) :
    Integrable (fun ω ↦ ∫ x, f x ∂ζ ω) P :=
  Integrable.mono' (integrable_const ‖f‖) (h.aestronglyMeasurable_integral f)
    (by simpa only [Real.norm_eq_abs] using h.ae_abs_integral_le f)

/-- The image of a random probability measure under a random element: if `ζ` is a random
probability measure over the law of `X`, then `ζ ∘ X` is one over `P`. -/
theorem comp {β : Type*} {mβ : MeasurableSpace β} {X : Ω → β} {ζ : β → Measure α}
    (h : IsRandomProbabilityMeasure (P.map X) ζ) (hX : AEMeasurable X P) :
    IsRandomProbabilityMeasure P fun ω ↦ ζ (X ω) :=
  ⟨ae_of_ae_map hX h.ae_isProbabilityMeasure,
    fun f ↦ (h.aestronglyMeasurable_integral f).comp_aemeasurable hX⟩

/-- **The mass that a random probability measure gives to a Borel set is a random variable**, in
the sense of being almost everywhere measurable. On
a space where indicators of closed sets are decreasing limits of bounded continuous functions,
a metric space for instance, measurability of the integrals of bounded continuous functions
gives measurability of `ω ↦ ζ ω B` for every Borel set `B`, up to a null set. -/
theorem aemeasurable_apply [HasOuterApproxClosed α] [BorelSpace α]
    (h : IsRandomProbabilityMeasure P ζ) {B : Set α} (hB : MeasurableSet B) :
    AEMeasurable (fun ω ↦ ζ ω B) P := by
  have hclosed : ∀ F : Set α, IsClosed F → AEMeasurable (fun ω ↦ ζ ω F) P := fun F hF ↦ by
    let g : ℕ → α →ᵇ ℝ := fun n ↦ BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ ((hF.apprSeq n x : ℝ≥0) : ℝ)) (NNReal.continuous_coe.comp (hF.apprSeq n).continuous)
      1 fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF n x
    have hg : ∀ n x, g n x = ((hF.apprSeq n x : ℝ≥0) : ℝ) := fun n x ↦ by
      simp only [g, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    refine aemeasurable_of_tendsto_metrizable_ae' (f := fun n ω ↦
      ENNReal.ofReal (∫ x, g n x ∂ζ ω))
      (fun n ↦ (h.aestronglyMeasurable_integral (g n)).aemeasurable.ennreal_ofReal) ?_
    filter_upwards [h.ae_isProbabilityMeasure] with ω hω
    have h1 := HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (ζ ω)
    refine h1.congr fun n ↦ ?_
    rw [ofReal_integral_eq_lintegral_ofReal ((g n).integrable _)
      (Eventually.of_forall fun x ↦ by rw [Pi.zero_apply, hg]; exact NNReal.coe_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [hg, ENNReal.ofReal_coe_nnreal]
  have hborel : ‹MeasurableSpace α› = MeasurableSpace.generateFrom {F : Set α | IsClosed F} := by
    rw [BorelSpace.measurable_eq (α := α), borel_eq_generateFrom_isClosed]
  refine MeasurableSpace.induction_on_inter
    (C := fun B _ ↦ AEMeasurable (fun ω ↦ ζ ω B) P) hborel ?_ ?_ ?_ ?_ ?_ B hB
  · exact fun s hs t ht _ ↦ IsClosed.inter hs ht
  · simp
  · exact fun t ht ↦ hclosed t ht
  · intro t htm ht
    refine (aemeasurable_const (b := (1 : ℝ≥0∞)).sub ht).congr ?_
    filter_upwards [h.ae_isProbabilityMeasure] with ω hω
    exact (prob_compl_eq_one_sub htm).symm
  · intro f hdisj hfm hf
    have : (fun ω ↦ ζ ω (⋃ i, f i)) = fun ω ↦ ⨆ s : Finset ℕ, ∑ i ∈ s, ζ ω (f i) := by
      funext ω
      rw [measure_iUnion hdisj hfm, tsum_eq_iSup_sum]
    rw [this]
    exact AEMeasurable.iSup fun s ↦ Finset.aemeasurable_fun_sum _ fun i _ ↦ hf i

end IsRandomProbabilityMeasure

/-- A bounded random variable that is close to a constant with large probability has its mean
close to that constant. -/
theorem abs_integral_sub_le_add_mul_measureReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y P) {C : ℝ}
    (hC : ∀ᵐ ω ∂P, |Y ω| ≤ C) (c : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    |∫ ω, Y ω ∂P - c| ≤ δ + (C + |c|) * P.real {ω | δ ≤ |Y ω - c|} := by
  obtain ⟨T, hST, hT, hPT⟩ := exists_measurable_superset P {ω | δ ≤ |Y ω - c|}
  have hYi : Integrable Y P :=
    Integrable.of_bound hY C (hC.mono fun ω h ↦ (Real.norm_eq_abs _).le.trans h)
  have hC0 : 0 ≤ C + |c| := by
    obtain ⟨ω, hω⟩ := hC.exists
    linarith [abs_nonneg (Y ω), abs_nonneg c]
  have hind : Integrable (fun ω ↦ (C + |c|) * T.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    ((integrable_const (1 : ℝ)).indicator hT).const_mul _
  have hg : Integrable (fun ω ↦ δ + (C + |c|) * T.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    (integrable_const δ).add hind
  have e : (∫ ω, Y ω ∂P) - c = ∫ ω, (Y ω - c) ∂P := by
    rw [integral_sub hYi (integrable_const _), integral_const, probReal_univ, one_smul]
  have hpt : ∀ᵐ ω ∂P, ‖Y ω - c‖ ≤ δ + (C + |c|) * T.indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [hC] with ω hω
    rw [Real.norm_eq_abs]
    by_cases h : δ ≤ |Y ω - c|
    · rw [Set.indicator_of_mem (hST h), mul_one]
      have := abs_sub (Y ω) c
      linarith
    · have h' : |Y ω - c| < δ := not_le.1 h
      have : 0 ≤ (C + |c|) * T.indicator (fun _ ↦ (1 : ℝ)) ω :=
        mul_nonneg hC0 (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      linarith
  have hval : ∫ ω, (δ + (C + |c|) * T.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P =
      δ + (C + |c|) * P.real {ω | δ ≤ |Y ω - c|} := by
    rw [integral_add (integrable_const δ) hind, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_indicator_const (1 : ℝ) hT, smul_eq_mul, mul_one,
      measureReal_def, hPT, ← measureReal_def]
  rw [e, ← Real.norm_eq_abs, ← hval]
  exact norm_integral_le_of_norm_le hg hpt

section Sequences

variable {ξ : ℕ → Ω → Measure α}

/-- Almost sure weak convergence implies weak convergence in probability. -/
theorem TendstoWeaklyAE.tendstoWeaklyInProbability [IsFiniteMeasure P]
    (h : TendstoWeaklyAE P ξ atTop ν)
    (hmeas : ∀ (f : α →ᵇ ℝ) (i : ℕ), AEStronglyMeasurable (fun ω ↦ ∫ x, f x ∂ξ i ω) P) :
    TendstoWeaklyInProbability P ξ atTop ν :=
  fun f ↦ tendstoInMeasure_of_tendsto_ae (hmeas f) (h.mono fun _ hω ↦ hω f)

/-- Weak convergence in probability implies weak convergence in expectation, for random
measures that are eventually probability measures: the integrals `∫ f ∂ξ i` are bounded by the
norm of `f`. -/
theorem TendstoWeaklyInProbability.tendstoWeaklyInExpectation [IsProbabilityMeasure P]
    [OpensMeasurableSpace α] (h : TendstoWeaklyInProbability P ξ atTop ν)
    (hξ : ∀ᶠ i in atTop, ∀ᵐ ω ∂P, IsProbabilityMeasure (ξ i ω))
    (hmeas : ∀ (f : α →ᵇ ℝ) (i : ℕ), AEStronglyMeasurable (fun ω ↦ ∫ x, f x ∂ξ i ω) P) :
    TendstoWeaklyInExpectation P ξ atTop ν := by
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 := (tendstoInMeasure_iff_measureReal_dist.1 (h f)) (ε / 2) (half_pos hε)
  have h2 := h1.const_mul (‖f‖ + |∫ x, f x ∂ν|)
  rw [mul_zero] at h2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((h2.eventually_lt_const (half_pos hε)).and hξ)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨h3, h4⟩ := hN₀ N hN
  rw [Real.dist_eq]
  have hb := abs_integral_sub_le_add_mul_measureReal (hmeas f N) (C := ‖f‖)
    (h4.mono fun ω hω ↦ by
      rw [← Real.norm_eq_abs]
      exact f.norm_integral_le_norm _) (∫ x, f x ∂ν) (half_pos hε).le
  simp only [Real.dist_eq] at h3
  linarith

/-- Almost sure weak convergence implies weak convergence in expectation, for random measures
that are eventually probability measures. -/
theorem TendstoWeaklyAE.tendstoWeaklyInExpectation [IsProbabilityMeasure P]
    [OpensMeasurableSpace α] (h : TendstoWeaklyAE P ξ atTop ν)
    (hξ : ∀ᶠ i in atTop, ∀ᵐ ω ∂P, IsProbabilityMeasure (ξ i ω))
    (hmeas : ∀ (f : α →ᵇ ℝ) (i : ℕ), AEStronglyMeasurable (fun ω ↦ ∫ x, f x ∂ξ i ω) P) :
    TendstoWeaklyInExpectation P ξ atTop ν :=
  (h.tendstoWeaklyInProbability hmeas).tendstoWeaklyInExpectation hξ hmeas

/-- **For random probability measures, almost sure weak convergence implies weak convergence in
probability.** -/
theorem TendstoWeaklyAE.tendstoWeaklyInProbability_of_isRandomProbabilityMeasure
    [IsFiniteMeasure P] (h : TendstoWeaklyAE P ξ atTop ν)
    (hξ : ∀ i, IsRandomProbabilityMeasure P (ξ i)) : TendstoWeaklyInProbability P ξ atTop ν :=
  h.tendstoWeaklyInProbability fun f i ↦ (hξ i).aestronglyMeasurable_integral f

/-- **For random probability measures, weak convergence in probability implies weak convergence
in expectation.** -/
theorem TendstoWeaklyInProbability.tendstoWeaklyInExpectation_of_isRandomProbabilityMeasure
    [IsProbabilityMeasure P] [OpensMeasurableSpace α] (h : TendstoWeaklyInProbability P ξ atTop ν)
    (hξ : ∀ i, IsRandomProbabilityMeasure P (ξ i)) : TendstoWeaklyInExpectation P ξ atTop ν :=
  h.tendstoWeaklyInExpectation (Eventually.of_forall fun i ↦ (hξ i).ae_isProbabilityMeasure)
    fun f i ↦ (hξ i).aestronglyMeasurable_integral f

end Sequences

/-! ### Criteria in terms of the Stieltjes transform -/

section Stieltjes

variable {ξ : ℕ → Ω → Measure ℝ} {ν : Measure ℝ}

/-- If the Stieltjes transforms of random probability measures on the real line converge almost
surely at each point of the upper half plane, the measures converge weakly, almost surely.

The hypothesis lets the null set depend on the point `z`. The measures `ξ i ω` need to be
probability measures only for large `i`. -/
theorem tendstoWeaklyAE_of_forall_ae_tendsto_resolventTransform [IsProbabilityMeasure ν]
    (hξ : ∀ᶠ i in atTop, ∀ᵐ ω ∂P, IsProbabilityMeasure (ξ i ω))
    (h : ∀ z : ℂ, 0 < z.im → ∀ᵐ ω ∂P,
      Tendsto (fun i ↦ resolventTransform (ξ i ω) z) atTop (𝓝 (resolventTransform ν z))) :
    TendstoWeaklyAE P ξ atTop ν := by
  obtain ⟨D, hDc, hD, hDf⟩ := exists_countable_forall_exists_finset_abs_integral_sub_lt
  have h1 : ∀ᵐ ω ∂P, ∀ z ∈ D,
      Tendsto (fun i ↦ resolventTransform (ξ i ω) z) atTop (𝓝 (resolventTransform ν z)) :=
    (ae_ball_iff hDc).2 fun z hz ↦ h z (hD z hz)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hξ
  have h2 : ∀ᵐ ω ∂P, ∀ i, N₀ ≤ i → IsProbabilityMeasure (ξ i ω) :=
    ae_all_iff.2 fun i ↦ by
      by_cases hi : N₀ ≤ i
      · exact (hN₀ i hi).mono fun ω hω _ ↦ hω
      · exact Eventually.of_forall fun ω h' ↦ absurd h' hi
  filter_upwards [h1, h2] with ω hω1 hω2 f
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨Z, η, hZ, hη, hZη⟩ := hDf ν f δ hδ
  have hev : ∀ᶠ i in atTop, ∀ z ∈ Z,
      ‖resolventTransform (ξ i ω) z - resolventTransform ν z‖ < η := by
    rw [Filter.eventually_all_finset]
    intro z hz
    exact (Metric.tendsto_nhds.1 (hω1 z (hZ hz)) η hη).mono fun i hi ↦ by
      rwa [dist_eq_norm] at hi
  filter_upwards [hev, eventually_ge_atTop N₀] with i hi1 hi2
  rw [Real.dist_eq]
  exact hZη _ (hω2 i hi2) hi1

/-- If the Stieltjes transforms of random probability measures on the real line converge in
probability at each point of the upper half plane, the measures converge weakly, in probability.
For sequences of random measures see Anderson–Guionnet–Zeitouni, Theorem 2.4.4 (c).

The measures `ξ i ω` need to be probability measures only for large `i`. Nothing is assumed
about the measurability of `ξ i`: convergence in probability is in terms of outer measure. -/
theorem tendstoWeaklyInProbability_of_forall_tendstoInMeasure_resolventTransform
    [IsProbabilityMeasure ν]
    (hξ : ∀ᶠ i in atTop, ∀ᵐ ω ∂P, IsProbabilityMeasure (ξ i ω))
    (h : ∀ z : ℂ, 0 < z.im → TendstoInMeasure P (fun i ω ↦ resolventTransform (ξ i ω) z) atTop
      fun _ ↦ resolventTransform ν z) :
    TendstoWeaklyInProbability P ξ atTop ν := by
  intro f
  rw [tendstoInMeasure_iff_dist]
  intro δ hδ
  obtain ⟨D, -, hD, hDf⟩ := exists_countable_forall_exists_finset_abs_integral_sub_lt
  obtain ⟨Z, η, hZ, hη, hZη⟩ := hDf ν f δ hδ
  have hlim : Tendsto (fun i ↦ ∑ z ∈ Z,
      P {ω | η ≤ dist (resolventTransform (ξ i ω) z) (resolventTransform ν z)}) atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∑ z ∈ Z, (0 : ℝ≥0∞) := by simp
    rw [h0]
    exact tendsto_finsetSum _ fun z hz ↦ tendstoInMeasure_iff_dist.1 (h z (hD z (hZ hz))) η hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun i ↦ zero_le) ?_
  filter_upwards [hξ] with i hi
  have hsub : {ω | δ ≤ dist (∫ x, f x ∂ξ i ω) (∫ x, f x ∂ν)} ⊆
      {ω | ¬IsProbabilityMeasure (ξ i ω)} ∪
        ⋃ z ∈ Z, {ω | η ≤ dist (resolventTransform (ξ i ω) z) (resolventTransform ν z)} := by
    intro ω hω
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hprob : IsProbabilityMeasure (ξ i ω) := not_not.1 h1
    have := hZη _ hprob fun z hz ↦ by
      by_contra h3
      exact h2 (Set.mem_biUnion hz (by
        rw [Set.mem_ofPred_eq, dist_eq_norm]
        exact not_lt.1 h3))
    rw [Set.mem_ofPred_eq, Real.dist_eq] at hω
    exact absurd hω (not_le.2 this)
  calc P {ω | δ ≤ dist (∫ x, f x ∂ξ i ω) (∫ x, f x ∂ν)}
      ≤ P ({ω | ¬IsProbabilityMeasure (ξ i ω)} ∪
        ⋃ z ∈ Z, {ω | η ≤ dist (resolventTransform (ξ i ω) z) (resolventTransform ν z)}) :=
        measure_mono hsub
    _ ≤ P {ω | ¬IsProbabilityMeasure (ξ i ω)} + P (⋃ z ∈ Z,
          {ω | η ≤ dist (resolventTransform (ξ i ω) z) (resolventTransform ν z)}) :=
        measure_union_le _ _
    _ ≤ 0 + ∑ z ∈ Z,
          P {ω | η ≤ dist (resolventTransform (ξ i ω) z) (resolventTransform ν z)} :=
        add_le_add (le_of_eq (ae_iff.1 hi)) (measure_biUnion_finset_le _ _)
    _ = _ := zero_add _

end Stieltjes

/-! ### Two general criteria -/

/-- **Almost sure convergence from concentration**: complex random variables `Y N` with
`𝔼 |Y N - 𝔼 (Y N)| ^ 4 ≤ a N`, `a` summable, whose means converge to `L`, converge to `L` almost
surely. Chebyshev's inequality and the Borel–Cantelli lemma. -/
theorem ae_tendsto_of_integral_norm_sub_integral_pow_four_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℂ} {L : ℂ} {a : ℕ → ℝ}
    (hY : ∀ N, MemLp (Y N) 4 P) (ha : Summable a)
    (hconc : ∀ᶠ N in atTop, ∫ ω, ‖Y N ω - ∫ ω', Y N ω' ∂P‖ ^ 4 ∂P ≤ a N)
    (hmean : Tendsto (fun N ↦ ∫ ω, Y N ω ∂P) atTop (𝓝 L)) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ Y N ω) atTop (𝓝 L) := by
  set e : ℕ → ℂ := fun N ↦ ∫ ω, Y N ω ∂P with he
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hconc
  have hint : ∀ N, Integrable (fun ω ↦ ‖Y N ω - e N‖ ^ 4) P := fun N ↦
    ((hY N).sub (memLp_const (e N))).integrable_norm_pow (by norm_num)
  have hdev : ∀ t : ℝ, 0 < t → ∀ N : ℕ,
      P {ω | t ≤ ‖Y (N + N₀) ω - e (N + N₀)‖} ≤ ENNReal.ofReal (a (N + N₀) / t ^ 4) := by
    intro t ht N
    have ht4 : 0 < t ^ 4 := by positivity
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω ↦ by positivity) (hint (N + N₀)) (t ^ 4)
    calc P {ω | t ≤ ‖Y (N + N₀) ω - e (N + N₀)‖}
        ≤ P {ω | t ^ 4 ≤ ‖Y (N + N₀) ω - e (N + N₀)‖ ^ 4} :=
          measure_mono fun ω hω ↦ pow_le_pow_left₀ ht.le hω 4
      _ = ENNReal.ofReal (P.real {ω | t ^ 4 ≤ ‖Y (N + N₀) ω - e (N + N₀)‖ ^ 4}) :=
          (ofReal_measureReal).symm
      _ ≤ ENNReal.ofReal (a (N + N₀) / t ^ 4) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [le_div_iff₀' ht4]
          exact hmk.trans (hN₀ _ (Nat.le_add_left _ _))
  have hBC : ∀ t : ℝ, 0 < t → ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ‖Y N ω - e N‖ < t := by
    intro t ht
    have ha0 : ∀ N, 0 ≤ a (N + N₀) / t ^ 4 := fun N ↦
      div_nonneg ((integral_nonneg fun ω ↦ by positivity).trans (hN₀ _ (Nat.le_add_left _ _)))
        (by positivity)
    have hsumm : Summable fun N ↦ a (N + N₀) / t ^ 4 :=
      ((summable_nat_add_iff N₀).2 ha).div_const _
    have hfin : ∑' N : ℕ, P {ω | t ≤ ‖Y (N + N₀) ω - e (N + N₀)‖} ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (_root_.tsum_le_tsum (hdev t ht))
      rw [← ENNReal.ofReal_tsum_of_nonneg ha0 hsumm]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem hfin] with ω hω
    obtain ⟨M, hM⟩ := eventually_atTop.1 hω
    refine eventually_atTop.2 ⟨M + N₀, fun N hN ↦ ?_⟩
    have h := hM (N - N₀) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h
    exact not_le.1 h
  have hall : ∀ᵐ ω ∂P, ∀ j : ℕ, ∀ᶠ N : ℕ in atTop, ‖Y N ω - e N‖ < 1 / ((j : ℝ) + 1) :=
    ae_all_iff.2 fun j ↦ hBC _ (by positivity)
  filter_upwards [hall] with ω hω
  have h0 : Tendsto (fun N : ℕ ↦ Y N ω - e N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    filter_upwards [hω j] with N hN
    rw [Real.dist_eq, sub_zero, abs_norm]
    exact hN.trans hj
  have := h0.add hmean
  rw [zero_add] at this
  exact this.congr fun N ↦ sub_add_cancel _ _

/-- **Convergence in expectation from convergence of Stieltjes transforms in mean**, for random
measures on a sequence of probability spaces: if `𝔼 |s_N (z) - s (z)| → 0` for every `z` in the
upper half plane, where `s_N` is the Stieltjes transform of the random probability measure `ξ N`
and `s` that of `ν`, then `𝔼 ∫ f ∂ξ N → ∫ f ∂ν` for every bounded continuous `f`. -/
theorem tendsto_integral_integral_of_tendsto_integral_norm_resolventTransform_sub
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {ξ : ∀ N, Ω N → Measure ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν]
    (hξ : ∀ᶠ N in atTop, ∀ᵐ ω ∂P N, IsProbabilityMeasure (ξ N ω))
    (hmeas : ∀ (N : ℕ) (f : ℝ →ᵇ ℝ), AEStronglyMeasurable (fun ω ↦ ∫ x, f x ∂ξ N ω) (P N))
    (hmeas' : ∀ (N : ℕ) (z : ℂ), 0 < z.im →
      AEStronglyMeasurable (fun ω ↦ resolventTransform (ξ N ω) z) (P N))
    (h : ∀ z : ℂ, 0 < z.im → Tendsto (fun N ↦
      ∫ ω, ‖resolventTransform (ξ N ω) z - resolventTransform ν z‖ ∂P N) atTop (𝓝 0))
    (f : ℝ →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ ω, ∫ x, f x ∂ξ N ω ∂P N) atTop (𝓝 (∫ x, f x ∂ν)) := by
  obtain ⟨D, -, hD, hDf⟩ := exists_countable_forall_exists_finset_abs_integral_sub_lt
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Z, η, hZ, hη, hZη⟩ := hDf ν f (ε / 2) (half_pos hε)
  set c : ℝ := ∫ x, f x ∂ν with hc
  have hsum : Tendsto (fun N ↦ ∑ z ∈ Z, η⁻¹ *
      ∫ ω, ‖resolventTransform (ξ N ω) z - resolventTransform ν z‖ ∂P N) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N ↦ ∑ z ∈ Z, η⁻¹ *
        ∫ ω, ‖resolventTransform (ξ N ω) z - resolventTransform ν z‖ ∂P N) atTop
        (𝓝 (∑ z ∈ Z, η⁻¹ * 0)) :=
      tendsto_finsetSum _ fun z hz ↦ (h z (hD z (hZ hz))).const_mul _
    simpa using h1
  have h2 := hsum.const_mul (‖f‖ + |c|)
  rw [mul_zero] at h2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((h2.eventually_lt_const (half_pos hε)).and hξ)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨h3, h4⟩ := hN₀ N hN
  rw [Real.dist_eq]
  have hb := abs_integral_sub_le_add_mul_measureReal (hmeas N f) (C := ‖f‖) (by
      filter_upwards [h4] with ω hω
      rw [← Real.norm_eq_abs]
      exact f.norm_integral_le_norm _) c (half_pos hε).le
  have hC0 : 0 ≤ ‖f‖ + |c| := add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hmeasure : (P N).real {ω | ε / 2 ≤ |∫ x, f x ∂ξ N ω - c|} ≤
      ∑ z ∈ Z, η⁻¹ * ∫ ω, ‖resolventTransform (ξ N ω) z - resolventTransform ν z‖ ∂P N := by
    have hsub : {ω | ε / 2 ≤ |∫ x, f x ∂ξ N ω - c|} ⊆
        {ω | ¬ IsProbabilityMeasure (ξ N ω)} ∪ ⋃ z ∈ Z,
          {ω | η ≤ ‖resolventTransform (ξ N ω) z - resolventTransform ν z‖} := by
      intro ω hω
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_not, not_exists,
        not_le] at hcon
      exact absurd (hZη _ hcon.1 fun z hz ↦ hcon.2 z hz) (not_lt.2 hω)
    have hzero : (P N).real {ω | ¬ IsProbabilityMeasure (ξ N ω)} = 0 := by
      rw [measureReal_def, ae_iff.1 h4, ENNReal.toReal_zero]
    calc (P N).real {ω | ε / 2 ≤ |∫ x, f x ∂ξ N ω - c|}
        ≤ (P N).real ({ω | ¬ IsProbabilityMeasure (ξ N ω)} ∪ ⋃ z ∈ Z,
            {ω | η ≤ ‖resolventTransform (ξ N ω) z - resolventTransform ν z‖}) :=
          measureReal_mono hsub
      _ ≤ (P N).real {ω | ¬ IsProbabilityMeasure (ξ N ω)} + (P N).real (⋃ z ∈ Z,
            {ω | η ≤ ‖resolventTransform (ξ N ω) z - resolventTransform ν z‖}) :=
          measureReal_union_le _ _
      _ ≤ 0 + ∑ z ∈ Z,
            (P N).real {ω | η ≤ ‖resolventTransform (ξ N ω) z - resolventTransform ν z‖} :=
          add_le_add hzero.le (measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ z ∈ Z, η⁻¹ *
            ∫ ω, ‖resolventTransform (ξ N ω) z - resolventTransform ν z‖ ∂P N := by
          rw [zero_add]
          refine Finset.sum_le_sum fun z hz ↦ ?_
          have hzim : 0 < z.im := hD z (hZ hz)
          have hint : Integrable
              (fun ω ↦ ‖resolventTransform (ξ N ω) z - resolventTransform ν z‖) (P N) := by
            refine Integrable.mono' (integrable_const (|z.im|⁻¹ + |z.im|⁻¹))
              ((hmeas' N z hzim).sub aestronglyMeasurable_const).norm ?_
            filter_upwards [h4] with ω hω
            rw [norm_norm]
            refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
            · have := norm_resolventTransform_le (ξ N ω) hzim.ne'
              rwa [probReal_univ, one_div] at this
            · have := norm_resolventTransform_le ν hzim.ne'
              rwa [probReal_univ, one_div] at this
          have hmk := mul_meas_ge_le_integral_of_nonneg
            (Eventually.of_forall fun ω ↦ norm_nonneg _) hint η
          rw [inv_mul_eq_div, le_div_iff₀' hη]
          exact hmk
  have h5 := mul_le_mul_of_nonneg_left hmeasure hC0
  linarith

end ProbabilityTheory
