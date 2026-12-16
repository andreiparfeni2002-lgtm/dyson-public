/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Correlation measures of a random configuration of points

Let `P` be the law of a configuration `x : ι → α` of finitely many labelled points. Its `k`-point
correlation measure is the measure on `Fin k → α` given by

`ρ_k B = 𝔼 #{(i₁, …, i_k) pairwise distinct : (x i₁, …, x i_k) ∈ B}`,

that is, the sum over injections `e : Fin k ↪ ι` of the laws of `(x (e 1), …, x (e k))`. In the
theory of point processes this is the `k`-th factorial moment measure. Its density with respect to
Lebesgue measure, when there is one, is the `k`-point correlation function.

The correlation measure exists for every law. In particular the eigenvalues of a random matrix
with discrete entries have correlation measures and no correlation functions, which is why the
statements of universality in this library are written with the measures.

## Main definitions

* `ProbabilityTheory.correlationMeasure P k`: the `k`-point correlation measure.
* `ProbabilityTheory.correlationFunction P k`: its density with respect to Lebesgue measure, for
  points on the real line.

## Main results

* `ProbabilityTheory.integral_correlationMeasure`: the defining property,
  `∫ f ∂ρ_k = 𝔼 ∑ e, f (x ∘ e)`, the sum being over injections `e : Fin k ↪ ι`. For `k = 2` this
  is Erdős–Yau (4.21) without the factor `1 / (N (N - 1))`.
* `ProbabilityTheory.correlationMeasure_univ`: the total mass is `N (N - 1) ⋯ (N - k + 1)` for a
  probability measure on configurations of `N` points.
* `ProbabilityTheory.correlationMeasure_map_comp_perm`,
  `ProbabilityTheory.correlationMeasure_map_comp_perm_fin`: the correlation measures do not depend
  on the labelling of the points, and they are symmetric.
* `ProbabilityTheory.correlationMeasure_map_of_forall_exists_perm`: more generally, a measurable
  rearrangement of the points that depends on the configuration, such as sorting, changes
  nothing.
* `ProbabilityTheory.lintegral_correlationMeasure_one`: the one-point measure is the mean of
  the counting measure of the configuration.
* `ProbabilityTheory.correlationMeasure_map`: moving every point by a map `g` pushes the
  correlation measures forward by `g`, coordinate by coordinate. This is how the points are
  rescaled in statements of local universality.
* `ProbabilityTheory.correlationMeasure_eq_smul_map`: for an exchangeable law the `k`-point
  correlation measure is `N (N - 1) ⋯ (N - k + 1)` times the law of `k` of the points. This is the
  link with Erdős–Yau, Definition 4.2, where the `k`-point correlation function is the marginal
  density of `k` coordinates of the symmetrized law.

## Conventions

* **No normalization.** `ρ_k` has total mass `N (N - 1) ⋯ (N - k + 1)`, which is `N! / (N - k)!`
  for `k ≤ N` and `0` for `k > N`. Erdős and Yau divide by this number,
  so that their `p_N^{(k)}` is a probability density; Anderson, Guionnet and Zeitouni (Definition
  4.2.3 of the joint intensities of a simple point process, and Lemma 4.2.5 (a), which counts
  ordered `k`-tuples of distinct points as here) and the literature on determinantal processes do
  not, so that for a determinantal
  process `ρ_k = det (K (x i, x j))`. With the convention here the statements of local universality
  need no power of `N`: the points are rescaled, not the measure.
* Configurations are labelled, `x : ι → α`. The correlation measures are the same for every
  labelling (`correlationMeasure_map_comp_perm`), so they are a property of the unordered
  configuration.

## References

* Erdős, Yau, *A dynamical approach to random matrix theory*, Definition 4.2 and (4.21).
* Anderson, Guionnet, Zeitouni, *An introduction to random matrices*, Section 4.2.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {ι α : Type*} [Fintype ι] {mα : MeasurableSpace α}

/-- The **`k`-point correlation measure** of a law `P` on configurations `x : ι → α` of labelled
points: the sum over injections `e : Fin k ↪ ι` of the laws of `(x (e 1), …, x (e k))`. On a
measurable set `B` it is the mean number of `k`-tuples of points with distinct labels that lie
in `B`. Points with distinct labels may coincide: for two points both at `a`, the two-point
measure has mass `2` at `(a, a)`. -/
noncomputable def correlationMeasure (P : Measure (ι → α)) (k : ℕ) : Measure (Fin k → α) :=
  ∑ e : Fin k ↪ ι, P.map fun x i ↦ x (e i)

/-- The **`k`-point correlation function** of a law on configurations of points on the real line:
the density of the `k`-point correlation measure with respect to Lebesgue measure. It is meaningful
when the correlation measure is absolutely continuous, see `withDensity_correlationFunction`. -/
noncomputable def correlationFunction (P : Measure (ι → ℝ)) (k : ℕ) : (Fin k → ℝ) → ℝ≥0∞ :=
  (correlationMeasure P k).rnDeriv volume

omit [Fintype ι] in
/-- Selecting `k` points of a configuration is measurable. -/
theorem measurable_comp_embedding {k : ℕ} (e : Fin k ↪ ι) :
    Measurable fun (x : ι → α) (i : Fin k) ↦ x (e i) :=
  measurable_pi_iff.2 fun i ↦ measurable_pi_apply (e i)

variable {P : Measure (ι → α)} {k : ℕ}

/-- The correlation measure of a measurable set. -/
theorem correlationMeasure_apply {s : Set (Fin k → α)} (hs : MeasurableSet s) :
    correlationMeasure P k s = ∑ e : Fin k ↪ ι, P {x | (fun i ↦ x (e i)) ∈ s} := by
  rw [correlationMeasure, FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun e _ ↦ Measure.map_apply (measurable_comp_embedding e) hs

/-- The defining property of the correlation measure, for nonnegative functions. -/
theorem lintegral_correlationMeasure {f : (Fin k → α) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂correlationMeasure P k = ∫⁻ x, ∑ e : Fin k ↪ ι, f (fun i ↦ x (e i)) ∂P := by
  rw [correlationMeasure, lintegral_finsetSum_measure]
  have h := lintegral_finsetSum (μ := P) Finset.univ
    (f := fun (e : Fin k ↪ ι) (x : ι → α) ↦ f fun i ↦ x (e i))
    fun e _ ↦ hf.comp (measurable_comp_embedding e)
  rw [h]
  exact Finset.sum_congr rfl fun e _ ↦ lintegral_map hf (measurable_comp_embedding e)

/-- **The defining property of the correlation measure**: the integral of `f` against the
`k`-point correlation measure is the mean of the sum of `f` over the `k`-tuples of points of the
configuration with distinct labels. Erdős–Yau (4.21), without normalization. -/
theorem integral_correlationMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin k → α) → E} (hf : StronglyMeasurable f)
    (hint : ∀ e : Fin k ↪ ι, Integrable (fun x : ι → α ↦ f fun i ↦ x (e i)) P) :
    ∫ y, f y ∂correlationMeasure P k = ∫ x, ∑ e : Fin k ↪ ι, f (fun i ↦ x (e i)) ∂P := by
  rw [correlationMeasure, integral_finsetSum_measure, integral_finsetSum _ fun e _ ↦ hint e]
  · exact Finset.sum_congr rfl fun e _ ↦
      integral_map (measurable_comp_embedding e).aemeasurable hf.aestronglyMeasurable
  · exact fun e _ ↦ (integrable_map_measure hf.aestronglyMeasurable
      (measurable_comp_embedding e).aemeasurable).2 (hint e)

/-- The total mass of the `k`-point correlation measure of `N` points is
`N (N - 1) ⋯ (N - k + 1)` times the total mass of the law. -/
theorem correlationMeasure_univ :
    correlationMeasure P k Set.univ = (Fintype.card ι).descFactorial k * P Set.univ := by
  rw [correlationMeasure_apply MeasurableSet.univ]
  simp [Fintype.card_embedding_eq]

/-- There are no `k`-tuples of distinct labels among fewer than `k` points. -/
theorem correlationMeasure_eq_zero_of_card_lt (h : Fintype.card ι < k) :
    correlationMeasure P k = 0 := by
  have : IsEmpty (Fin k ↪ ι) :=
    ⟨fun e ↦ absurd (Fintype.card_le_of_embedding e) (by simpa using h)⟩
  rw [correlationMeasure, Finset.univ_eq_empty, Finset.sum_empty]

instance [IsFiniteMeasure P] : IsFiniteMeasure (correlationMeasure P k) := by
  refine ⟨?_⟩
  rw [correlationMeasure_univ]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (measure_lt_top P _)

/-- Relabelling the points does not change the correlation measures. -/
theorem correlationMeasure_map_comp_perm (σ : Equiv.Perm ι) :
    correlationMeasure (P.map fun x ↦ x ∘ σ) k = correlationMeasure P k := by
  have hσ : Measurable fun x : ι → α ↦ x ∘ σ :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply (σ i)
  simp only [correlationMeasure]
  rw [← Equiv.sum_comp (Equiv.embeddingCongr (Equiv.refl (Fin k)) σ)
    fun e ↦ P.map fun x i ↦ x (e i)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Measure.map_map (measurable_comp_embedding e) hσ]
  rfl

/-- A measurable rearrangement of the points does not change the correlation measures. -/
theorem correlationMeasure_map_of_forall_exists_perm {S : (ι → α) → ι → α} (hS : Measurable S)
    (h : ∀ x, ∃ σ : Equiv.Perm ι, S x = x ∘ σ) :
    correlationMeasure (P.map S) k = correlationMeasure P k := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hm : Measurable fun x : ι → α ↦ ∑ e : Fin k ↪ ι, f fun i ↦ x (e i) :=
    Finset.measurable_sum _ fun e _ ↦ hf.comp (measurable_comp_embedding e)
  rw [lintegral_correlationMeasure hf, lintegral_correlationMeasure hf, lintegral_map hm hS]
  refine lintegral_congr fun x ↦ ?_
  obtain ⟨σ, hσ⟩ := h x
  rw [hσ, ← Equiv.sum_comp (Equiv.embeddingCongr (Equiv.refl (Fin k)) σ)
    fun e ↦ f fun i ↦ x (e i)]
  rfl

/-- The correlation measures are symmetric. -/
theorem correlationMeasure_map_comp_perm_fin (τ : Equiv.Perm (Fin k)) :
    (correlationMeasure P k).map (fun y ↦ y ∘ τ) = correlationMeasure P k := by
  have hτ : Measurable fun y : Fin k → α ↦ y ∘ τ :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply (τ i)
  simp only [correlationMeasure]
  rw [← Measure.mapₗ_apply_of_measurable hτ, map_sum,
    ← Equiv.sum_comp (Equiv.embeddingCongr τ.symm (Equiv.refl ι))
      fun e ↦ P.map fun x i ↦ x (e i)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Measure.mapₗ_apply_of_measurable hτ, Measure.map_map hτ (measurable_comp_embedding e)]
  rfl

/-- The one-point correlation measure is the mean of the counting measure of the configuration:
`∫ f ∂ρ₁ = 𝔼 ∑ i, f (x i)`. -/
theorem lintegral_correlationMeasure_one {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f (y 0) ∂correlationMeasure P 1 = ∫⁻ x, ∑ i, f (x i) ∂P := by
  have h := lintegral_correlationMeasure (P := P) (k := 1) (f := fun y ↦ f (y 0))
    (hf.comp (measurable_pi_apply 0))
  rw [h]
  refine lintegral_congr fun x ↦ ?_
  rw [← Equiv.sum_comp (Equiv.embeddingUnique (α := Fin 1) (β := ι))
    fun i ↦ f (x i)]
  rfl

/-- Pushing every point forward by a measurable map pushes the correlation measures forward. -/
theorem correlationMeasure_map {β : Type*} {mβ : MeasurableSpace β} {g : α → β}
    (hg : Measurable g) :
    correlationMeasure (P.map fun x i ↦ g (x i)) k =
      (correlationMeasure P k).map fun y i ↦ g (y i) := by
  have hι : Measurable fun (x : ι → α) i ↦ g (x i) :=
    measurable_pi_iff.2 fun i ↦ hg.comp (measurable_pi_apply i)
  have hk : Measurable fun (y : Fin k → α) i ↦ g (y i) :=
    measurable_pi_iff.2 fun i ↦ hg.comp (measurable_pi_apply i)
  simp only [correlationMeasure]
  rw [← Measure.mapₗ_apply_of_measurable hk, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Measure.mapₗ_apply_of_measurable hk, Measure.map_map (measurable_comp_embedding e) hι,
    Measure.map_map hk (measurable_comp_embedding e)]
  rfl

omit [Fintype ι] in
/-- Two injections into a finite type differ by a permutation of that type. -/
theorem _root_.Function.Embedding.exists_perm_forall_apply_eq [Finite ι] {κ : Type*}
    (e e' : κ ↪ ι) :
    ∃ σ : Equiv.Perm ι, ∀ i, σ (e i) = e' i := by
  classical
  let E : {x // x ∈ Set.range e} ≃ {x // x ∈ Set.range e'} :=
    (Equiv.ofInjective e e.injective).symm.trans (Equiv.ofInjective e' e'.injective)
  refine ⟨E.extendSubtype, fun i ↦ ?_⟩
  have h := Equiv.extendSubtype_apply_of_mem E (x := e i) ⟨i, rfl⟩
  rw [h]
  have : (Equiv.ofInjective e e.injective).symm ⟨e i, ⟨i, rfl⟩⟩ = i :=
    (Equiv.ofInjective e e.injective).symm_apply_apply i
  simp only [E, Equiv.trans_apply]
  rw [this]
  rfl

/-- **For an exchangeable law the `k`-point correlation measure is `N (N - 1) ⋯ (N - k + 1)` times
the law of the points with `k` distinct labels**, those of an injection `e`; all injections
give the same law. For `k > N` there is no injection and the correlation measure is `0`
(`correlationMeasure_eq_zero_of_card_lt`). The law may have atoms. Erdős–Yau, Definition 4.2,
defines the `k`-point correlation function as its density, when there is one. -/
theorem correlationMeasure_eq_smul_map
    (hP : ∀ σ : Equiv.Perm ι, P.map (fun x ↦ x ∘ σ) = P) (e : Fin k ↪ ι) :
    correlationMeasure P k =
      ((Fintype.card ι).descFactorial k : ℝ≥0∞) • P.map fun x i ↦ x (e i) := by
  have hall : ∀ e' : Fin k ↪ ι, (P.map fun x i ↦ x (e' i)) = P.map fun x i ↦ x (e i) := by
    intro e'
    obtain ⟨σ, hσ⟩ := e.exists_perm_forall_apply_eq e'
    have hσm : Measurable fun x : ι → α ↦ x ∘ σ :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_apply (σ i)
    conv_rhs => rw [← hP σ, Measure.map_map (measurable_comp_embedding e) hσm]
    congr 1
    funext x i
    simp [hσ]
  simp only [correlationMeasure]
  rw [Finset.sum_congr rfl fun e' _ ↦ hall e', Finset.sum_const, Finset.card_univ,
    Fintype.card_embedding_eq, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞]


/-- The correlation function is a density of the correlation measure, when there is one. -/
theorem withDensity_correlationFunction {P : Measure (ι → ℝ)} [IsFiniteMeasure P]
    (h : correlationMeasure P k ≪ volume) :
    volume.withDensity (correlationFunction P k) = correlationMeasure P k :=
  Measure.withDensity_rnDeriv_eq _ _ h

end ProbabilityTheory
