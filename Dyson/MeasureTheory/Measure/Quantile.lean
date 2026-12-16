/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.MeasureTheory.Measure.Empirical
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-!
# The quantile function of a measure on the real line

The quantile function of a measure `μ` on `ℝ` sends `t` to the infimum of the `x` with
`t ≤ μ (-∞, x]`. For a finite measure and `0 < t < μ univ` the infimum is a minimum. For the
spectral measure of a Hermitian matrix of size `N` its value at `k / N` is the `k`-th smallest
eigenvalue, and for a limiting law its value at `k / N` is the classical location of that
eigenvalue. Rigidity of eigenvalues is the statement that the two are close.

## Main definitions

* `MeasureTheory.Measure.quantile μ t`: the quantile function.

## Main results

* `MeasureTheory.Measure.quantile_le_iff`: for a finite measure and `0 < t < μ univ`,
  `quantile μ t ≤ x ↔ t ≤ μ (-∞, x]`, so that the quantile is the smallest `x` with
  `t ≤ μ (-∞, x]`.
* `MeasureTheory.Measure.quantile_dirac`: the quantile function of a Dirac mass.
* `MeasureTheory.Measure.le_real_Iic_empirical_iff_of_monotone`: the distribution function of
  the empirical measure of a nondecreasing family.
* `measurable_comp_sort`: sorting a configuration of real numbers is measurable.
* `MeasureTheory.Measure.quantile_empirical_of_monotone`: the quantile function of the empirical
  measure of a nondecreasing family lists the family.
* `MeasureTheory.Measure.abs_real_sub_le_of_ordConnected`: two probability measures whose
  distribution functions differ by at most `δ` differ by at most `2 δ` on every interval.

## Junk values

`quantile μ t` is the infimum of the set of `x` with `t ≤ μ (-∞, x]`, a set which contains
every number above each of its elements.

* It is `0` when the set is empty, which happens when `t` exceeds the total mass of `μ`, and
  when the set is not bounded below, which happens when `t ≤ 0`. For the standard Gaussian and
  `t = 1` the set is empty and the value is `0`.
* **For a finite measure** and `0 < t < μ univ` the infimum is attained, by continuity from
  above: the quantile is the smallest `x` with `t ≤ μ (-∞, x]` (`quantile_le_iff`). For
  `t = μ univ > 0` it is so when the mass is attained on a half line, as it is for a measure
  with support bounded above. (For the zero measure and `t = 0` every `x` qualifies and there
  is no smallest one.)
* **For an infinite measure the infimum need not be attained**, at any level. The measure
  `∑ n ≥ 1, dirac (5 + 1 / n)` gives mass `0` to `(-∞, 5]` and infinite mass to `(-∞, x]` for
  `x > 5`, so its quantile function is `5` on `(0, ∞)`, and the half line `(-∞, 5]` that ends
  at the quantile has mass `0`.
  `quantile_top_smul_restrict_Ioi` proves the same for `∞ • volume` on a half line.

The mass `μ (-∞, x]` is compared with `t` in `ℝ≥0∞`, so that the definition is the stated
infimum for an infinite measure too: the quantile function of `∞ • dirac a` is `a` on `(0, ∞)`
(`quantile_top_smul_dirac`). With the real number `μ.real (-∞, x]`, which is `0` for an infinite
mass, it would be the junk value `0`. For a finite measure the two agree
(`quantile_eq_sInf_real`).
-/

@[expose] public section

namespace MeasureTheory.Measure

/-- The **quantile function** of a measure on the real line: `quantile μ t` is the infimum of
the `x` such that `t ≤ μ (-∞, x]`. For a finite measure and `0 < t < μ univ` it is the smallest
such `x` (`quantile_le_iff`). For an infinite measure the infimum need not be attained, and for
`t ≤ 0` or `t` above the total mass the value is a convention; see the header. -/
noncomputable def quantile (μ : Measure ℝ) (t : ℝ) : ℝ :=
  sInf {x : ℝ | ENNReal.ofReal t ≤ μ (Set.Iic x)}

/-- For a finite measure the quantile function can be computed with the real-valued mass. -/
theorem quantile_eq_sInf_real (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    quantile μ t = sInf {x : ℝ | t ≤ μ.real (Set.Iic x)} := by
  have hset : {x : ℝ | ENNReal.ofReal t ≤ μ (Set.Iic x)} = {x : ℝ | t ≤ μ.real (Set.Iic x)} := by
    ext x
    exact ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)
  rw [quantile, hset]

/-- The quantile function of an infinite point mass at `a` is `a`. -/
theorem quantile_top_smul_dirac (a : ℝ) {t : ℝ} (ht : 0 < t) :
    quantile ((⊤ : ENNReal) • dirac a) t = a := by
  have hset : {x : ℝ | ENNReal.ofReal t ≤ ((⊤ : ENNReal) • dirac a) (Set.Iic x)} = Set.Ici a := by
    ext x
    by_cases hx : a ≤ x
    · simp [dirac_apply' _ measurableSet_Iic, hx]
    · simp [dirac_apply' _ measurableSet_Iic, hx, ht]
  rw [quantile, hset, csInf_Ici]

/-- **For a finite measure the quantile is a minimum**, at every level `0 < t < μ univ`: the
quantile is at most `x` exactly when `(-∞, x]` has mass at least `t`. In particular
`t ≤ μ (-∞, quantile μ t]`. This is continuity from above of a finite measure, and fails for an
infinite one (`quantile_top_smul_restrict_Ioi`). -/
theorem quantile_le_iff (μ : Measure ℝ) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t)
    (ht' : ENNReal.ofReal t < μ Set.univ) {x : ℝ} :
    quantile μ t ≤ x ↔ ENNReal.ofReal t ≤ μ (Set.Iic x) := by
  have ht0 : 0 < ENNReal.ofReal t := ENNReal.ofReal_pos.2 ht
  set S : Set ℝ := {x : ℝ | ENNReal.ofReal t ≤ μ (Set.Iic x)} with hS
  have hup : ∀ {a b : ℝ}, a ∈ S → a ≤ b → b ∈ S := fun ha hab ↦
    le_trans ha (measure_mono (Set.Iic_subset_Iic.2 hab))
  -- the set of thresholds is not empty
  have hne : S.Nonempty := by
    have h := (tendsto_measure_Iic_atTop μ).eventually (lt_mem_nhds ht')
    obtain ⟨x, hx⟩ := h.exists
    exact ⟨x, hx.le⟩
  -- it is bounded below
  have hbdd : BddBelow S := by
    have hanti : Antitone fun n : ℕ ↦ Set.Iic (-(n : ℝ)) := fun n m hnm ↦
      Set.Iic_subset_Iic.2 (neg_le_neg (by exact_mod_cast hnm))
    have hinter : ⋂ n : ℕ, Set.Iic (-(n : ℝ)) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (-y)
      have := Set.mem_iInter.1 hy n
      rw [Set.mem_Iic] at this
      linarith
    have h := hanti.measure_iInter (μ := μ) (fun n ↦ measurableSet_Iic.nullMeasurableSet)
      ⟨0, measure_ne_top μ _⟩
    rw [hinter, measure_empty] at h
    obtain ⟨n, hn⟩ := (iInf_lt_iff.1 (h ▸ ht0))
    refine ⟨-(n : ℝ), fun y hy ↦ ?_⟩
    by_contra hcon
    exact absurd (le_trans hy (measure_mono (Set.Iic_subset_Iic.2 (not_le.1 hcon).le)))
      (not_le.2 hn)
  -- and contains its infimum
  have hmem : sInf S ∈ S := by
    have hanti : Antitone fun n : ℕ ↦ Set.Iic (sInf S + 1 / ((n : ℝ) + 1)) := fun n m hnm ↦ by
      have h1 : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hnm
      have h0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 := one_div_le_one_div_of_le h0 h1
      exact Set.Iic_subset_Iic.2 (by linarith)
    have hinter : ⋂ n : ℕ, Set.Iic (sInf S + 1 / ((n : ℝ) + 1)) = Set.Iic (sInf S) := by
      ext y
      simp only [Set.mem_iInter, Set.mem_Iic]
      refine ⟨fun h ↦ ?_, fun h n ↦ h.trans (le_add_of_nonneg_right (by positivity))⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact (h n).trans (by linarith)
    have h := hanti.measure_iInter (μ := μ) (fun n ↦ measurableSet_Iic.nullMeasurableSet)
      ⟨0, measure_ne_top μ _⟩
    rw [hinter] at h
    change ENNReal.ofReal t ≤ μ (Set.Iic (sInf S))
    rw [h]
    refine le_iInf fun n ↦ ?_
    obtain ⟨s, hs, hlt⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right (sInf S) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact hup hs hlt.le
  exact ⟨fun h ↦ hup hmem h, fun h ↦ csInf_le hbdd h⟩

/-- For a finite measure and a level `0 < t < μ univ`, the half line up to the quantile has
mass at least `t`. -/
theorem le_measure_Iic_quantile (μ : Measure ℝ) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t)
    (ht' : ENNReal.ofReal t < μ Set.univ) : ENNReal.ofReal t ≤ μ (Set.Iic (quantile μ t)) :=
  (quantile_le_iff μ ht ht').1 le_rfl

/-- **For an infinite measure the quantile is an infimum that need not be attained.** The
measure `∞ • volume` on `(a, ∞)` gives mass `0` to `(-∞, a]` and infinite mass to `(-∞, x]` for
every `x > a`. Its quantile function is `a` at every level `t > 0`, and no half line of mass at
least `t` ends at `a`. -/
theorem quantile_top_smul_restrict_Ioi (a : ℝ) {t : ℝ} (ht : 0 < t) :
    quantile ((⊤ : ENNReal) • (volume : Measure ℝ).restrict (Set.Ioi a)) t = a ∧
      ((⊤ : ENNReal) • (volume : Measure ℝ).restrict (Set.Ioi a)) (Set.Iic a) = 0 := by
  have hmass : ∀ x : ℝ, ((⊤ : ENNReal) • (volume : Measure ℝ).restrict (Set.Ioi a)) (Set.Iic x) =
      ⊤ * ENNReal.ofReal (x - a) := fun x ↦ by
    rw [smul_apply, Measure.restrict_apply measurableSet_Iic, smul_eq_mul]
    have : Set.Iic x ∩ Set.Ioi a = Set.Ioc a x := by
      ext y
      simp [and_comm]
    rw [this, Real.volume_Ioc]
  have hset : {x : ℝ | ENNReal.ofReal t ≤
      ((⊤ : ENNReal) • (volume : Measure ℝ).restrict (Set.Ioi a)) (Set.Iic x)} = Set.Ioi a := by
    ext x
    simp only [Set.mem_ofPred_eq, hmass, Set.mem_Ioi]
    by_cases hx : a < x
    · simp [hx, ENNReal.top_mul (ENNReal.ofReal_pos.2 (sub_pos.2 hx)).ne']
    · simp [hx, ENNReal.ofReal_of_nonpos (sub_nonpos.2 (not_lt.1 hx)), ht]
  refine ⟨by rw [quantile, hset, csInf_Ioi], ?_⟩
  rw [hmass, sub_self, ENNReal.ofReal_zero, mul_zero]

/-- The quantile function of the zero measure is the junk value `0`. -/
theorem quantile_zero {t : ℝ} (ht : 0 < t) : quantile 0 t = 0 := by
  have hset : {x : ℝ | t ≤ (0 : Measure ℝ).real (Set.Iic x)} = ∅ := by
    ext x
    simp [ht]
  rw [quantile_eq_sInf_real, hset, Real.sInf_empty]

/-- The quantile function of a Dirac mass at `a` is constant equal to `a` on `(0, 1]`. -/
theorem quantile_dirac (a : ℝ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    quantile (dirac a) t = a := by
  have hset : {x : ℝ | t ≤ (dirac a).real (Set.Iic x)} = Set.Ici a := by
    ext x
    by_cases hx : a ≤ x
    · simpa [Measure.real, dirac_apply' _ measurableSet_Iic, hx] using ht'
    · simpa [Measure.real, dirac_apply' _ measurableSet_Iic, hx] using ht
  rw [quantile_eq_sInf_real, hset, csInf_Ici]

/-- The distribution function of the empirical measure of a nondecreasing family: at least
`k + 1` of the `N` points are at most `y` if and only if the point of index `k` is. -/
theorem le_real_Iic_empirical_iff_of_monotone {N : ℕ} {x : Fin N → ℝ} (hx : Monotone x)
    (k : Fin N) (y : ℝ) :
    (k + 1 : ℝ) / N ≤ (empirical x).real (Set.Iic y) ↔ x k ≤ y := by
  classical
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 k.pos
  have hreal : (empirical x).real (Set.Iic y) =
      (N : ℝ)⁻¹ * (Finset.univ.filter fun i ↦ x i ∈ Set.Iic y).card := by
    rw [empirical_real_apply x measurableSet_Iic, Fintype.card_fin]
  rw [hreal, div_eq_inv_mul, mul_le_mul_iff_right₀ (inv_pos.2 hN)]
  constructor
  · intro h
    by_contra hy
    have hsub : (Finset.univ.filter fun i ↦ x i ∈ Set.Iic y) ⊆ Finset.Iio k := fun i hi ↦ by
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_Iio]
      by_contra hik
      exact hy ((hx (not_lt.1 hik)).trans hi.2)
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    have hcard' : ((Finset.univ.filter fun i ↦ x i ∈ Set.Iic y).card : ℝ) ≤ k := by
      exact_mod_cast hcard
    linarith
  · intro hy
    have hsub : Finset.Iic k ⊆ (Finset.univ.filter fun i ↦ x i ∈ Set.Iic y) := fun i hi ↦ by
      rw [Finset.mem_Iic] at hi
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hx hi).trans hy⟩
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    exact_mod_cast hcard

/-- The quantile function of the empirical measure of a nondecreasing family lists the family:
its value at `(k + 1) / N` is the point of index `k`. -/
theorem quantile_empirical_of_monotone {N : ℕ} {x : Fin N → ℝ} (hx : Monotone x) (k : Fin N) :
    (empirical x).quantile ((k + 1 : ℝ) / N) = x k := by
  have hset : {y : ℝ | (k + 1 : ℝ) / N ≤ (empirical x).real (Set.Iic y)} = Set.Ici (x k) :=
    Set.ext fun y ↦ le_real_Iic_empirical_iff_of_monotone hx k y
  rw [quantile_eq_sInf_real, hset, csInf_Ici]

/-- The mass that the empirical measure of `x` gives to a half line is a measurable function of
`x`. -/
theorem measurable_empirical_real_Iic {N : ℕ} (y : ℝ) :
    Measurable fun x : Fin N → ℝ ↦ (empirical x).real (Set.Iic y) := by
  classical
  have h : ∀ x : Fin N → ℝ, (empirical x).real (Set.Iic y) =
      (N : ℝ)⁻¹ * ∑ i, (Set.Iic y).indicator (fun _ ↦ (1 : ℝ)) (x i) := fun x ↦ by
    rw [empirical_real_apply x measurableSet_Iic, Fintype.card_fin, Finset.card_filter]
    push_cast
    congr 1
  simp_rw [h]
  refine (Finset.measurable_sum _ fun i _ ↦ ?_).const_mul _
  exact (measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply i)

/-- Sorting a family lists the quantiles of its empirical measure. -/
theorem quantile_empirical_eq_comp_sort {N : ℕ} (x : Fin N → ℝ) (k : Fin N) :
    (empirical x).quantile ((k + 1 : ℝ) / N) = (x ∘ Tuple.sort x) k := by
  rw [← quantile_empirical_of_monotone (Tuple.monotone_sort x) k, empirical_comp_equiv]

/-! ### Distribution functions and intervals -/

section Intervals

open Filter Topology Set

variable {μ ν : Measure ℝ} {δ : ℝ}

private theorem tendsto_real_Iic_left (x : ℝ) (π : Measure ℝ) [IsFiniteMeasure π] :
    Tendsto (fun n : ℕ ↦ π.real (Iic (x - 1 / ((n : ℝ) + 1)))) atTop (𝓝 (π.real (Iio x))) := by
  have hmono : Monotone fun n : ℕ ↦ Iic (x - 1 / ((n : ℝ) + 1)) := fun m n hmn ↦
    Iic_subset_Iic.2 (by gcongr)
  have hunion : ⋃ n : ℕ, Iic (x - 1 / ((n : ℝ) + 1)) = Iio x := by
    ext y
    simp only [mem_iUnion, mem_Iic, mem_Iio]
    constructor
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
      exact ⟨n, by linarith⟩
  have h1 := tendsto_measure_iUnion_atTop (μ := π) hmono
  rw [hunion] at h1
  exact (ENNReal.tendsto_toReal (measure_ne_top π _)).comp h1

/-- An atomless probability measure attains each interior level at its quantile. -/
theorem real_Iic_quantile [IsProbabilityMeasure μ] (hμ : ∀ x, μ {x} = 0)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) : μ.real (Iic (μ.quantile t)) = t := by
  have hq (y : ℝ) : μ.quantile t ≤ y ↔ t ≤ μ.real (Iic y) := by
    rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact quantile_le_iff μ ht (by rwa [measure_univ, ENNReal.ofReal_lt_one])
  refine le_antisymm ?_ ((hq _).mp le_rfl)
  rw [measureReal_def, ← measure_congr (Iio_ae_eq_Iic' (hμ (μ.quantile t)))]
  refine le_of_tendsto' (tendsto_real_Iic_left _ μ) fun n ↦ ?_
  exact (lt_of_not_ge fun h ↦ (not_le_of_gt (sub_lt_self _ (by positivity))) ((hq _).mpr h)).le

/-- Testing at the interior quantiles of an atomless reference law costs at most one grid
step in uniform CDF error. The comparison law may have atoms. -/
theorem abs_real_Iic_sub_le_of_quantile_grid [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ x, μ {x} = 0) {N : ℕ} (hN : 0 < N) (hδ : 0 ≤ δ)
    (h : ∀ j : ℕ, 0 < j → j < N →
      |μ.real (Iic (μ.quantile ((j : ℝ) / N))) - ν.real (Iic (μ.quantile ((j : ℝ) / N)))| ≤ δ)
    (x : ℝ) :
    |μ.real (Iic x) - ν.real (Iic x)| ≤ δ + 1 / N := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  let j := min ⌊μ.real (Iic x) * N⌋₊ (N - 1)
  have hj : j < N := lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hlo : (j : ℝ) / N ≤ μ.real (Iic x) := by
    rw [div_le_iff₀ hp]
    exact le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le (by positivity))
  have hup : μ.real (Iic x) ≤ (j : ℝ) / N + 1 / N := by
    rw [← add_div, le_div_iff₀ hp]
    unfold j
    rw [Nat.cast_min, ← min_add_add_right, le_min_iff]
    refine ⟨(Nat.lt_floor_add_one _).le, ?_⟩
    rw [Nat.cast_sub hN, Nat.cast_one, sub_add_cancel]
    exact mul_le_of_le_one_left hp.le measureReal_le_one
  have grid (i : ℕ) (hi : 0 < i) (hi' : i < N) :
      |(i : ℝ) / N - ν.real (Iic (μ.quantile ((i : ℝ) / N)))| ≤ δ ∧
      (μ.quantile ((i : ℝ) / N) ≤ x ↔ (i : ℝ) / N ≤ μ.real (Iic x)) := by
    have ht : 0 < (i : ℝ) / N := by positivity
    have ht' : (i : ℝ) / N < 1 := (div_lt_one hp).mpr (by exact_mod_cast hi')
    constructor
    · simpa only [real_Iic_quantile hμ ht ht'] using h i hi hi'
    · rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
      exact quantile_le_iff μ ht (by rwa [measure_univ, ENNReal.ofReal_lt_one])
  rw [abs_le]
  constructor
  · by_cases he : j + 1 = N
    · have he' : (j : ℝ) / N + 1 / N = 1 := by
        rw [← add_div, div_eq_one_iff_eq hp.ne']
        exact_mod_cast he
      linarith [measureReal_le_one (μ := ν) (s := Iic x)]
    have hj' : j + 1 < N := by omega
    obtain ⟨hb, hq⟩ := grid (j + 1) (by omega) hj'
    have hlt : μ.real (Iic x) < ((j + 1 : ℕ) : ℝ) / N := by
      rw [lt_div_iff₀ hp, Nat.cast_add, Nat.cast_one]
      have heq : j = ⌊μ.real (Iic x) * N⌋₊ := by unfold j at *; omega
      rw [heq]
      exact Nat.lt_floor_add_one _
    have hm := measureReal_mono (μ := ν) (Iic_subset_Iic.mpr (lt_of_not_ge
      (mt hq.mp hlt.not_ge)).le)
    rw [Nat.cast_add, Nat.cast_one, add_div] at hb hm
    linarith [(abs_le.mp hb).1]
  · by_cases hz : j = 0
    · rw [hz, Nat.cast_zero, zero_div] at hup
      linarith [measureReal_nonneg (μ := ν) (s := Iic x)]
    obtain ⟨hb, hq⟩ := grid j (by omega) hj
    have hm := measureReal_mono (μ := ν) (Iic_subset_Iic.mpr (hq.mpr hlo))
    linarith [(abs_le.mp hb).2]

/-- A bound on the difference of two distribution functions holds for the open half lines too:
`(-∞, x)` is the increasing union of the half lines `(-∞, x - 1 / (n + 1)]`. -/
theorem abs_real_Iio_sub_le_of_forall_Iic [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x, |μ.real (Iic x) - ν.real (Iic x)| ≤ δ) (x : ℝ) :
    |μ.real (Iio x) - ν.real (Iio x)| ≤ δ := by
  have hlim := fun (π : Measure ℝ) (hπ : IsFiniteMeasure π) ↦ tendsto_real_Iic_left x π
  exact le_of_tendsto' (((hlim μ inferInstance).sub (hlim ν inferInstance)).abs) fun n ↦ h _

/-- **Two probability measures on the real line whose distribution functions differ by at most
`δ` differ by at most `2 δ` on every interval**, open, closed, half open, bounded or not: an
interval is a difference of two half lines, each open or closed. -/
theorem abs_real_sub_le_of_ordConnected [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ x, |μ.real (Iic x) - ν.real (Iic x)| ≤ δ) {I : Set ℝ} (hI : I.OrdConnected) :
    |μ.real I - ν.real I| ≤ 2 * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h 0)
  have h' := abs_real_Iio_sub_le_of_forall_Iic h
  -- a difference of two sets that are comparable
  have key : ∀ D₁ D₂ : Set ℝ, MeasurableSet D₂ → (D₁ ⊆ D₂ ∨ D₂ ⊆ D₁) →
      |μ.real D₁ - ν.real D₁| ≤ δ → |μ.real D₂ - ν.real D₂| ≤ δ →
      |μ.real (D₁ \ D₂) - ν.real (D₁ \ D₂)| ≤ 2 * δ := by
    intro D₁ D₂ hD₂ hc h1 h2
    rcases hc with hc | hc
    · rw [sdiff_eq_empty.2 hc]
      simpa using hδ
    · have e1 := measureReal_sdiff_add_inter (μ := μ) (s := D₁) hD₂
      have e2 := measureReal_sdiff_add_inter (μ := ν) (s := D₁) hD₂
      rw [inter_eq_right.2 hc] at e1 e2
      have h1' := abs_le.1 h1
      have h2' := abs_le.1 h2
      rw [abs_le]
      constructor <;> linarith
  have huniv : |μ.real univ - ν.real univ| ≤ δ := by simpa using hδ
  set a := sInf I
  set b := sSup I
  rcases (isPreconnected_iff_ordConnected.2 hI).mem_intervals with
    hs | hs | hs | hs | hs | hs | hs | hs | hs | hs
  · rw [hs, show Icc a b = Iic b \ Iio a by ext y; simp]
    refine key _ _ measurableSet_Iio ?_ (h b) (h' a)
    rcases le_or_gt a b with hab | hab
    · exact Or.inr fun y (hy : y < a) ↦ (hy.trans_le hab).le
    · exact Or.inl fun y (hy : y ≤ b) ↦ hy.trans_lt hab
  · rw [hs, show Ico a b = Iio b \ Iio a by ext y; simp]
    refine key _ _ measurableSet_Iio ?_ (h' b) (h' a)
    rcases le_total a b with hab | hab
    · exact Or.inr (Iio_subset_Iio hab)
    · exact Or.inl (Iio_subset_Iio hab)
  · rw [hs, show Ioc a b = Iic b \ Iic a by ext y; simp]
    refine key _ _ measurableSet_Iic ?_ (h b) (h a)
    rcases le_total a b with hab | hab
    · exact Or.inr (Iic_subset_Iic.2 hab)
    · exact Or.inl (Iic_subset_Iic.2 hab)
  · rw [hs, show Ioo a b = Iio b \ Iic a by ext y; simp]
    refine key _ _ measurableSet_Iic ?_ (h' b) (h a)
    rcases lt_or_ge a b with hab | hab
    · exact Or.inr fun y (hy : y ≤ a) ↦ hy.trans_lt hab
    · exact Or.inl fun y (hy : y < b) ↦ (hy.trans_le hab).le
  · rw [hs, show Ici a = univ \ Iio a by ext y; simp]
    exact key _ _ measurableSet_Iio (Or.inr (subset_univ _)) huniv (h' a)
  · rw [hs, show Ioi a = univ \ Iic a by ext y; simp]
    exact key _ _ measurableSet_Iic (Or.inr (subset_univ _)) huniv (h a)
  · rw [hs]
    linarith [h b]
  · rw [hs]
    linarith [h' b]
  · rw [hs]
    linarith
  · rw [hs]
    simpa using hδ

end Intervals

end MeasureTheory.Measure

open MeasureTheory in
/-- Sorting a configuration of real numbers is measurable. -/
theorem measurable_comp_sort {N : ℕ} : Measurable fun x : Fin N → ℝ ↦ x ∘ Tuple.sort x := by
  refine measurable_pi_iff.2 fun k ↦ measurable_of_Iic fun y ↦ ?_
  have h : (fun x : Fin N → ℝ ↦ (x ∘ Tuple.sort x) k) ⁻¹' Set.Iic y =
      {x | (k + 1 : ℝ) / N ≤ (Measure.empirical x).real (Set.Iic y)} := by
    ext x
    have h1 := Measure.le_real_Iic_empirical_iff_of_monotone (Tuple.monotone_sort x) k y
    rw [Measure.empirical_comp_equiv] at h1
    exact h1.symm
  rw [h]
  exact measurableSet_le measurable_const (Measure.measurable_empirical_real_Iic y)
