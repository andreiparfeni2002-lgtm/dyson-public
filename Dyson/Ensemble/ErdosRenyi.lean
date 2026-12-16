/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.Ensemble.Hermitian

/-!
# Centred Erdős–Rényi matrices

The adjacency matrix of the Erdős–Rényi random graph `G(n, p)` has independent Bernoulli entries
of parameter `p` above the diagonal and a zero diagonal. Centred and divided by `√(p (1 - p))`
it is a Wigner matrix in the sense of `ProbabilityTheory.IsWigner`, for every `0 < p < 1`: its
entries off the diagonal are centred with variance `1`.

It is the standing example of a Wigner matrix whose entries are not bounded independently of the
size when `p` depends on the size. When `p` is of order `1 / n` the graph is sparse (the
centred matrix is not: its entries at absent edges are `-p / √(p (1 - p))`, not `0`), an entry
is of order `√n` with probability `p`, the Lindeberg condition fails and so does the semicircle
law: see `Dyson/Examples/Lindeberg.lean`.

## Main definitions

* `ProbabilityTheory.centredBernoulli p`: the law of `(B - p) / √(p (1 - p))` for `B` a
  Bernoulli variable of parameter `p`.
* `ProbabilityTheory.centredErdosRenyiEnsemble p n`: the law of the real symmetric matrix with
  zero diagonal and independent centred Bernoulli entries above the diagonal.

## Main results

* `ProbabilityTheory.integral_centredBernoulli`: integrals against the centred Bernoulli
  distribution.
* `ProbabilityTheory.isWigner_centredErdosRenyiEnsemble`: the centred Erdős–Rényi matrix is a
  Wigner matrix.
* `ProbabilityTheory.ae_norm_apply_centredErdosRenyiEnsemble_le`: its entries are bounded by
  `1 / √(p (1 - p))`.
* `ProbabilityTheory.le_setIntegral_norm_sq_apply_centredErdosRenyiEnsemble`: a lower bound for
  the truncated second moments of its entries.
* `ProbabilityTheory.le_centredErdosRenyiEnsemble_forall_ne_apply_eq`: a vertex is isolated with
  probability at least `(1 - p) ^ card n`.
-/

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate ENNReal

namespace ProbabilityTheory

/-- The **centred Bernoulli distribution** of parameter `p`, normalized to variance `1`: the law
of `(B - p) / √(p (1 - p))` for `B` a Bernoulli variable of parameter `p`. It gives mass `p` to
`(1 - p) / √(p (1 - p))` and mass `1 - p` to `-p / √(p (1 - p))`.

The parameter is meant to satisfy `0 < p < 1`. For `p = 0` and `p = 1` the definition gives the
Dirac mass at `0`, and for other values of `p` a measure which is not a probability measure. -/
noncomputable def centredBernoulli (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac ((1 - p) / √(p * (1 - p))) +
    ENNReal.ofReal (1 - p) • Measure.dirac (-p / √(p * (1 - p)))

instance (p : ℝ) : IsFiniteMeasure (centredBernoulli p) := by
  refine ⟨?_⟩
  simp only [centredBernoulli, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

variable {p : ℝ}

theorem isProbabilityMeasure_centredBernoulli (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (centredBernoulli p) := by
  refine ⟨?_⟩
  simp only [centredBernoulli, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp (sub_nonneg.2 hp1)]
  simp

/-- Integrating against the centred Bernoulli distribution. -/
theorem integral_centredBernoulli {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hp : 0 ≤ p) (hp1 : p ≤ 1) (f : ℝ → E) :
    ∫ x, f x ∂centredBernoulli p =
      p • f ((1 - p) / √(p * (1 - p))) + (1 - p) • f (-p / √(p * (1 - p))) := by
  have h1 : ∀ a : ℝ, Integrable f (Measure.dirac a) := fun a ↦ integrable_dirac (by simp)
  rw [centredBernoulli, integral_add_measure ((h1 _).smul_measure ENNReal.ofReal_ne_top)
    ((h1 _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal (sub_nonneg.2 hp1)]

/-- A property of the two points holds almost surely for the centred Bernoulli distribution. -/
theorem ae_centredBernoulli {q : ℝ → Prop} (h1 : q ((1 - p) / √(p * (1 - p))))
    (h2 : q (-p / √(p * (1 - p)))) : ∀ᵐ x ∂centredBernoulli p, q x := by
  rw [centredBernoulli, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (by simpa [ae_dirac_eq] using h1) _,
    Measure.ae_smul_measure (by simpa [ae_dirac_eq] using h2) _⟩

/-- The centred Bernoulli distribution gives mass at least `1 - p` to the value of an absent
edge. -/
theorem le_centredBernoulli_singleton (p : ℝ) :
    ENNReal.ofReal (1 - p) ≤ centredBernoulli p {-p / √(p * (1 - p))} := by
  rw [centredBernoulli]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_singleton _), mul_one]
  exact le_add_self

/-- The centred Bernoulli distribution is carried by `[-1 / √(p (1 - p)), 1 / √(p (1 - p))]`. -/
theorem ae_abs_le_centredBernoulli (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ x ∂centredBernoulli p, |x| ≤ 1 / √(p * (1 - p)) := by
  have hs := Real.sqrt_nonneg (p * (1 - p))
  refine ae_centredBernoulli ?_ ?_
  · rw [abs_div, abs_of_nonneg hs, abs_of_nonneg (sub_nonneg.2 hp1)]
    exact div_le_div_of_nonneg_right (by linarith) hs
  · rw [abs_div, abs_of_nonneg hs, abs_neg, abs_of_nonneg hp]
    exact div_le_div_of_nonneg_right hp1 hs

theorem memLp_id_centredBernoulli (hp : 0 ≤ p) (hp1 : p ≤ 1) (r : ℝ≥0∞) :
    MemLp id r (centredBernoulli p) := by
  have := isProbabilityMeasure_centredBernoulli hp hp1
  exact (MemLp.of_bound aestronglyMeasurable_id _
    (ae_abs_le_centredBernoulli hp hp1)).mono_exponent le_top

/-- The centred Bernoulli distribution is centred. -/
theorem integral_id_centredBernoulli (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ x, x ∂centredBernoulli p = 0 := by
  rw [integral_centredBernoulli hp hp1]
  simp only [smul_eq_mul]
  ring

/-- The centred Bernoulli distribution has variance `1`. -/
theorem integral_sq_centredBernoulli (hp : 0 < p) (hp1 : p < 1) :
    ∫ x, x ^ 2 ∂centredBernoulli p = 1 := by
  have hpos : 0 < p * (1 - p) := mul_pos hp (sub_pos.2 hp1)
  rw [integral_centredBernoulli hp.le hp1.le]
  simp only [smul_eq_mul, div_pow, neg_pow_two, Real.sq_sqrt hpos.le]
  field_simp
  ring

/-! ### Centred Erdős–Rényi matrices -/

section Ensemble

variable (p) (n : Type*) [Fintype n] [LinearOrder n]

/-- The law of the **centred Erdős–Rényi matrix** of parameter `p`: the real symmetric random
matrix with zero diagonal whose entries above the diagonal are independent with the centred
Bernoulli distribution of parameter `p`, normalized to variance `1`. It is the adjacency matrix
of the Erdős–Rényi random graph `G(n, p)`, centred and divided by `√(p (1 - p))`.

This description is for `0 < p < 1`. For `p = 0` and `p = 1` the entries are `0`, by the
convention of `centredBernoulli`, and the matrix is the zero matrix: it is not a function of the
empty or of the complete graph, and an event about its rows is not an event about the graph. -/
noncomputable def centredErdosRenyiEnsemble : Measure (Matrix n n ℝ) :=
  haveI : ∀ q : {q : n × n // q.1 ≤ q.2},
      SigmaFinite (if q.1.1 < q.1.2 then centredBernoulli p else Measure.dirac 0) :=
    fun q ↦ by split_ifs <;> infer_instance
  hermitianEnsemble fun q ↦ if q.1.1 < q.1.2 then centredBernoulli p else Measure.dirac 0

variable {p n}

theorem isProbabilityMeasure_centredErdosRenyiEnsemble (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (centredErdosRenyiEnsemble p n) := by
  have := isProbabilityMeasure_centredBernoulli hp hp1
  unfold centredErdosRenyiEnsemble
  infer_instance

/-- The entries of the centred Erdős–Rényi matrix off the diagonal have the centred Bernoulli
distribution. -/
theorem centredErdosRenyiEnsemble_map_apply_of_ne (hp : 0 ≤ p) (hp1 : p ≤ 1) {i j : n}
    (hij : i ≠ j) :
    (centredErdosRenyiEnsemble p n).map (fun A ↦ A i j) = centredBernoulli p := by
  have := isProbabilityMeasure_centredBernoulli hp hp1
  rcases lt_or_gt_of_ne hij with h | h
  · rw [centredErdosRenyiEnsemble, hermitianEnsemble_map_apply_of_lt h]
    simp only [h, ↓reduceIte]
  · rw [centredErdosRenyiEnsemble, hermitianEnsemble_map_apply_of_gt h]
    simp only [h, ↓reduceIte, conj_trivial]
    exact Measure.map_id'

/-- The diagonal entries of the centred Erdős–Rényi matrix are `0`. -/
theorem centredErdosRenyiEnsemble_map_apply_self (hp : 0 ≤ p) (hp1 : p ≤ 1) (i : n) :
    (centredErdosRenyiEnsemble p n).map (fun A ↦ A i i) = Measure.dirac 0 := by
  have := isProbabilityMeasure_centredBernoulli hp hp1
  rw [centredErdosRenyiEnsemble, hermitianEnsemble_map_apply_self]
  simp only [lt_self_iff_false, ↓reduceIte]
  exact Measure.map_id

/-- The centred Erdős–Rényi matrix has variance `1` off the diagonal and `0` on the diagonal. -/
theorem hasVarianceProfile_centredErdosRenyiEnsemble (hp : 0 < p) (hp1 : p < 1) :
    HasVarianceProfile (Matrix.of fun i j : n ↦ if i = j then (0 : ℝ) else 1)
      (centredErdosRenyiEnsemble p n) := by
  have := isProbabilityMeasure_centredBernoulli hp.le hp1.le
  have h := hasVarianceProfile_hermitianEnsemble
    (ν := fun q : {q : n × n // q.1 ≤ q.2} ↦
      if q.1.1 < q.1.2 then centredBernoulli p else Measure.dirac 0)
    (fun q ↦ by
      split_ifs
      · exact memLp_id_centredBernoulli hp.le hp1.le 2
      · exact (MemLp.of_bound aestronglyMeasurable_id 0 (by simp [ae_dirac_eq])).mono_exponent
          le_top)
    (fun q ↦ by
      split_ifs
      · exact integral_id_centredBernoulli hp.le hp1.le
      · simp)
  rw [centredErdosRenyiEnsemble]
  convert h using 1
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp only [Matrix.of_apply, hij, ↓reduceIte, min_lt_max.2 hij, Real.norm_eq_abs, sq_abs]
    exact (integral_sq_centredBernoulli hp hp1).symm

/-- The centred Erdős–Rényi matrix is a Wigner matrix, for every `0 < p < 1`. -/
theorem isWigner_centredErdosRenyiEnsemble (hp : 0 < p) (hp1 : p < 1) :
    IsWigner (centredErdosRenyiEnsemble p n) :=
  ⟨_, hasVarianceProfile_centredErdosRenyiEnsemble hp hp1, fun i j hij ↦ by simp [hij]⟩

/-- The entries of the centred Erdős–Rényi matrix are bounded by `1 / √(p (1 - p))`. -/
theorem ae_norm_apply_centredErdosRenyiEnsemble_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (i j : n) :
    ∀ᵐ A ∂centredErdosRenyiEnsemble p n, ‖A i j‖ ≤ 1 / √(p * (1 - p)) := by
  have h : ∀ᵐ x ∂(centredErdosRenyiEnsemble p n).map (fun A ↦ A i j),
      ‖x‖ ≤ 1 / √(p * (1 - p)) := by
    rcases eq_or_ne i j with rfl | hij
    · rw [centredErdosRenyiEnsemble_map_apply_self hp hp1]
      simp [ae_dirac_eq]
    · rw [centredErdosRenyiEnsemble_map_apply_of_ne hp hp1 hij]
      exact ae_abs_le_centredBernoulli hp hp1
  exact ae_of_ae_map Matrix.measurable_apply.aemeasurable h

/-- The truncated second moment of an entry off the diagonal of the centred Erdős–Rényi matrix
is at least `1 - p`, for every threshold below `(1 - p) / √(p (1 - p))`: the edge alone carries
that much. -/
theorem le_setIntegral_norm_sq_apply_centredErdosRenyiEnsemble (hp : 0 < p) (hp1 : p < 1)
    {i j : n} (hij : i ≠ j) {t : ℝ} (ht : t ≤ (1 - p) / √(p * (1 - p))) :
    1 - p ≤ ∫ A in {A | t ≤ ‖A i j‖}, ‖A i j‖ ^ 2 ∂centredErdosRenyiEnsemble p n := by
  have hpos : 0 < p * (1 - p) := mul_pos hp (sub_pos.2 hp1)
  have hset : MeasurableSet {x : ℝ | t ≤ ‖x‖} :=
    measurableSet_le measurable_const measurable_norm
  have hentry : ∫ A in {A : Matrix n n ℝ | t ≤ ‖A i j‖}, ‖A i j‖ ^ 2
      ∂centredErdosRenyiEnsemble p n =
        ∫ x in {x : ℝ | t ≤ ‖x‖}, ‖x‖ ^ 2 ∂(centredErdosRenyiEnsemble p n).map fun A ↦ A i j :=
    (setIntegral_map hset (measurable_norm.pow_const 2).aestronglyMeasurable
      Matrix.measurable_apply.aemeasurable).symm
  rw [hentry, centredErdosRenyiEnsemble_map_apply_of_ne hp.le hp1.le hij,
    ← integral_indicator hset, integral_centredBernoulli hp.le hp1.le]
  have ha : (1 - p) / √(p * (1 - p)) ∈ {x : ℝ | t ≤ ‖x‖} := by
    change t ≤ ‖(1 - p) / √(p * (1 - p))‖
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.2 hp1.le) (Real.sqrt_nonneg _))]
    exact ht
  have h1 : p • Set.indicator {x : ℝ | t ≤ ‖x‖} (fun x ↦ ‖x‖ ^ 2) ((1 - p) / √(p * (1 - p))) =
      1 - p := by
    rw [Set.indicator_of_mem ha, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hpos.le,
      smul_eq_mul]
    field_simp
  have h2 : 0 ≤ (1 - p) • Set.indicator {x : ℝ | t ≤ ‖x‖} (fun x ↦ ‖x‖ ^ 2)
      (-p / √(p * (1 - p))) :=
    smul_nonneg (sub_nonneg.2 hp1.le) (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
  rw [h1]
  linarith

/-- In the centred Erdős–Rényi matrix, a given vertex is isolated with probability at least
`(1 - p) ^ card n`: the entries of its row off the diagonal are independent, and each is the
value `-p / √(p (1 - p))` of an absent edge with probability at least `1 - p`. -/
theorem le_centredErdosRenyiEnsemble_forall_ne_apply_eq (hp : 0 ≤ p) (hp1 : p ≤ 1) (i : n) :
    ENNReal.ofReal (1 - p) ^ Fintype.card n ≤
      centredErdosRenyiEnsemble p n {A | ∀ j, j ≠ i → A i j = -p / √(p * (1 - p))} := by
  classical
  have := isProbabilityMeasure_centredBernoulli hp hp1
  set b := -p / √(p * (1 - p)) with hb
  let cond : {q : n × n // q.1 ≤ q.2} → Prop := fun q ↦ q.1.1 < q.1.2 ∧ (q.1.1 = i ∨ q.1.2 = i)
  let t : {q : n × n // q.1 ≤ q.2} → Set ℝ := fun q ↦ if cond q then {b} else Set.univ
  have hE : MeasurableSet {A : Matrix n n ℝ | ∀ j, j ≠ i → A i j = b} := by
    have : {A : Matrix n n ℝ | ∀ j, j ≠ i → A i j = b} =
        ⋂ j, ⋂ (_ : j ≠ i), (fun A : Matrix n n ℝ ↦ A i j) ⁻¹' {b} := by
      ext A
      simp
    rw [this]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      Matrix.measurable_apply (measurableSet_singleton b)
  have hsub : Set.pi Set.univ t ⊆
      Matrix.hermitianOfUpper ⁻¹' {A : Matrix n n ℝ | ∀ j, j ≠ i → A i j = b} := by
    intro g hg j hji
    rcases lt_or_gt_of_ne hji with h | h
    · have h1 := hg ⟨(j, i), h.le⟩ (Set.mem_univ _)
      have hc : cond ⟨(j, i), h.le⟩ := ⟨h, Or.inr rfl⟩
      simp only [t, hc, ↓reduceIte, Set.mem_singleton_iff] at h1
      rw [Matrix.hermitianOfUpper_apply_of_gt g h, h1, conj_trivial]
    · have h1 := hg ⟨(i, j), h.le⟩ (Set.mem_univ _)
      have hc : cond ⟨(i, j), h.le⟩ := ⟨h, Or.inl rfl⟩
      simp only [t, hc, ↓reduceIte, Set.mem_singleton_iff] at h1
      rw [Matrix.hermitianOfUpper_apply_of_lt g h, h1]
  have hcard : (Finset.univ.filter cond).card ≤ Fintype.card n := by
    rw [← Finset.card_univ (α := n)]
    refine Finset.card_le_card_of_injOn (fun q ↦ if q.1.1 = i then q.1.2 else q.1.1)
      (fun _ _ ↦ Finset.mem_univ _) ?_
    intro q hq q' hq' hqq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq hq'
    obtain ⟨hlt, hor⟩ := hq
    obtain ⟨hlt', hor'⟩ := hq'
    refine Subtype.ext (Prod.ext ?_ ?_)
    · by_cases h1 : q.1.1 = i <;> by_cases h2 : q'.1.1 = i
      · rw [h1, h2]
      · simp only [h1, h2, ↓reduceIte] at hqq
        have h3 := hor'.resolve_left h2
        exact absurd (hqq ▸ hlt) (by rw [h1, ← h3]; exact lt_asymm hlt')
      · simp only [h1, h2, ↓reduceIte] at hqq
        have h3 := hor.resolve_left h1
        exact absurd (hqq ▸ hlt') (by rw [h2, ← h3]; exact lt_asymm hlt)
      · simpa only [h1, h2, ↓reduceIte] using hqq
    · by_cases h1 : q.1.1 = i <;> by_cases h2 : q'.1.1 = i
      · simpa only [h1, h2, ↓reduceIte] using hqq
      · simp only [h1, h2, ↓reduceIte] at hqq
        have h3 := hor'.resolve_left h2
        exact absurd (hqq ▸ hlt) (by rw [h1, ← h3]; exact lt_asymm hlt')
      · simp only [h1, h2, ↓reduceIte] at hqq
        have h3 := hor.resolve_left h1
        exact absurd (hqq ▸ hlt') (by rw [h2, ← h3]; exact lt_asymm hlt)
      · rw [hor.resolve_left h1, hor'.resolve_left h2]
  rw [centredErdosRenyiEnsemble, hermitianEnsemble,
    Measure.map_apply Matrix.measurable_hermitianOfUpper hE]
  refine le_trans ?_ (measure_mono hsub)
  rw [Measure.pi_pi]
  have hx1 : ENNReal.ofReal (1 - p) ≤ 1 := ENNReal.ofReal_le_one.2 (by linarith)
  calc ENNReal.ofReal (1 - p) ^ Fintype.card n
      ≤ ENNReal.ofReal (1 - p) ^ (Finset.univ.filter cond).card :=
        pow_le_pow_of_le_one zero_le hx1 hcard
    _ = ∏ q : {q : n × n // q.1 ≤ q.2}, if cond q then ENNReal.ofReal (1 - p) else 1 := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    _ ≤ _ := Finset.prod_le_prod fun q _ ↦ by
        by_cases hc : cond q
        · have hlt : q.1.1 < q.1.2 := hc.1
          simp only [hc, ↓reduceIte, t, hlt]
          exact le_centredBernoulli_singleton p
        · by_cases hlt : q.1.1 < q.1.2 <;> simp [hc, t, hlt]

end Ensemble

end ProbabilityTheory
