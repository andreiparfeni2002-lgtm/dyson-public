/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.Ensemble.ErdosRenyi
public import Dyson.GlobalLaw.Semicircle
public import Dyson.LinearAlgebra.Matrix.EigenvaluePerturbation
public import Dyson.Probability.SpectralStatistics
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Lindeberg condition is a hypothesis, not a consequence

The semicircle law of this library is stated for Wigner matrices that satisfy the Lindeberg
condition, `ProbabilityTheory.LindebergCondition`. This file tests that condition, and the law
itself, on centred Erdős–Rényi matrices. Their entries off the diagonal have variance `1` for
every value `0 < p < 1` of the parameter, which may depend on the size `N`, and their diagonal is
zero:

* when `N p (1 - p) → ∞` the Lindeberg condition holds, and the semicircle law with it;
* for `p = 1 / (N + 2)` the Lindeberg condition fails, **and so does the semicircle law**: the
  expected spectral measure of `A / √N` does not converge weakly to the semicircle
  distribution.

So the condition is not implied by the other hypotheses, and the theorem is false without it.
The second statement does not depend on how `LindebergCondition` is defined: it exhibits a
bounded continuous function whose mean spectral integral stays away from the semicircle value.

## The proof that the law fails

A vertex of the graph is isolated when its row of `A` is constant off the diagonal, equal to the
value `b = -p / √(p (1 - p))` of an absent edge. On the vectors supported on the isolated
vertices with coordinates summing to `0`, the matrix `A + b • 1` vanishes, so `-b / √N` is an
eigenvalue of `A / √N` of multiplicity at least the number of isolated vertices minus one
(`Matrix.IsHermitian.le_realSpectralMeasure_real_singleton_of_forall_ne_apply_eq`, by a rank
count). A vertex is isolated with probability at least `(1 - p) ^ N ≥ 1 / 3`
(`le_centredErdosRenyiEnsemble_forall_ne_apply_eq`), and `-b / √N ≤ 1 / N`. So the spectral
measure has expected mass at least about `1 / 3` within `1 / N` of `0`. The tent function
`max (1 - 4 |x|) 0` has mean spectral integral at least `3 / 10` for `N ≥ 100`, and integral at
most `1 / 6` against the semicircle distribution, whose density is at most `1 / π`.

Everything in this file is proved.

## Main results

* `ProbabilityTheory.lindebergCondition_centredErdosRenyiEnsemble`: the Lindeberg condition
  when `N p (1 - p) → ∞`.
* `ProbabilityTheory.not_lindebergCondition_centredErdosRenyiEnsemble`: its failure for
  `p = 1 / (N + 2)`.
* `ProbabilityTheory.exists_isWigner_not_lindebergCondition`: there are Wigner matrices of every
  size that do not satisfy the Lindeberg condition.
* `exists_not_tendsto_integral_integral_realSpectralMeasure_centredErdosRenyiEnsemble`, in the
  namespace `ProbabilityTheory` as the others: for `p = 1 / (N + 2)` the semicircle law fails
  in expectation.
* `not_tendstoWeaklyInProbability_realSpectralMeasure_centredErdosRenyiEnsemble`,
  `not_tendstoWeaklyAE_realSpectralMeasure_centredErdosRenyiEnsemble`: it fails in probability
  and almost surely, on every probability space carrying such matrices.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace ProbabilityTheory

/-- **The Lindeberg condition for centred Erdős–Rényi matrices**: it holds when
`N p (1 - p) → ∞`, where `p` may depend on `N`. The entries are bounded by `1 / √(p (1 - p))`,
which is then negligible against `√N`. -/
theorem lindebergCondition_centredErdosRenyiEnsemble {p : ℕ → ℝ} (hp : ∀ N, 0 ≤ p N)
    (hp1 : ∀ N, p N ≤ 1) (h : Tendsto (fun N : ℕ ↦ N * (p N * (1 - p N))) atTop atTop) :
    LindebergCondition fun N ↦ centredErdosRenyiEnsemble (p N) (Fin N) := by
  refine lindebergCondition_of_eventually_ae_norm_lt fun η hη ↦ ?_
  filter_upwards [h.eventually_gt_atTop (1 / η ^ 2)] with N hN i j
  filter_upwards [ae_norm_apply_centredErdosRenyiEnsemble_le (hp N) (hp1 N) i j] with A hA
  refine hA.trans_lt ?_
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hσ0 : 0 ≤ p N * (1 - p N) := mul_nonneg (hp N) (sub_nonneg.2 (hp1 N))
  have hpos : 0 < (N : ℝ) * (p N * (1 - p N)) := lt_trans (by positivity) hN
  have hσ : 0 < p N * (1 - p N) := lt_of_le_of_ne hσ0 fun h0 ↦ by
    rw [← h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  rw [div_lt_iff₀ (Real.sqrt_pos.2 hσ), mul_assoc, ← Real.sqrt_mul hN0]
  have h1 : 1 / η < √((N : ℝ) * (p N * (1 - p N))) := by
    rw [Real.lt_sqrt (by positivity), div_pow, one_pow]
    exact hN
  calc (1 : ℝ) = η * (1 / η) := by field_simp
    _ < η * √((N : ℝ) * (p N * (1 - p N))) := mul_lt_mul_of_pos_left h1 hη

/-- **Variance `1` is not enough for the Lindeberg condition**: the centred Erdős–Rényi matrices
of parameter `p = 1 / (N + 2)` are Wigner matrices and do not satisfy the Lindeberg condition.
Each entry off the diagonal is `√(N + 1)` with probability `1 / (N + 2)`, and this event carries
the second moment `1 - p` beyond the threshold `√N / 2`. -/
theorem not_lindebergCondition_centredErdosRenyiEnsemble :
    ¬LindebergCondition fun N : ℕ ↦ centredErdosRenyiEnsemble (1 / ((N : ℝ) + 2)) (Fin N) := by
  intro hL
  have hp : ∀ N : ℕ, (0 : ℝ) < 1 / ((N : ℝ) + 2) := fun N ↦ by positivity
  have hp1 : ∀ N : ℕ, 1 / ((N : ℝ) + 2) < 1 := fun N ↦ by
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hint : ∀ (N : ℕ) (i j : Fin N), Integrable (fun A : Matrix (Fin N) (Fin N) ℝ ↦ ‖A i j‖ ^ 2)
      (centredErdosRenyiEnsemble (1 / ((N : ℝ) + 2)) (Fin N)) := fun N i j ↦
    ((hasVarianceProfile_centredErdosRenyiEnsemble (hp N) (hp1 N)).memLp i j).integrable_norm_pow
      (by norm_num)
  have hlim := hL.tendsto_setIntegral hint (η := 1 / 2) (by norm_num)
  -- every term off the diagonal is at least `1 / 2`
  have hterm : ∀ (N : ℕ) (i j : Fin N), i ≠ j →
      (1 / 2 : ℝ) ≤ ∫ A in {A | 1 / 2 * √(N : ℝ) ≤ ‖A i j‖}, ‖A i j‖ ^ 2
        ∂centredErdosRenyiEnsemble (1 / ((N : ℝ) + 2)) (Fin N) := fun N i j hij ↦ by
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hle : 1 / 2 * √(N : ℝ) ≤ (1 - 1 / ((N : ℝ) + 2)) /
        √(1 / ((N : ℝ) + 2) * (1 - 1 / ((N : ℝ) + 2))) := by
      have hsq : (1 - 1 / ((N : ℝ) + 2)) / √(1 / ((N : ℝ) + 2) * (1 - 1 / ((N : ℝ) + 2))) =
          √((N : ℝ) + 1) := by
        have h1 : 1 - 1 / ((N : ℝ) + 2) = ((N : ℝ) + 1) / ((N : ℝ) + 2) := by field_simp; ring
        have h2 : 1 / ((N : ℝ) + 2) * (((N : ℝ) + 1) / ((N : ℝ) + 2)) =
            ((N : ℝ) + 1) / ((N : ℝ) + 2) ^ 2 := by field_simp
        rw [h1, h2, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity),
          div_div_eq_mul_div, div_mul_cancel₀ _ (by positivity), Real.div_sqrt]
      rw [hsq]
      calc 1 / 2 * √(N : ℝ) ≤ 1 * √(N : ℝ) :=
            mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
        _ = √(N : ℝ) := one_mul _
        _ ≤ √((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    refine le_trans ?_ (le_setIntegral_norm_sq_apply_centredErdosRenyiEnsemble (hp N) (hp1 N)
      hij hle)
    rw [le_sub_comm, div_le_iff₀ (by positivity)]
    linarith
  -- so the normalized sum is at least `1 / 4` from `N = 2` on
  have hlow : ∀ᶠ N : ℕ in atTop, (1 / 4 : ℝ) ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
      ∫ A in {A | 1 / 2 * √(N : ℝ) ≤ ‖A i j‖}, ‖A i j‖ ^ 2
        ∂centredErdosRenyiEnsemble (1 / ((N : ℝ) + 2)) (Fin N) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hsum : ((N : ℝ) ^ 2 - N) * (1 / 2) ≤ ∑ i : Fin N, ∑ j : Fin N,
        ∫ A in {A | 1 / 2 * √(N : ℝ) ≤ ‖A i j‖}, ‖A i j‖ ^ 2
          ∂centredErdosRenyiEnsemble (1 / ((N : ℝ) + 2)) (Fin N) := by
      have h1 : ∑ i : Fin N, ∑ j : Fin N, (if i = j then (0 : ℝ) else 1 / 2) =
          ((N : ℝ) ^ 2 - N) * (1 / 2) := by
        have h0 : ∀ i j : Fin N, (if i = j then (0 : ℝ) else 1 / 2) =
            1 / 2 - if i = j then 1 / 2 else 0 := fun i j ↦ by split_ifs <;> simp
        simp_rw [h0, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [← h1]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs with hij
      · exact integral_nonneg fun A ↦ by positivity
      · exact hterm N i j hij
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith
  have := ge_of_tendsto hlim hlow
  norm_num at this

/-- **The Lindeberg condition is not implied by the other hypotheses of the semicircle law**:
there are Wigner matrices of every size that do not satisfy it. -/
theorem exists_isWigner_not_lindebergCondition :
    ∃ μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℝ),
      (∀ N, IsWigner (μ N)) ∧ ¬LindebergCondition μ :=
  ⟨fun N ↦ centredErdosRenyiEnsemble (1 / ((N : ℝ) + 2)) (Fin N),
    fun N ↦ isWigner_centredErdosRenyiEnsemble (by positivity) (by
      rw [div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith),
    not_lindebergCondition_centredErdosRenyiEnsemble⟩

/-! ### The semicircle law fails -/

/-- **Isolated vertices put mass near `0`.** For the centred Erdős–Rényi matrix `A` on `n`
vertices and a nonnegative bounded continuous function `f`, the mean of `∫ f` against the
spectral measure of `c A` is at least `f (q) * ((1 - p) ^ card n - 1 / card n)`, where
`q = c p / √(p (1 - p))`: the number `q` is an eigenvalue of `c A` of multiplicity at least the
number of isolated vertices minus one, and a vertex is isolated with probability at least
`(1 - p) ^ card n`. -/
theorem le_integral_integral_realSpectralMeasure_centredErdosRenyiEnsemble {p : ℝ}
    {n : Type*} [Fintype n] [LinearOrder n] [Nonempty n] (hp : 0 < p) (hp1 : p < 1)
    (f : BoundedContinuousFunction ℝ ℝ) (hf : ∀ x, 0 ≤ f x) (c : ℝ) :
    f (c * (p / √(p * (1 - p)))) * ((1 - p) ^ Fintype.card n - (Fintype.card n : ℝ)⁻¹) ≤
      ∫ A, (∫ x, f x ∂(c • A).realSpectralMeasure) ∂centredErdosRenyiEnsemble p n := by
  classical
  have hprob := isProbabilityMeasure_centredErdosRenyiEnsemble (n := n) hp.le hp1.le
  set μ := centredErdosRenyiEnsemble p n with hμ
  set b := -p / √(p * (1 - p)) with hb
  have hq : c * (p / √(p * (1 - p))) = -(c * b) := by rw [hb]; ring
  have hH : ∀ᵐ A ∂μ, A.IsHermitian :=
    (hasVarianceProfile_centredErdosRenyiEnsemble hp hp1).isHermitian
  have hD : ∀ᵐ A ∂μ, ∀ i, A i i = 0 := ae_all_iff.2 fun i ↦ by
    have h : ∀ᵐ x ∂μ.map (fun A ↦ A i i), x = 0 := by
      rw [hμ, centredErdosRenyiEnsemble_map_apply_self hp.le hp1.le]
      simp [ae_dirac_eq]
    exact ae_of_ae_map Matrix.measurable_apply.aemeasurable h
  let E : n → Set (Matrix n n ℝ) := fun i ↦ {A | ∀ j, j ≠ i → A i j = b}
  have hE : ∀ i, MeasurableSet (E i) := fun i ↦ by
    have : E i = ⋂ j, ⋂ (_ : j ≠ i), (fun A : Matrix n n ℝ ↦ A i j) ⁻¹' {b} := by
      ext A
      simp [E]
    rw [this]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      Matrix.measurable_apply (measurableSet_singleton b)
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hfq : 0 ≤ f (-(c * b)) := hf _
  -- the integrand is at least a multiple of the number of isolated vertices minus one
  have hFint : Integrable (fun A : Matrix n n ℝ ↦ ∫ x, f x ∂(c • A).realSpectralMeasure) μ := by
    have h := (isRandomProbabilityMeasure_realSpectralMeasure (𝕜 := ℝ) hH c).integrable_integral f
    simpa using h
  have hGint : Integrable (fun A : Matrix n n ℝ ↦ f (-(c * b)) *
      ((Fintype.card n : ℝ)⁻¹ * (∑ i, (E i).indicator (fun _ ↦ (1 : ℝ)) A - 1))) μ :=
    (((integrable_finsetSum _ fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hE i)).sub
      (integrable_const 1)).const_mul _).const_mul _
  have hle : ∀ᵐ A ∂μ, f (-(c * b)) *
      ((Fintype.card n : ℝ)⁻¹ * (∑ i, (E i).indicator (fun _ ↦ (1 : ℝ)) A - 1)) ≤
      ∫ x, f x ∂(c • A).realSpectralMeasure := by
    filter_upwards [hH, hD] with A hA hdiag
    have h1 := hA.le_realSpectralMeasure_real_singleton_of_forall_ne_apply_eq hdiag c b
    have hcard : (Fintype.card {i // ∀ j, j ≠ i → A i j = b} : ℝ) =
        ∑ i, (E i).indicator (fun _ ↦ (1 : ℝ)) A := by
      rw [Fintype.card_subtype, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : ∀ j, j ≠ i → A i j = b
      · rw [Set.indicator_of_mem (show A ∈ E i from h), ite_eq_left h]
      · rw [Set.indicator_of_notMem (show A ∉ E i from h), ite_eq_right h]
    rw [hcard] at h1
    have h2 : (c • A).realSpectralMeasure.real {-(c * b)} * f (-(c * b)) ≤
        ∫ x, f x ∂(c • A).realSpectralMeasure := by
      have h3 := setIntegral_le_integral (μ := (c • A).realSpectralMeasure) (s := {-(c * b)})
        (f.integrable _) (Eventually.of_forall hf)
      rwa [integral_singleton, smul_eq_mul] at h3
    calc f (-(c * b)) * ((Fintype.card n : ℝ)⁻¹ *
          (∑ i, (E i).indicator (fun _ ↦ (1 : ℝ)) A - 1))
        ≤ f (-(c * b)) * (c • A).realSpectralMeasure.real {-(c * b)} :=
          mul_le_mul_of_nonneg_left h1 hfq
      _ = (c • A).realSpectralMeasure.real {-(c * b)} * f (-(c * b)) := mul_comm _ _
      _ ≤ _ := h2
  have hmono := integral_mono_ae hGint hFint hle
  have hG : ∫ A, f (-(c * b)) *
      ((Fintype.card n : ℝ)⁻¹ * (∑ i, (E i).indicator (fun _ ↦ (1 : ℝ)) A - 1)) ∂μ =
      f (-(c * b)) * ((Fintype.card n : ℝ)⁻¹ * (∑ i, μ.real (E i) - 1)) := by
    rw [integral_const_mul, integral_const_mul,
      integral_sub (integrable_finsetSum _ fun i _ ↦
        (integrable_const (1 : ℝ)).indicator (hE i)) (integrable_const 1),
      integral_finsetSum _ fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hE i)]
    have hind : ∀ i, ∫ A, (E i).indicator (fun _ ↦ (1 : ℝ)) A ∂μ = μ.real (E i) :=
      fun i ↦ integral_indicator_one (hE i)
    simp_rw [hind, integral_const, probReal_univ, one_smul]
  rw [hG] at hmono
  -- each vertex is isolated with probability at least `(1 - p) ^ card n`
  have hPE : ∀ i, (1 - p) ^ Fintype.card n ≤ μ.real (E i) := fun i ↦ by
    have h := le_centredErdosRenyiEnsemble_forall_ne_apply_eq (n := n) hp.le hp1.le i
    have h2 := ENNReal.toReal_mono (measure_ne_top μ (E i)) h
    rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)] at h2
  have hsum : (Fintype.card n : ℝ) * (1 - p) ^ Fintype.card n ≤ ∑ i, μ.real (E i) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hPE i
    simpa using this
  rw [hq]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hfq) hmono
  rw [← sub_nonneg]
  have : (Fintype.card n : ℝ)⁻¹ * (∑ i, μ.real (E i) - 1) -
      ((1 - p) ^ Fintype.card n - (Fintype.card n : ℝ)⁻¹) =
      (Fintype.card n : ℝ)⁻¹ * (∑ i, μ.real (E i) -
        (Fintype.card n : ℝ) * (1 - p) ^ Fintype.card n) := by
    field_simp
    ring
  rw [this]
  exact mul_nonneg (by positivity) (sub_nonneg.2 hsum)

/-- The tent function `max (1 - 4 |x|) 0`, as a bounded continuous function. It is `1` at `0`
and vanishes outside `[-1/4, 1/4]`. -/
noncomputable def tentFunction : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ max (1 - 4 * |x|) 0) (by fun_prop) 1
    fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [abs_nonneg x]) zero_le_one

theorem tentFunction_apply (x : ℝ) : tentFunction x = max (1 - 4 * |x|) 0 := rfl

theorem tentFunction_nonneg (x : ℝ) : 0 ≤ tentFunction x := le_max_right _ _

/-- The semicircle distribution gives the tent function an integral of at most `1 / 6`: its
density is at most `1 / π`, and the tent function is at most the indicator of an interval of
length `1 / 2`. -/
theorem integral_tentFunction_semicircle_le :
    ∫ x, tentFunction x ∂semicircle 0 1 ≤ 1 / 6 := by
  rw [integral_semicircle 0 one_ne_zero]
  have hle : ∀ x : ℝ, semicirclePDFReal 0 1 x • tentFunction x ≤
      (Set.Icc (-(1 / 4) : ℝ) (1 / 4)).indicator (fun _ ↦ Real.pi⁻¹) x := fun x ↦ by
    have h0 := semicirclePDFReal_nonneg 0 1 x
    have h1 := semicirclePDFReal_zero_one_le x
    by_cases hx : x ∈ Set.Icc (-(1 / 4) : ℝ) (1 / 4)
    · rw [Set.indicator_of_mem hx, smul_eq_mul]
      have ht : tentFunction x ≤ 1 := by
        rw [tentFunction_apply]
        exact max_le (by linarith [abs_nonneg x]) zero_le_one
      calc semicirclePDFReal 0 1 x * tentFunction x ≤ semicirclePDFReal 0 1 x * 1 :=
            mul_le_mul_of_nonneg_left ht h0
        _ ≤ Real.pi⁻¹ := by rw [mul_one]; exact h1
    · rw [Set.indicator_of_notMem hx, smul_eq_mul]
      have ht : tentFunction x = 0 := by
        rw [tentFunction_apply]
        refine max_eq_right ?_
        have : 1 / 4 < |x| := by
          by_contra hcon
          exact hx (abs_le.1 (not_lt.1 hcon))
        linarith
      rw [ht, mul_zero]
  have hint : Integrable (fun x : ℝ ↦ semicirclePDFReal 0 1 x • tentFunction x) := by
    simpa only [smul_eq_mul] using
      integrable_semicirclePDFReal_mul 0 1 tentFunction.continuous
  have hint2 : Integrable ((Set.Icc (-(1 / 4) : ℝ) (1 / 4)).indicator fun _ ↦ Real.pi⁻¹) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  refine (integral_mono hint hint2 hle).trans ?_
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
  have hvol : (volume : Measure ℝ).real (Set.Icc (-(1 / 4) : ℝ) (1 / 4)) = 1 / 2 := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [hvol]
  have hpi : Real.pi⁻¹ ≤ 1 / 3 := by
    rw [inv_le_comm₀ Real.pi_pos (by norm_num)]
    norm_num
    exact Real.pi_gt_three.le
  linarith

/-- `(1 - 1 / (N + 2)) ^ N ≥ 1 / 3`, for every `N`. -/
theorem one_third_le_one_sub_inv_pow (N : ℕ) : (1 / 3 : ℝ) ≤ (1 - 1 / ((N : ℝ) + 2)) ^ N := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : (1 - 1 / ((N : ℝ) + 2)) = (1 + 1 / ((N : ℝ) + 1))⁻¹ := by
    field_simp
    ring
  have h2 : (1 + 1 / ((N : ℝ) + 1)) ^ N ≤ Real.exp 1 := by
    calc (1 + 1 / ((N : ℝ) + 1)) ^ N ≤ Real.exp (1 / ((N : ℝ) + 1)) ^ N :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / ((N : ℝ) + 1))]) N
      _ = Real.exp (N * (1 / ((N : ℝ) + 1))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := Real.exp_le_exp.2 (by
          rw [mul_one_div, div_le_one (by positivity)]
          linarith)
  rw [h1, inv_pow, one_div]
  exact inv_anti₀ (by positivity) (h2.trans Real.exp_one_lt_three.le)

/-- **The semicircle law fails for sparse Erdős–Rényi graphs.** For the centred Erdős–Rényi
matrices of parameter `p = 1 / (N + 2)`, which are Wigner matrices, the expected spectral measure
of `A / √N` does not converge weakly to the semicircle distribution: there is a bounded
continuous function `f` for which `𝔼 ∫ f dμ_N` does not tend to `∫ f dμ_sc`.

A vertex is isolated with probability about `e⁻¹`. The isolated vertices give `A / √N` the
eigenvalue `1 / √(N (N + 1))` with multiplicity at least their number minus one, so the spectral
measure has mass about `e⁻¹` near `0`; the semicircle distribution gives a short interval around
`0` a mass proportional to its length. -/
theorem exists_not_tendsto_integral_integral_realSpectralMeasure_centredErdosRenyiEnsemble :
    ∃ f : BoundedContinuousFunction ℝ ℝ, ¬Tendsto (fun N : ℕ ↦ ∫ A, (∫ x, f x
      ∂((√(N : ℝ))⁻¹ • A).realSpectralMeasure)
      ∂centredErdosRenyiEnsemble (1 / ((N : ℝ) + 2)) (Fin N)) atTop
      (𝓝 (∫ x, f x ∂semicircle 0 1)) := by
  refine ⟨tentFunction, fun hlim ↦ ?_⟩
  have hlow : ∀ᶠ N : ℕ in atTop, (3 / 10 : ℝ) ≤ ∫ A, (∫ x, tentFunction x
      ∂((√(N : ℝ))⁻¹ • A).realSpectralMeasure)
      ∂centredErdosRenyiEnsemble (1 / ((N : ℝ) + 2)) (Fin N) := by
    filter_upwards [eventually_ge_atTop 100] with N hN
    have hN' : (100 : ℝ) ≤ N := by exact_mod_cast hN
    have hNpos : (0 : ℝ) < N := by linarith
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    have hp : (0 : ℝ) < 1 / ((N : ℝ) + 2) := by positivity
    have hp1 : 1 / ((N : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have h := le_integral_integral_realSpectralMeasure_centredErdosRenyiEnsemble (n := Fin N)
      hp hp1 tentFunction tentFunction_nonneg (√(N : ℝ))⁻¹
    rw [Fintype.card_fin] at h
    refine le_trans ?_ h
    -- the eigenvalue is at most `1 / N`
    set q := (√(N : ℝ))⁻¹ * (1 / ((N : ℝ) + 2) /
      √(1 / ((N : ℝ) + 2) * (1 - 1 / ((N : ℝ) + 2)))) with hq
    have hq0 : 0 ≤ q := by positivity
    have hqsq : q ^ 2 = 1 / ((N : ℝ) * ((N : ℝ) + 1)) := by
      have h1 : 1 / ((N : ℝ) + 2) * (1 - 1 / ((N : ℝ) + 2)) =
          ((N : ℝ) + 1) / ((N : ℝ) + 2) ^ 2 := by
        field_simp
        ring
      rw [hq, mul_pow, div_pow, inv_pow, Real.sq_sqrt hNpos.le,
        Real.sq_sqrt (by rw [h1]; positivity), h1]
      field_simp
    have hqle : q ≤ 1 / N := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [hqsq, div_pow, one_pow]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have htent : 1 - 4 / (N : ℝ) ≤ tentFunction q := by
      rw [tentFunction_apply, abs_of_nonneg hq0]
      refine le_trans ?_ (le_max_left _ _)
      have : 4 * q ≤ 4 / N := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hqle (by norm_num)
      linarith
    have hpow := one_third_le_one_sub_inv_pow N
    have h4N : 4 / (N : ℝ) ≤ 4 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN'
    have hinvN : (N : ℝ)⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hN'
    calc (3 / 10 : ℝ) ≤ (1 - 4 / 100) * (1 / 3 - 1 / 100) := by norm_num
      _ ≤ tentFunction q * ((1 - 1 / ((N : ℝ) + 2)) ^ N - (N : ℝ)⁻¹) :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) (tentFunction_nonneg q)
  have h1 := ge_of_tendsto hlim hlow
  have h2 := integral_tentFunction_semicircle_le
  linarith

/-- The Lindeberg condition fails for these matrices, a second time: if it held, the semicircle
law would hold in expectation. This is `not_lindebergCondition_centredErdosRenyiEnsemble`, which
was proved from the definition; the two proofs do not share an argument. -/
example : ¬LindebergCondition fun N : ℕ ↦
    centredErdosRenyiEnsemble (1 / ((N : ℝ) + 2)) (Fin N) := by
  intro hL
  obtain ⟨f, hf⟩ :=
    exists_not_tendsto_integral_integral_realSpectralMeasure_centredErdosRenyiEnsemble
  have hW : ∀ N : ℕ, IsWigner (centredErdosRenyiEnsemble (1 / ((N : ℝ) + 2)) (Fin N)) :=
    fun N ↦ isWigner_centredErdosRenyiEnsemble (by positivity) (by
      rw [div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith)
  exact hf (by simpa using tendsto_integral_integral_realSpectralMeasure_semicircle hW hL f)

/-- **No coupling of sparse Erdős–Rényi matrices satisfies the semicircle law almost surely.**
Whatever the probability space carrying centred Erdős–Rényi matrices `X N` of parameter
`1 / (N + 2)` and whatever their dependence, the spectral measures of `X N / √N` do not converge
weakly to the semicircle distribution almost surely, nor in probability. -/
theorem not_tendstoWeaklyInProbability_realSpectralMeasure_centredErdosRenyiEnsemble
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ N : ℕ, Ω → Matrix (Fin N) (Fin N) ℝ} (hX : ∀ N, AEMeasurable (X N) P)
    (hlaw : ∀ N : ℕ, P.map (X N) = centredErdosRenyiEnsemble (1 / ((N : ℝ) + 2)) (Fin N)) :
    ¬TendstoWeaklyInProbability P
      (fun (N : ℕ) ω ↦ ((√(N : ℝ))⁻¹ • X N ω).realSpectralMeasure) atTop (semicircle 0 1) := by
  intro h
  have hp : ∀ N : ℕ, (0 : ℝ) < 1 / ((N : ℝ) + 2) := fun N ↦ by positivity
  have hp1 : ∀ N : ℕ, 1 / ((N : ℝ) + 2) < 1 := fun N ↦ by
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hH : ∀ N : ℕ, ∀ᵐ A ∂P.map (X N), A.IsHermitian := fun N ↦ by
    rw [hlaw N]
    exact (hasVarianceProfile_centredErdosRenyiEnsemble (hp N) (hp1 N)).isHermitian
  have hmeasA : ∀ (f : BoundedContinuousFunction ℝ ℝ) (N : ℕ), AEStronglyMeasurable
      (fun A : Matrix (Fin N) (Fin N) ℝ ↦ ∫ x, f x ∂((√(N : ℝ))⁻¹ • A).realSpectralMeasure)
      (P.map (X N)) := fun f N ↦ by
    simpa using aestronglyMeasurable_integral_realSpectralMeasure (𝕜 := ℝ) (hH N) (√(N : ℝ))⁻¹
      f.continuous
  have hexp := h.tendstoWeaklyInExpectation (by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    filter_upwards [ae_of_ae_map (hX N) (hH N)] with ω hω
    have hc : ((√(N : ℝ))⁻¹ • X N ω).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hω.eq, star_trivial]
    exact hc.isProbabilityMeasure_realSpectralMeasure)
    fun f N ↦ (hmeasA f N).comp_aemeasurable (hX N)
  obtain ⟨f, hf⟩ :=
    exists_not_tendsto_integral_integral_realSpectralMeasure_centredErdosRenyiEnsemble
  refine hf ((hexp f).congr fun N ↦ ?_)
  rw [← hlaw N, integral_map (hX N) (hmeasA f N)]

/-- The same for almost sure convergence. -/
theorem not_tendstoWeaklyAE_realSpectralMeasure_centredErdosRenyiEnsemble
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ N : ℕ, Ω → Matrix (Fin N) (Fin N) ℝ} (hX : ∀ N, AEMeasurable (X N) P)
    (hlaw : ∀ N : ℕ, P.map (X N) = centredErdosRenyiEnsemble (1 / ((N : ℝ) + 2)) (Fin N)) :
    ¬TendstoWeaklyAE P
      (fun (N : ℕ) ω ↦ ((√(N : ℝ))⁻¹ • X N ω).realSpectralMeasure) atTop (semicircle 0 1) := by
  intro h
  have hp : ∀ N : ℕ, (0 : ℝ) < 1 / ((N : ℝ) + 2) := fun N ↦ by positivity
  have hp1 : ∀ N : ℕ, 1 / ((N : ℝ) + 2) < 1 := fun N ↦ by
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hH : ∀ N : ℕ, ∀ᵐ A ∂P.map (X N), A.IsHermitian := fun N ↦ by
    rw [hlaw N]
    exact (hasVarianceProfile_centredErdosRenyiEnsemble (hp N) (hp1 N)).isHermitian
  refine not_tendstoWeaklyInProbability_realSpectralMeasure_centredErdosRenyiEnsemble hX hlaw
    (h.tendstoWeaklyInProbability fun f N ↦ ?_)
  have hm : AEStronglyMeasurable
      (fun A : Matrix (Fin N) (Fin N) ℝ ↦ ∫ x, f x ∂((√(N : ℝ))⁻¹ • A).realSpectralMeasure)
      (P.map (X N)) := by
    simpa using aestronglyMeasurable_integral_realSpectralMeasure (𝕜 := ℝ) (hH N) (√(N : ℝ))⁻¹
      f.continuous
  exact hm.comp_aemeasurable (hX N)

end ProbabilityTheory
