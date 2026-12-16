/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/

/-
The section "The definitions of the benchmark, copied" and the statement of `wigner_semicircle`
are copied without change from the lean-eval benchmark, https://github.com/leanprover/lean-eval,
file `LeanEval/Analysis/WignerSemicircle.lean` at commit `85a88c3`, copyright of its authors and
released under the Apache 2.0 license. The proofs and the rest of this file are new.
-/
module

public import Dyson.GlobalLaw.Semicircle

/-!
# An external test: the statement `wigner_semicircle` of the lean-eval benchmark

The [lean-eval benchmark](https://github.com/leanprover/lean-eval) contains a statement of
Wigner's semicircle law, `LeanEval.Analysis.WignerSemicircleProblem.wigner_semicircle`, which was
written independently of this library and with its own definitions: an empirical spectral measure
built from `Matrix.IsHermitian.eigenvalues`, a semicircle measure given by a density on
`[-2, 2]`, and a matrix built from an infinite array with `min` and `max`.

This file copies those definitions and that statement, and proves the statement from
`ProbabilityTheory.tendstoWeaklyAE_realSpectralMeasure_semicircle_of_identDistrib`. It is a check
that the definitions of this library say what they are meant to say: two formalizations of the
same theorem, written by different people, agree.

## Main results

* `LeanEval.Analysis.WignerSemicircleProblem.wigner_semicircle`: the benchmark statement.
* `LeanEval.Analysis.WignerSemicircleProblem.semicircleLaw_eq`: the semicircle measure of the
  benchmark is `ProbabilityTheory.semicircle 0 1`.
* `LeanEval.Analysis.WignerSemicircleProblem.map_empiricalSpectralMeasureHerm_eq`: the rescaled
  empirical spectral measure of the benchmark is `Matrix.realSpectralMeasure` of the rescaled
  matrix.

## Implementation notes

The three definitions, the lemma `wignerMatrix_isHermitian` and the statement of
`wigner_semicircle` are copied from `LeanEval/Analysis/WignerSemicircle.lean` of the benchmark
at its commit `85a88c3` (1 November 2026), which is under the Apache 2.0 license, without any
change. The benchmark is built against an earlier mathlib; this file shows that the statement
holds with the mathlib of this library.
-/

@[expose] public section

namespace LeanEval
namespace Analysis
namespace WignerSemicircleProblem

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter

/-! ### The definitions of the benchmark, copied -/

/-- Empirical spectral measure of a Hermitian matrix `W` on the real
eigenvalues: `(1/n) · ∑_j δ_{λ_j}`. -/
noncomputable def empiricalSpectralMeasureHerm {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) : Measure ℝ :=
  (n : ℝ≥0∞)⁻¹ • ∑ j : Fin n, Measure.dirac (hW.eigenvalues j)

/-- The **Wigner semicircle measure** on `ℝ`: probability measure with
density `√(4 − x²) / (2π)` supported on `[−2, 2]`. -/
noncomputable def semicircleLaw : Measure ℝ :=
  (volume.restrict (Set.Icc (-2 : ℝ) 2)).withDensity
    (fun x => ENNReal.ofReal (Real.sqrt (4 - x ^ 2) / (2 * Real.pi)))

/-- `n × n` real-symmetric random matrix built from the upper-
triangular half of `X : ℕ → ℕ → Ω → ℝ`. -/
noncomputable def wignerMatrix {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ((X (min (i : ℕ) j) (max (i : ℕ) j) ω : ℝ) : ℂ)

/-- The Wigner matrix is Hermitian (in fact real symmetric: `min`/`max`
are symmetric in their arguments, and the entries are real). -/
lemma wignerMatrix_isHermitian {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : (wignerMatrix X n ω).IsHermitian := by
  ext i j
  simp [wignerMatrix, Matrix.conjTranspose_apply, Complex.conj_ofReal,
    min_comm (i : ℕ) j, max_comm (i : ℕ) j]

/-! ### The dictionary -/

/-- The semicircle measure of the benchmark is the semicircle distribution of this library with
mean `0` and variance `1`. -/
theorem semicircleLaw_eq : semicircleLaw = semicircle 0 1 := by
  rw [semicircleLaw, semicircle_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_indicator measurableSet_Icc]
  congr 1
  funext x
  by_cases hx : x ∈ Set.Icc (-2 : ℝ) 2
  · rw [Set.indicator_of_mem hx, semicirclePDF, semicirclePDFReal]
    congr 1
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [div_eq_inv_mul]
  · rw [Set.indicator_of_notMem hx, semicirclePDF, semicirclePDFReal]
    have h4 : 4 * ((1 : ℝ≥0) : ℝ) - (x - 0) ^ 2 ≤ 0 := by
      simp only [NNReal.coe_one, mul_one, sub_zero]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h | h <;> nlinarith
    rw [Real.sqrt_eq_zero_of_nonpos h4, mul_zero, ENNReal.ofReal_zero]

/-- The matrix of the benchmark is the Hermitian matrix of this library with the same entries
on and above the diagonal. -/
theorem wignerMatrix_eq {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    wignerMatrix X n ω = Matrix.hermitianOfUpper
      fun p : {p : Fin n × Fin n // p.1 ≤ p.2} ↦ ((X p.1.1 p.1.2 ω : ℝ) : ℂ) := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [Matrix.hermitianOfUpper_apply_of_lt _ h, wignerMatrix]
    have h' : (i : ℕ) < j := Fin.lt_def.1 h
    simp only [min_eq_left h'.le, max_eq_right h'.le]
  · rw [Matrix.hermitianOfUpper_apply_self, wignerMatrix]
    simp
  · rw [Matrix.hermitianOfUpper_apply_of_gt _ h, wignerMatrix]
    have h' : (j : ℕ) < i := Fin.lt_def.1 h
    simp only [min_eq_right h'.le, max_eq_left h'.le, Complex.conj_ofReal]

/-- The rescaled empirical spectral measure of the benchmark is the spectral measure of the
rescaled matrix. -/
theorem map_empiricalSpectralMeasureHerm_eq {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W.IsHermitian) :
    (empiricalSpectralMeasureHerm hW).map (fun x : ℝ => x / Real.sqrt n) =
      ((((√(n : ℝ))⁻¹ : ℝ) : ℂ) • W).realSpectralMeasure := by
  refine Eq.trans ?_ (hW.realSpectralMeasure_smul (√(n : ℝ))⁻¹).symm
  rw [hW.realSpectralMeasure_eq, empiricalSpectralMeasureHerm, Measure.empirical,
    Fintype.card_fin]
  congr 1
  funext x
  rw [div_eq_inv_mul]

/-! ### The statement of the benchmark -/

/-- **Wigner's semicircle law** (Wigner 1955). For an iid family of
mean-`0`, variance-`1` real random variables, the empirical spectral
measure of the rescaled real-symmetric matrix `W_n / √n` converges
weakly, almost surely, to the semicircle measure on `[−2, 2]`. -/
theorem wigner_semicircle
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → ℕ → Ω → ℝ)
    (_hX_meas : ∀ i j, Measurable (X i j))
    (_hX_indep : iIndepFun
      (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    (_hX_iid : ∀ i j i' j', i ≤ j → i' ≤ j' →
      ProbabilityTheory.IdentDistrib (X i j) (X i' j') μ μ)
    (_hX_int : ∀ i j, i ≤ j → Integrable (X i j) μ)
    (_hX_sq_int : ∀ i j, i ≤ j → Integrable (fun ω => (X i j ω) ^ 2) μ)
    (_hX_mean : ∀ i j, i ≤ j → ∫ ω, X i j ω ∂μ = 0)
    (_hX_var : ∀ i j, i ≤ j → ∫ ω, (X i j ω) ^ 2 ∂μ = 1) :
    ∀ᵐ ω ∂μ,
      ∀ (f : ℝ → ℝ), Continuous f → (∃ M, ∀ x, ‖f x‖ ≤ M) →
        Tendsto
          (fun n : ℕ =>
            ∫ x, f x ∂ (empiricalSpectralMeasureHerm
              (wignerMatrix_isHermitian X n ω)).map
                (fun x : ℝ => x / Real.sqrt n))
          atTop (𝓝 (∫ x, f x ∂semicircleLaw)) := by
  -- the same array, with complex values
  let Y : ℕ → ℕ → Ω → ℂ := fun i j ω ↦ ((X i j ω : ℝ) : ℂ)
  have hL2 : ∀ i j, i ≤ j → MemLp (Y i j) 2 μ := fun i j hij ↦
    ((memLp_two_iff_integrable_sq (_hX_meas i j).aestronglyMeasurable).2
      (_hX_sq_int i j hij)).ofReal
  have hmean : ∀ i j, i ≤ j → ∫ ω, Y i j ω ∂μ = 0 := fun i j hij ↦ by
    change ∫ ω, ((X i j ω : ℝ) : ℂ) ∂μ = 0
    rw [integral_complex_ofReal, _hX_mean i j hij, Complex.ofReal_zero]
  have hvar : ∫ ω, ‖Y 0 1 ω‖ ^ 2 ∂μ = 1 := by
    rw [← _hX_var 0 1 zero_le_one]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    change ‖((X 0 1 ω : ℝ) : ℂ)‖ ^ 2 = X 0 1 ω ^ 2
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h := tendstoWeaklyAE_realSpectralMeasure_semicircle_of_identDistrib (X := Y)
    (fun i j ↦ Complex.measurable_ofReal.comp (_hX_meas i j))
    (_hX_indep.comp (fun _ ↦ Complex.ofReal) fun _ ↦ Complex.measurable_ofReal)
    (fun i j hij ↦ (_hX_iid i j 0 1 hij.le zero_le_one).comp Complex.measurable_ofReal)
    (fun i ↦ (_hX_iid i i 0 0 le_rfl le_rfl).comp Complex.measurable_ofReal)
    (hL2 0 1 zero_le_one) (hmean 0 1 zero_le_one) hvar (hL2 0 0 le_rfl) (hmean 0 0 le_rfl)
  filter_upwards [h] with ω hω f hf hfM
  obtain ⟨M, hM⟩ := hfM
  have hlim := hω (BoundedContinuousFunction.ofNormedAddCommGroup f hf M hM)
  rw [semicircleLaw_eq]
  refine hlim.congr fun n ↦ ?_
  rw [map_empiricalSpectralMeasureHerm_eq, wignerMatrix_eq]
  rfl

end WignerSemicircleProblem
end Analysis
end LeanEval
