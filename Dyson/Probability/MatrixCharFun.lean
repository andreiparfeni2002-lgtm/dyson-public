/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# The characteristic function of a random matrix

For a law `μ` on matrices with entries in `ℝ` or `ℂ`, this file defines the function
`B ↦ 𝔼 exp (i re (tr (Bᴴ A)))` and proves that it determines `μ`. The pairing
`re (tr (Bᴴ A)) = ∑ i j, re (conj (B i j) * A i j)` is the real inner product of the space of
matrices, so this is the characteristic function of `μ` for that inner product. It is stated
with the trace because conjugation `A ↦ U A Uᴴ` then acts on `B` by `B ↦ Uᴴ B U`, with no
computation.

The use made of it in this library is the invariance of the Gaussian ensembles under
conjugation, in `Dyson/Ensemble/Gaussian.lean`.

## Main definitions

* `ProbabilityTheory.matrixCharFun μ B`: the characteristic function of `μ` at `B`.

## Main results

* `MeasureTheory.Measure.ext_of_matrixCharFun`: two finite measures on matrices with the same
  characteristic function are equal.
* `ProbabilityTheory.matrixCharFun_map_conj`: the characteristic function of the law of
  `U A Uᴴ` at `B` is that of the law of `A` at `Uᴴ B U`.
* `Matrix.re_trace_conjTranspose_mul_self_conj`: the squared Hilbert–Schmidt norm of `B + Bᴴ` is
  invariant under `B ↦ Uᴴ B U` for a unitary `U`.

## Implementation notes

Mathlib has no norm on `Matrix m n 𝕜` as a global instance, so its characteristic functions
(`MeasureTheory.charFun` on an inner product space, `MeasureTheory.charFunDual` on a normed
space) do not apply to a measure on matrices as it stands. The uniqueness theorem is deduced
from the one for `charFunDual` on the normed space `m → n → 𝕜`, of which `Matrix m n 𝕜` is a
copy with the same measurable structure: every continuous real linear form on it is
`A ↦ re (tr (Bᴴ A))` for some `B`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix ComplexConjugate

namespace ProbabilityTheory

section General

variable {m n : Type*} [Fintype m] [Fintype n] {𝕜 : Type*} [RCLike 𝕜]

/-- The **characteristic function** of a law `μ` on matrices, with respect to the real pairing
`⟪A, B⟫ = re (tr (Bᴴ A)) = ∑ i j, re (conj (B i j) * A i j)`. -/
noncomputable def matrixCharFun (μ : Measure (Matrix m n 𝕜)) (B : Matrix m n 𝕜) : ℂ :=
  ∫ A, Complex.exp ((RCLike.re (Bᴴ * A).trace : ℝ) * Complex.I) ∂μ

/-- The pairing `re (tr (Bᴴ A))` in terms of the entries. -/
theorem _root_.Matrix.re_trace_conjTranspose_mul (B A : Matrix m n 𝕜) :
    RCLike.re (Bᴴ * A).trace = ∑ i, ∑ j, RCLike.re (conj (B i j) * A i j) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    map_sum, RCLike.star_def]
  exact Finset.sum_comm

/-- The pairing with a fixed matrix is measurable. -/
theorem measurable_re_trace_conjTranspose_mul (B : Matrix m n 𝕜) :
    Measurable fun A : Matrix m n 𝕜 ↦ RCLike.re (Bᴴ * A).trace := by
  simp_rw [Matrix.re_trace_conjTranspose_mul]
  exact Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦
    RCLike.measurable_re.comp (Matrix.measurable_apply.const_mul _)

/-- The integrand of the characteristic function is measurable. -/
theorem measurable_exp_re_trace_conjTranspose_mul (B : Matrix m n 𝕜) :
    Measurable fun A : Matrix m n 𝕜 ↦
      Complex.exp ((RCLike.re (Bᴴ * A).trace : ℝ) * Complex.I) :=
  Complex.measurable_exp.comp
    ((Complex.measurable_ofReal.comp (measurable_re_trace_conjTranspose_mul B)).mul_const _)

end General

section Uniqueness

variable {m n : Type*} [Fintype m] [Fintype n] {𝕜 : Type*} [RCLike 𝕜]

/-- A real linear form on `ℝ` or `ℂ` is `z ↦ re (conj b * z)` for some `b`. -/
theorem _root_.RCLike.exists_forall_eq_re_conj_mul (ℓ : 𝕜 →ₗ[ℝ] ℝ) :
    ∃ b : 𝕜, ∀ z, ℓ z = RCLike.re (conj b * z) := by
  refine ⟨(ℓ 1 : 𝕜) + (ℓ RCLike.I : 𝕜) * RCLike.I, fun z ↦ ?_⟩
  have hz : z = (RCLike.re z : ℝ) • (1 : 𝕜) + (RCLike.im z : ℝ) • (RCLike.I : 𝕜) := by
    rw [RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, mul_one, RCLike.re_add_im]
  have hb : conj ((ℓ 1 : 𝕜) + (ℓ RCLike.I : 𝕜) * RCLike.I) * z =
      (ℓ 1 : 𝕜) * z - (ℓ RCLike.I : 𝕜) * (RCLike.I * z) := by
    rw [map_add, map_mul, RCLike.conj_ofReal, RCLike.conj_ofReal, RCLike.conj_I]
    ring
  conv_lhs => rw [hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hb, map_sub, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul, RCLike.I_mul_re]
  ring

/-- **Two finite measures on matrices with the same characteristic function are equal.** -/
theorem _root_.MeasureTheory.Measure.ext_of_matrixCharFun {μ ν : Measure (Matrix m n 𝕜)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ∀ B, matrixCharFun μ B = matrixCharFun ν B) :
    μ = ν := by
  classical
  -- the measures, as measures on a normed space
  let μ' : Measure (m → n → 𝕜) := μ
  let ν' : Measure (m → n → 𝕜) := ν
  have hμ' : IsFiniteMeasure μ' := ‹IsFiniteMeasure μ›
  have hν' : IsFiniteMeasure ν' := ‹IsFiniteMeasure ν›
  suffices hs : μ' = ν' from hs
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  -- a continuous linear form is the pairing with a matrix
  have hrep : ∃ B : Matrix m n 𝕜, ∀ x : m → n → 𝕜,
      L x = RCLike.re (Bᴴ * (Matrix.of x : Matrix m n 𝕜)).trace := by
    choose b hb using fun (i : m) (j : n) ↦ RCLike.exists_forall_eq_re_conj_mul
      (((L : (m → n → 𝕜) →ₗ[ℝ] ℝ).comp (LinearMap.single ℝ (fun _ : m ↦ n → 𝕜) i)).comp
        (LinearMap.single ℝ (fun _ : n ↦ 𝕜) j))
    refine ⟨Matrix.of b, fun x ↦ ?_⟩
    rw [Matrix.re_trace_conjTranspose_mul]
    have hx : x = ∑ i, LinearMap.single ℝ (fun _ : m ↦ n → 𝕜) i
        (∑ j, LinearMap.single ℝ (fun _ : n ↦ 𝕜) j (x i j)) := by
      simp only [LinearMap.coe_single, Finset.univ_sum_single]
    conv_lhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hb i j (x i j)
  obtain ⟨B, hB⟩ := hrep
  rw [charFunDual_apply, charFunDual_apply]
  simp_rw [hB]
  exact h B

end Uniqueness

section Square

variable {n : Type*} [Fintype n] {𝕜 : Type*} [RCLike 𝕜]

/-- `A ↦ U * A * V` is measurable. -/
theorem measurable_mul_mul_matrix (U V : Matrix n n 𝕜) :
    Measurable fun A : Matrix n n 𝕜 ↦ U * A * V :=
  Measurable.of_eval_matrix _ fun i j ↦
    (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_elem
      i j).measurable

/-- The characteristic function of the law of `U A Uᴴ`. -/
theorem matrixCharFun_map_conj (μ : Measure (Matrix n n 𝕜)) (U B : Matrix n n 𝕜) :
    matrixCharFun (μ.map fun A ↦ U * A * Uᴴ) B = matrixCharFun μ (Uᴴ * B * U) := by
  rw [matrixCharFun, matrixCharFun, integral_map (measurable_mul_mul_matrix U Uᴴ).aemeasurable
    (measurable_exp_re_trace_conjTranspose_mul B).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun A ↦ ?_)
  have h : (Bᴴ * (U * A * Uᴴ)).trace = ((Uᴴ * B * U)ᴴ * A).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simp only [h]

/-- `re (tr (Cᴴ C))` is the sum of the squared moduli of the entries of `C`. -/
theorem _root_.Matrix.re_trace_conjTranspose_mul_self (C : Matrix n n 𝕜) :
    RCLike.re (Cᴴ * C).trace = ∑ i, ∑ j, ‖C i j‖ ^ 2 := by
  rw [Matrix.re_trace_conjTranspose_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- The quadratic form in the characteristic functions of the Gaussian ensembles is invariant
under conjugation by a unitary matrix. -/
theorem _root_.Matrix.re_trace_conjTranspose_mul_self_conj [DecidableEq n] {U : Matrix n n 𝕜}
    (hU : U * Uᴴ = 1) (B : Matrix n n 𝕜) :
    RCLike.re (((Uᴴ * B * U) + (Uᴴ * B * U)ᴴ)ᴴ * ((Uᴴ * B * U) + (Uᴴ * B * U)ᴴ)).trace =
      RCLike.re ((B + Bᴴ)ᴴ * (B + Bᴴ)).trace := by
  have h1 : (Uᴴ * B * U) + (Uᴴ * B * U)ᴴ = Uᴴ * (B + Bᴴ) * U := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc Uᴴ Bᴴ U]
  rw [h1]
  have h2 : (Uᴴ * (B + Bᴴ) * U)ᴴ * (Uᴴ * (B + Bᴴ) * U) =
      Uᴴ * ((B + Bᴴ)ᴴ * (B + Bᴴ)) * U := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Uᴴ * ((B + Bᴴ)ᴴ * U) * (Uᴴ * (B + Bᴴ) * U)
        = Uᴴ * (B + Bᴴ)ᴴ * (U * Uᴴ) * (B + Bᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * ((B + Bᴴ)ᴴ * (B + Bᴴ)) * U := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [h2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

end Square

end ProbabilityTheory
