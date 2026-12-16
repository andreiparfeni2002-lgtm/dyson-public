/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.Ensemble.Wigner

/-!
# A row of a random Hermitian matrix and the complementary minor

For a Hermitian random matrix with independent entries on and above the diagonal, the entries of
row `i` off the diagonal are independent, and together they are independent of the minor obtained
by removing row and column `i`. This is the independence that the Schur complement formula
exploits: it expresses a diagonal entry of the resolvent through a quadratic form in the row,
with a matrix that depends only on the minor.

## Main results

* `ProbabilityTheory.HasVarianceProfile.iIndepFun_apply_of_ne`: the entries of row `i` off the
  diagonal are independent.
* `ProbabilityTheory.HasVarianceProfile.indepFun_row_submatrix`: row `i`, without its diagonal
  entry, is independent of the minor.

## Conventions

The entries of row `i` to the left of the diagonal are below the diagonal of the matrix. They are
almost surely the conjugates of entries above the diagonal, which is enough for independence.

-/

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace ProbabilityTheory

variable {n : Type*} [LinearOrder n] {𝕜 : Type*} [RCLike 𝕜] {S : Matrix n n ℝ}
  {μ : Measure (Matrix n n 𝕜)}

namespace HasVarianceProfile

/-- The entries of row `i` off the diagonal are independent. -/
theorem iIndepFun_apply_of_ne (hμ : HasVarianceProfile S μ) (i : n) :
    ProbabilityTheory.iIndepFun (fun (k : {k // k ≠ i}) (A : Matrix n n 𝕜) ↦ A i k) μ := by
  -- the pair on or above the diagonal that carries the entry `(i, k)`
  let g : {k // k ≠ i} → {p : n × n // p.1 ≤ p.2} := fun k ↦
    if h : i ≤ k.1 then ⟨(i, k.1), h⟩ else ⟨(k.1, i), (not_le.1 h).le⟩
  have hg : Function.Injective g := by
    intro k l hkl
    apply Subtype.ext
    have h1 := congrArg (fun p : {p : n × n // p.1 ≤ p.2} ↦ p.1) hkl
    by_cases hk : i ≤ k.1 <;> by_cases hl : i ≤ l.1 <;>
      simp only [g, hk, hl, ↓reduceDIte, Prod.mk.injEq] at h1
    · exact h1.2
    · exact absurd h1.1.symm l.2
    · exact absurd h1.1 k.2
    · exact h1.1
  have h1 := (hμ.iIndepFun.precomp hg).comp
    (fun (k : {k // k ≠ i}) (x : 𝕜) ↦ if i ≤ k.1 then x else conj x)
    (fun k ↦ by
      split_ifs
      · exact measurable_id
      · exact RCLike.continuous_conj.measurable)
  refine Kernel.iIndepFun.congr' h1 fun k ↦ ?_
  simp only [Kernel.const_apply, ae_dirac_eq, Filter.eventually_pure]
  filter_upwards [hμ.isHermitian] with A hA
  by_cases hk : i ≤ k.1
  · simp [g, hk]
  · simp only [g, hk, ↓reduceDIte, Function.comp_apply, ↓reduceIte]
    exact hA.apply i k

/-- Row `i`, without its diagonal entry, is independent of the minor obtained by removing row
and column `i`. -/
theorem indepFun_row_submatrix [Finite n] (hμ : HasVarianceProfile S μ) (i : n) :
    IndepFun (fun (A : Matrix n n 𝕜) (k : {k // k ≠ i}) ↦ A i k)
      (fun A : Matrix n n 𝕜 ↦ (A.submatrix (↑) (↑) : Matrix {k // k ≠ i} {k // k ≠ i} 𝕜)) μ := by
  classical
  have := Fintype.ofFinite n
  -- the pairs on or above the diagonal that involve `i`, and the others
  let T₁ : Finset {p : n × n // p.1 ≤ p.2} := Finset.univ.filter fun p ↦ p.1.1 = i ∨ p.1.2 = i
  let T₂ : Finset {p : n × n // p.1 ≤ p.2} :=
    Finset.univ.filter fun p ↦ ¬(p.1.1 = i ∨ p.1.2 = i)
  have hdisj : Disjoint T₁ T₂ := Finset.disjoint_filter.2 fun p _ h1 h2 ↦ h2 h1
  have hind := hμ.iIndepFun.indepFun_finset T₁ T₂ hdisj fun p ↦ Matrix.measurable_apply
  -- the row is a function of the first family, the minor of the second
  let F₁ : (T₁ → 𝕜) → ({k // k ≠ i} → 𝕜) := fun x k ↦
    if h : i ≤ k.1 then x ⟨⟨(i, k.1), h⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
    else conj (x ⟨⟨(k.1, i), (not_le.1 h).le⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr rfl⟩⟩)
  let F₂ : (T₂ → 𝕜) → Matrix {k // k ≠ i} {k // k ≠ i} 𝕜 := fun y ↦ Matrix.of fun a b ↦
    if h : a.1 ≤ b.1 then y ⟨⟨(a.1, b.1), h⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h' ↦ h'.elim a.2 b.2⟩⟩
    else conj (y ⟨⟨(b.1, a.1), (not_le.1 h).le⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h' ↦ h'.elim b.2 a.2⟩⟩)
  have hF₁ : Measurable F₁ := Measurable.of_eval fun k ↦ by
    simp only [F₁]
    split_ifs
    · exact measurable_pi_apply _
    · exact RCLike.continuous_conj.measurable.comp (measurable_pi_apply _)
  have hF₂ : Measurable F₂ := Measurable.of_eval_matrix _ fun a b ↦ by
    simp only [F₂, Matrix.of_apply]
    split_ifs
    · exact measurable_pi_apply _
    · exact RCLike.continuous_conj.measurable.comp (measurable_pi_apply _)
  refine (hind.comp hF₁ hF₂).congr ?_ ?_
  · filter_upwards [hμ.isHermitian] with A hA
    funext k
    simp only [Function.comp_apply, F₁]
    split_ifs with h
    · rfl
    · exact hA.apply i k
  · filter_upwards [hμ.isHermitian] with A hA
    ext a b
    simp only [Function.comp_apply, F₂, Matrix.of_apply, Matrix.submatrix_apply]
    split_ifs with h
    · rfl
    · exact hA.apply a b

end HasVarianceProfile

end ProbabilityTheory
