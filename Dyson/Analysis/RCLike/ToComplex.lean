/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic

/-!
# The embedding of a real or complex field into the complex numbers

A field `𝕜` with `RCLike 𝕜` is the real or the complex numbers. This file defines the embedding
`RCLike.toComplex : 𝕜 →+* ℂ`, which is the inclusion of `ℝ` in `ℂ` in the first case and the
identity in the second. It is used to treat real symmetric matrices as complex Hermitian
matrices, so that statements about resolvents, which need a complex spectral parameter, are
proved once.

## Main definitions

* `RCLike.toComplex`: the embedding `𝕜 →+* ℂ`, `x ↦ re x + im x * I`.
-/

@[expose] public section

open scoped ComplexConjugate

namespace RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The embedding of an `RCLike` field into the complex numbers: `x ↦ re x + im x * I`. -/
noncomputable def toComplex : 𝕜 →+* ℂ where
  toFun x := ⟨re x, im x⟩
  map_one' := by apply Complex.ext <;> simp
  map_mul' x y := by apply Complex.ext <;> simp
  map_zero' := by apply Complex.ext <;> simp
  map_add' x y := by apply Complex.ext <;> simp

@[simp]
theorem toComplex_re (x : 𝕜) : (toComplex x).re = re x := rfl

@[simp]
theorem toComplex_im (x : 𝕜) : (toComplex x).im = im x := rfl

@[simp]
theorem toComplex_ofReal (r : ℝ) : toComplex (r : 𝕜) = r := by
  apply Complex.ext <;> simp

@[simp]
theorem toComplex_conj (x : 𝕜) : toComplex (conj x) = conj (toComplex x) := by
  apply Complex.ext <;> simp

@[simp]
theorem norm_toComplex (x : 𝕜) : ‖toComplex x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
    ← RCLike.normSq_eq_def', RCLike.normSq_apply]
  rfl

theorem toComplex_injective : Function.Injective (toComplex : 𝕜 → ℂ) :=
  (toComplex : 𝕜 →+* ℂ).injective

theorem continuous_toComplex : Continuous (toComplex : 𝕜 → ℂ) := by
  have h : (toComplex : 𝕜 → ℂ) = fun x ↦ ((re x : ℝ) : ℂ) + ((im x : ℝ) : ℂ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp
  rw [h]
  fun_prop

end RCLike
