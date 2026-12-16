/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.Ensemble.Wigner
public import Dyson.Probability.MatrixCharFun
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Hermitian random matrices with independent entries of given laws

Given a law `ν p` on `𝕜` for each position `p = (i, j)` with `i ≤ j`, this file constructs the law
of the Hermitian random matrix whose entries on and above the diagonal are independent with these
laws. It is the source of examples for `ProbabilityTheory.HasVarianceProfile`: the Gaussian
ensembles are special cases, and so is every Wigner matrix in the classical sense of independent
entries with prescribed distributions.

## Main definitions

* `Matrix.hermitianOfUpper g`: the Hermitian matrix with entries `g` on and above the diagonal.
* `ProbabilityTheory.hermitianEnsemble ν`: the law of `Matrix.hermitianOfUpper g` when the
  entries `g p` are independent with laws `ν p`.

## Main results

* `ProbabilityTheory.hasVarianceProfile_hermitianEnsemble`: if the laws `ν p` are centred with
  finite second moments, the ensemble has a variance profile, given by those second moments.
* `ProbabilityTheory.hermitianEnsemble_map_apply_of_lt`: the entry at a position `p` above the
  diagonal has law `ν p`.
* `ProbabilityTheory.matrixCharFun_hermitianEnsemble`: the characteristic function of the
  ensemble is a product over the positions on and above the diagonal.
* `Finset.sum_sum_eq_sum_upper`: a sum over pairs of indices as a sum over the pairs `i ≤ j`.

## Conventions

A diagonal entry of a Hermitian matrix is real. `Matrix.hermitianOfUpper g` therefore uses the
real part of `g` on the diagonal, which makes it Hermitian for every `g`. A diagonal law `ν (i, i)`
that is carried by the real axis is used unchanged.
-/

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

variable {n : Type*} [LinearOrder n] {𝕜 : Type*} [RCLike 𝕜]

namespace Matrix

/-- The Hermitian matrix whose entries on and above the diagonal are given by `g`. Below the
diagonal the entries are the conjugates. On the diagonal the real part of `g` is used, so that
the matrix is Hermitian for every `g`. -/
def hermitianOfUpper (g : {p : n × n // p.1 ≤ p.2} → 𝕜) : Matrix n n 𝕜 :=
  of fun i j ↦
    if h : i < j then g ⟨(i, j), h.le⟩
    else if h' : j < i then conj (g ⟨(j, i), h'.le⟩)
    else (RCLike.re (g ⟨(i, i), le_rfl⟩) : 𝕜)

theorem hermitianOfUpper_apply_of_lt (g : {p : n × n // p.1 ≤ p.2} → 𝕜) {i j : n} (h : i < j) :
    hermitianOfUpper g i j = g ⟨(i, j), h.le⟩ := by
  simp [hermitianOfUpper, h]

theorem hermitianOfUpper_apply_of_gt (g : {p : n × n // p.1 ≤ p.2} → 𝕜) {i j : n} (h : j < i) :
    hermitianOfUpper g i j = conj (g ⟨(j, i), h.le⟩) := by
  simp [hermitianOfUpper, h, h.not_gt]

theorem hermitianOfUpper_apply_self (g : {p : n × n // p.1 ≤ p.2} → 𝕜) (i : n) :
    hermitianOfUpper g i i = (RCLike.re (g ⟨(i, i), le_rfl⟩) : 𝕜) := by
  simp [hermitianOfUpper]

theorem isHermitian_hermitianOfUpper (g : {p : n × n // p.1 ≤ p.2} → 𝕜) :
    (hermitianOfUpper g).IsHermitian := by
  refine IsHermitian.ext fun i j ↦ ?_
  rcases lt_trichotomy i j with h | rfl | h
  · rw [hermitianOfUpper_apply_of_lt g h, hermitianOfUpper_apply_of_gt g h]
    simp
  · simp [hermitianOfUpper_apply_self]
  · rw [hermitianOfUpper_apply_of_gt g h, hermitianOfUpper_apply_of_lt g h]
    rfl

/-- A Hermitian matrix is recovered from its entries on and above the diagonal. -/
theorem IsHermitian.hermitianOfUpper_apply {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    hermitianOfUpper (fun p : {p : n × n // p.1 ≤ p.2} ↦ A p.1.1 p.1.2) = A := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [hermitianOfUpper_apply_of_lt _ h]
  · rw [hermitianOfUpper_apply_self]
    exact hA.coe_re_apply_self i
  · rw [hermitianOfUpper_apply_of_gt _ h]
    exact hA.apply i j

theorem measurable_hermitianOfUpper :
    Measurable (hermitianOfUpper : ({p : n × n // p.1 ≤ p.2} → 𝕜) → Matrix n n 𝕜) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [hermitianOfUpper_apply_of_lt _ h]
    exact measurable_pi_apply _
  · simp only [hermitianOfUpper_apply_self]
    exact RCLike.measurable_ofReal.comp (RCLike.measurable_re.comp (measurable_pi_apply _))
  · simp only [hermitianOfUpper_apply_of_gt _ h]
    exact RCLike.continuous_conj.measurable.comp (measurable_pi_apply _)

/-- `Matrix.hermitianOfUpper` is continuous. -/
theorem continuous_hermitianOfUpper :
    Continuous (hermitianOfUpper : ({p : n × n // p.1 ≤ p.2} → 𝕜) → Matrix n n 𝕜) := by
  refine continuous_matrix fun i j ↦ ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [hermitianOfUpper_apply_of_lt _ h]
    exact continuous_apply _
  · simp only [hermitianOfUpper_apply_self]
    exact RCLike.continuous_ofReal.comp (RCLike.continuous_re.comp (continuous_apply _))
  · simp only [hermitianOfUpper_apply_of_gt _ h]
    exact RCLike.continuous_conj.comp (continuous_apply _)

/-- `Matrix.hermitianOfUpper` as a continuous real linear map. -/
def hermitianOfUpperCLM (n : Type*) [LinearOrder n] (𝕜 : Type*) [RCLike 𝕜] :
    ({p : n × n // p.1 ≤ p.2} → 𝕜) →L[ℝ] Matrix n n 𝕜 where
  toFun := hermitianOfUpper
  map_add' g g' := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [hermitianOfUpper_apply_of_lt _ h]
    · simp [hermitianOfUpper_apply_self]
    · simp [hermitianOfUpper_apply_of_gt _ h]
  map_smul' c g := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [hermitianOfUpper_apply_of_lt _ h]
    · simp [hermitianOfUpper_apply_self, RCLike.real_smul_eq_coe_mul]
    · simp [hermitianOfUpper_apply_of_gt _ h, RCLike.real_smul_eq_coe_mul]
  cont := continuous_hermitianOfUpper

@[simp]
theorem coe_hermitianOfUpperCLM :
    ⇑(hermitianOfUpperCLM n 𝕜) = hermitianOfUpper := rfl

end Matrix

namespace ProbabilityTheory

variable [Fintype n]

/-- The law of the Hermitian random matrix whose entries on and above the diagonal are
independent, the entry at position `p = (i, j)`, `i ≤ j`, having law `ν p`. On the diagonal the
real part of the entry is used. -/
noncomputable def hermitianEnsemble (ν : {p : n × n // p.1 ≤ p.2} → Measure 𝕜)
    [∀ p, SigmaFinite (ν p)] : Measure (Matrix n n 𝕜) :=
  (Measure.pi ν).map Matrix.hermitianOfUpper

variable {ν : {p : n × n // p.1 ≤ p.2} → Measure 𝕜}

instance [∀ p, IsProbabilityMeasure (ν p)] : IsProbabilityMeasure (hermitianEnsemble ν) :=
  (Measure.isProbabilityMeasure_map_iff Matrix.measurable_hermitianOfUpper.aemeasurable).2
    inferInstance

theorem isHermitian_hermitianEnsemble [∀ p, SigmaFinite (ν p)] :
    ∀ᵐ A ∂hermitianEnsemble ν, A.IsHermitian :=
  (ae_map_iff Matrix.measurable_hermitianOfUpper.aemeasurable
    Matrix.measurableSet_isHermitian).2 (ae_of_all _ Matrix.isHermitian_hermitianOfUpper)

/-- The Hermitian random matrix whose entries on and above the diagonal are independent random
variables `Y p` has the law `hermitianEnsemble` of the laws of the `Y p`. -/
theorem map_hermitianOfUpper_eq_hermitianEnsemble {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : {p : n × n // p.1 ≤ p.2} → Ω → 𝕜}
    (hY : ∀ p, AEMeasurable (Y p) P)
    (hind : iIndepFun Y P) :
    P.map (fun ω ↦ Matrix.hermitianOfUpper fun p ↦ Y p ω) =
      hermitianEnsemble fun p ↦ P.map (Y p) := by
  rw [hermitianEnsemble, ← hind.map_fun_eq_pi_map hY,
    AEMeasurable.map_map_of_aemeasurable Matrix.measurable_hermitianOfUpper.aemeasurable
      (AEMeasurable.of_eval hY)]
  rfl

/-- The entry above the diagonal at position `(i, j)` has law `ν (i, j)`. -/
theorem hermitianEnsemble_map_apply_of_lt [∀ p, IsProbabilityMeasure (ν p)] {i j : n}
    (h : i < j) : (hermitianEnsemble ν).map (fun A ↦ A i j) = ν ⟨(i, j), h.le⟩ := by
  rw [hermitianEnsemble, Measure.map_map Matrix.measurable_apply
    Matrix.measurable_hermitianOfUpper]
  have hfun : (fun A : Matrix n n 𝕜 ↦ A i j) ∘ Matrix.hermitianOfUpper =
      fun g ↦ g ⟨(i, j), h.le⟩ := by
    funext g
    simp [Matrix.hermitianOfUpper_apply_of_lt _ h]
  rw [hfun]
  exact (measurePreserving_eval ν _).map_eq

/-- The entry below the diagonal at position `(i, j)` has the law of the conjugate of
`ν (j, i)`. -/
theorem hermitianEnsemble_map_apply_of_gt [∀ p, IsProbabilityMeasure (ν p)] {i j : n}
    (h : j < i) :
    (hermitianEnsemble ν).map (fun A ↦ A i j) = (ν ⟨(j, i), h.le⟩).map fun x ↦ conj x := by
  rw [hermitianEnsemble, Measure.map_map Matrix.measurable_apply
    Matrix.measurable_hermitianOfUpper]
  have hfun : (fun A : Matrix n n 𝕜 ↦ A i j) ∘ Matrix.hermitianOfUpper =
      (fun x : 𝕜 ↦ conj x) ∘ fun g ↦ g ⟨(j, i), h.le⟩ := by
    funext g
    simp [Matrix.hermitianOfUpper_apply_of_gt _ h]
  have hconj : Measurable fun x : 𝕜 ↦ conj x := RCLike.continuous_conj.measurable
  rw [hfun, ← Measure.map_map hconj (measurable_pi_apply _), (measurePreserving_eval ν _).map_eq]

/-- The entry on the diagonal at position `(i, i)` has the law of the real part of
`ν (i, i)`. -/
theorem hermitianEnsemble_map_apply_self [∀ p, IsProbabilityMeasure (ν p)] (i : n) :
    (hermitianEnsemble ν).map (fun A ↦ A i i) =
      (ν ⟨(i, i), le_rfl⟩).map fun x ↦ (RCLike.re x : 𝕜) := by
  rw [hermitianEnsemble, Measure.map_map Matrix.measurable_apply
    Matrix.measurable_hermitianOfUpper]
  have hfun : (fun A : Matrix n n 𝕜 ↦ A i i) ∘ Matrix.hermitianOfUpper =
      (fun x : 𝕜 ↦ (RCLike.re x : 𝕜)) ∘ fun g ↦ g ⟨(i, i), le_rfl⟩ := by
    funext g
    simp [Matrix.hermitianOfUpper_apply_self]
  have hre : Measurable fun x : 𝕜 ↦ (RCLike.re x : 𝕜) :=
    RCLike.measurable_ofReal.comp RCLike.measurable_re
  rw [hfun, ← Measure.map_map hre (measurable_pi_apply _), (measurePreserving_eval ν _).map_eq]

/-- If the laws of the entries are centred with finite second moments, the ensemble has a
variance profile: `𝔼 ‖x‖ ^ 2` off the diagonal and `𝔼 (re x) ^ 2` on it. -/
theorem hasVarianceProfile_hermitianEnsemble [∀ p, IsProbabilityMeasure (ν p)]
    (hν : ∀ p, MemLp id 2 (ν p)) (hmean : ∀ p, ∫ x, x ∂ν p = 0) :
    HasVarianceProfile
      (Matrix.of fun i j ↦ if i = j then ∫ x, RCLike.re x ^ 2 ∂ν ⟨(i, i), le_rfl⟩
        else ∫ x, ‖x‖ ^ 2 ∂ν ⟨(min i j, max i j), min_le_max⟩)
      (hermitianEnsemble ν) := by
  have hmeas := Matrix.measurable_hermitianOfUpper (n := n) (𝕜 := 𝕜)
  have hentry : ∀ i j, AEStronglyMeasurable (fun A : Matrix n n 𝕜 ↦ A i j)
      ((Measure.pi ν).map Matrix.hermitianOfUpper) :=
    fun i j ↦ Matrix.measurable_apply.aestronglyMeasurable
  have hnorm : ∀ i j, AEStronglyMeasurable (fun A : Matrix n n 𝕜 ↦ ‖A i j‖ ^ 2)
      ((Measure.pi ν).map Matrix.hermitianOfUpper) :=
    fun i j ↦ (Matrix.measurable_apply.norm.pow_const 2).aestronglyMeasurable
  have hre : Measurable fun x : 𝕜 ↦ (RCLike.re x : 𝕜) :=
    RCLike.measurable_ofReal.comp RCLike.measurable_re
  have hint : ∀ p, Integrable (fun x : 𝕜 ↦ x) (ν p) := fun p ↦ (hν p).integrable one_le_two
  refine ⟨isHermitian_hermitianEnsemble, ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · refine iIndepFun.map ?_ hmeas.aemeasurable fun p ↦ Matrix.measurable_apply
    have hfun : (fun (p : {p : n × n // p.1 ≤ p.2}) ↦
        (fun A : Matrix n n 𝕜 ↦ A p.1.1 p.1.2) ∘ Matrix.hermitianOfUpper) =
        fun p g ↦ (if p.1.1 < p.1.2 then id else fun x : 𝕜 ↦ (RCLike.re x : 𝕜)) (g p) := by
      funext p g
      obtain ⟨⟨i, j⟩, hij⟩ := p
      rcases (show i ≤ j from hij).lt_or_eq with h | rfl
      · simp [Matrix.hermitianOfUpper_apply_of_lt _ h, h]
      · simp [Matrix.hermitianOfUpper_apply_self]
    rw [hfun]
    refine iIndepFun_pi (μ := ν) (X := fun p : {p : n × n // p.1 ≤ p.2} ↦
      if p.1.1 < p.1.2 then id else fun x : 𝕜 ↦ (RCLike.re x : 𝕜)) fun p ↦ ?_
    split_ifs
    · exact aemeasurable_id
    · exact hre.aemeasurable
  · refine (memLp_map_measure_iff (hentry i j) hmeas.aemeasurable).2 ?_
    rcases lt_trichotomy i j with h | rfl | h
    · convert (hν ⟨(i, j), h.le⟩).comp_measurePreserving (measurePreserving_eval ν _) using 1
      funext g
      simp [Matrix.hermitianOfUpper_apply_of_lt _ h]
    · convert ((hν ⟨(i, i), le_rfl⟩).re.ofReal (K := 𝕜)).comp_measurePreserving
        (measurePreserving_eval ν _) using 1
      funext g
      simp [Matrix.hermitianOfUpper_apply_self]
    · convert (hν ⟨(j, i), h.le⟩).star.comp_measurePreserving (measurePreserving_eval ν _) using 1
      funext g
      simp [Matrix.hermitianOfUpper_apply_of_gt _ h]
  · rw [hermitianEnsemble, integral_map hmeas.aemeasurable (hentry i j)]
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [Matrix.hermitianOfUpper_apply_of_lt _ h]
      exact (integral_comp_eval (μ := ν) (i := ⟨(i, j), h.le⟩) (f := fun x ↦ x)
        aestronglyMeasurable_id).trans (hmean _)
    · simp only [Matrix.hermitianOfUpper_apply_self]
      refine (integral_comp_eval (μ := ν) (i := ⟨(i, i), le_rfl⟩)
        (f := fun x ↦ (RCLike.re x : 𝕜)) hre.aestronglyMeasurable).trans ?_
      rw [integral_ofReal, integral_re (hint _), hmean, map_zero, RCLike.ofReal_zero]
    · simp only [Matrix.hermitianOfUpper_apply_of_gt _ h]
      refine (integral_comp_eval (μ := ν) (i := ⟨(j, i), h.le⟩) (f := fun x ↦ conj x)
        RCLike.continuous_conj.aestronglyMeasurable).trans ?_
      rw [integral_conj, hmean, map_zero]
  · rw [hermitianEnsemble, integral_map hmeas.aemeasurable (hnorm i j)]
    rcases lt_trichotomy i j with h | rfl | h
    · have hp : (⟨(min i j, max i j), min_le_max⟩ : {p : n × n // p.1 ≤ p.2}) =
          ⟨(i, j), h.le⟩ := Subtype.ext (by simp [h.le])
      simp only [Matrix.hermitianOfUpper_apply_of_lt _ h, Matrix.of_apply, h.ne, ↓reduceIte, hp]
      exact integral_comp_eval (μ := ν) (i := ⟨(i, j), h.le⟩) (f := fun x ↦ ‖x‖ ^ 2)
        (measurable_norm.pow_const 2).aestronglyMeasurable
    · simp only [Matrix.hermitianOfUpper_apply_self, Matrix.of_apply, ↓reduceIte]
      refine (integral_comp_eval (μ := ν) (i := ⟨(i, i), le_rfl⟩)
        (f := fun x ↦ ‖(RCLike.re x : 𝕜)‖ ^ 2) (hre.norm.pow_const 2).aestronglyMeasurable).trans ?_
      simp [sq_abs]
    · have hp : (⟨(min i j, max i j), min_le_max⟩ : {p : n × n // p.1 ≤ p.2}) =
          ⟨(j, i), h.le⟩ := Subtype.ext (by simp [h.le])
      simp only [Matrix.hermitianOfUpper_apply_of_gt _ h, Matrix.of_apply, h.ne', ↓reduceIte, hp,
        RCLike.norm_conj]
      exact integral_comp_eval (μ := ν) (i := ⟨(j, i), h.le⟩) (f := fun x ↦ ‖x‖ ^ 2)
        (measurable_norm.pow_const 2).aestronglyMeasurable

/-! ### The characteristic function -/

/-- A sum over pairs of indices as a sum over the pairs `i ≤ j`. -/
theorem _root_.Finset.sum_sum_eq_sum_upper {M : Type*} [AddCommMonoid M] (f : n → n → M) :
    ∑ i, ∑ j, f i j = ∑ p : {p : n × n // p.1 ≤ p.2},
      if p.1.1 = p.1.2 then f p.1.1 p.1.1 else f p.1.1 p.1.2 + f p.1.2 p.1.1 := by
  classical
  let h : n × n → M := fun p ↦ if p.1 = p.2 then f p.1 p.1 else f p.1 p.2 + f p.2 p.1
  have hR : ∑ p : {p : n × n // p.1 ≤ p.2}, h p = ∑ i, ∑ j, if i ≤ j then h (i, j) else 0 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : n × n ↦ p.1 ≤ p.2) (by simp) h,
      Finset.sum_filter, Fintype.sum_prod_type]
  have hL : ∀ i j, f i j = (if i < j then f i j else 0) + (if i = j then f i j else 0) +
      (if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij, hij.ne, hij.asymm]
    · subst hij
      simp
    · simp [hij, hij.ne', hij.asymm]
  change _ = ∑ p : {p : n × n // p.1 ≤ p.2}, h p
  rw [hR]
  calc ∑ i, ∑ j, f i j
      = ∑ i, ∑ j, ((if i < j then f i j else 0) + (if i = j then f i j else 0)) +
          ∑ i, ∑ j, (if j < i then f i j else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hL i j
    _ = ∑ i, ∑ j, ((if i < j then f i j else 0) + (if i = j then f i j else 0)) +
          ∑ i, ∑ j, (if i < j then f j i else 0) := by
        rw [Finset.sum_comm (f := fun i j ↦ if j < i then f i j else 0)]
    _ = ∑ i, ∑ j, if i ≤ j then h (i, j) else 0 := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rcases lt_trichotomy i j with hij | hij | hij
        · simp [h, hij, hij.ne, hij.le]
        · subst hij
          simp [h]
        · simp [h, hij.not_ge, hij.ne', hij.asymm]

open Matrix in
/-- **The characteristic function of a Hermitian ensemble** is a product over the entries on and
above the diagonal. -/
theorem matrixCharFun_hermitianEnsemble (ν : {p : n × n // p.1 ≤ p.2} → Measure 𝕜)
    [∀ p, IsProbabilityMeasure (ν p)] (B : Matrix n n 𝕜) :
    matrixCharFun (hermitianEnsemble ν) B = ∏ p : {p : n × n // p.1 ≤ p.2},
      ∫ z, Complex.exp ((RCLike.re (conj (if p.1.1 = p.1.2 then (RCLike.re (B p.1.1 p.1.1) : 𝕜)
        else B p.1.1 p.1.2 + conj (B p.1.2 p.1.1)) * z) : ℝ) * Complex.I) ∂ν p := by
  rw [matrixCharFun, hermitianEnsemble, integral_map measurable_hermitianOfUpper.aemeasurable
    (measurable_exp_re_trace_conjTranspose_mul B).aestronglyMeasurable]
  have key : ∀ g : {p : n × n // p.1 ≤ p.2} → 𝕜,
      RCLike.re (Bᴴ * hermitianOfUpper g).trace = ∑ p : {p : n × n // p.1 ≤ p.2},
        RCLike.re (conj (if p.1.1 = p.1.2 then (RCLike.re (B p.1.1 p.1.1) : 𝕜)
          else B p.1.1 p.1.2 + conj (B p.1.2 p.1.1)) * g p) := by
    intro g
    rw [Matrix.re_trace_conjTranspose_mul, Finset.sum_sum_eq_sum_upper]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    obtain ⟨⟨i, j⟩, hij⟩ := p
    simp only
    by_cases hd : i = j
    · subst hd
      simp only [↓reduceIte, hermitianOfUpper_apply_self, RCLike.conj_ofReal,
        RCLike.re_ofReal_mul]
      rw [mul_comm (conj (B i i)), RCLike.re_ofReal_mul, RCLike.conj_re, mul_comm]
    · have hlt : i < j := lt_of_le_of_ne hij hd
      simp only [hd, ↓reduceIte, hermitianOfUpper_apply_of_lt g hlt,
        hermitianOfUpper_apply_of_gt g hlt]
      rw [map_add (starRingEnd 𝕜), RCLike.conj_conj, add_mul, map_add RCLike.re]
      congr 1
      rw [← map_mul (starRingEnd 𝕜), RCLike.conj_re]
  simp_rw [key]
  push_cast
  simp_rw [Finset.sum_mul, Complex.exp_sum]
  exact integral_fintype_prod_eq_prod (𝕜 := ℂ)
    (fun (p : {p : n × n // p.1 ≤ p.2}) (z : 𝕜) ↦
      Complex.exp ((RCLike.re (conj (if p.1.1 = p.1.2 then (RCLike.re (B p.1.1 p.1.1) : 𝕜)
        else B p.1.1 p.1.2 + conj (B p.1.2 p.1.1)) * z) : ℝ) * Complex.I))

end ProbabilityTheory
