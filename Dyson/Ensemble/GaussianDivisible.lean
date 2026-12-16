/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.Ensemble.Gaussian
public import Dyson.Ensemble.Wigner.ToComplex
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Independence.Integration

/-!
# Gaussian divisible ensembles and the matrix Ornstein–Uhlenbeck flow

For a random matrix `H₀` and an independent random matrix `G`, the matrix

`H t = e ^ (-t / 2) H₀ + √(1 - e ^ (-t)) G`

interpolates between `H₀` at `t = 0` and `G` as `t → ∞`. When `G` is a Gaussian ensemble this is
the law at time `t` of the matrix Ornstein–Uhlenbeck process `dH = dB - H / 2 dt` started from
`H₀`, and `H t` is called a Gaussian divisible ensemble. The second step of the proof of
universality by Erdős, Schlein, Yau and their coauthors is that `H t` has the local statistics of
`G` as soon as `t` is a little larger than `1 / N`; the eigenvalues of `H t` follow Dyson's
Brownian motion.

This file defines the law of `H t`. It does not define the process: the stochastic differential
equation needs Itô calculus, which mathlib does not have.

## Main definitions

* `ProbabilityTheory.gaussianDivisible γ t μ`: the law of `e ^ (-t / 2) H₀ + √(1 - e ^ (-t)) G`
  for independent `H₀` of law `μ` and `G` of law `γ`.

## Main results

* `ProbabilityTheory.gaussianDivisible_zero`: at `t = 0` it is `μ`.
* `ProbabilityTheory.isHermitian_gaussianDivisible`: it is carried by Hermitian matrices when
  `μ` and `γ` are.
* `ProbabilityTheory.integral_norm_sq_apply_gaussianDivisible`: when the entry of `G` is
  centred, the second moment of an entry is `e ^ (-t)` times that of `H₀` plus `1 - e ^ (-t)`
  times that of `G`. This checks the two coefficients of the definition. Without the centring
  there is a cross term: for `H₀ = G = 1` it is `2 e ^ (-t / 2) √(1 - e ^ (-t))`.
* `ProbabilityTheory.HasVarianceProfile.gaussianDivisible`: the flow of a matrix with independent
  entries has independent entries, with variance profile `e ^ (-t) S + (1 - e ^ (-t)) S'`.
* `ProbabilityTheory.gaussianDivisible_gaussianOrthogonalEnsemble_self`,
  `ProbabilityTheory.gaussianDivisible_gaussianUnitaryEnsemble_self`: the Gaussian ensembles are
  invariant under their flow.
* `ProbabilityTheory.gaussianDivisible_gaussianDivisible_gaussianOrthogonalEnsemble`,
  `ProbabilityTheory.gaussianDivisible_gaussianDivisible_gaussianUnitaryEnsemble`: the flow is a
  semigroup.
* `ProbabilityTheory.gaussianOrthogonalEnsemble_prod_map_smul_add_smul`,
  `ProbabilityTheory.gaussianUnitaryEnsemble_prod_map_smul_add_smul`: the Gaussian ensembles are
  stable, `a G + b G' ∼ √(a ^ 2 + b ^ 2) G` for independent copies. Invariance and the semigroup
  property are consequences of stability alone (`gaussianDivisible_self_of_stable`,
  `gaussianDivisible_gaussianDivisible_of_stable`).

## The proofs

Independence of the entries along the flow is `iIndepFun.prod_map₂`: two independent families on
the two factors of a product space, combined index by index, are an independent family. Its proof
integrates over one factor and then the other.

Stability is proved entry by entry and then lifted. For one entry it is mathlib's invariance of
`ν.prod ν` under rotations for a centred Gaussian measure `ν` (`IsGaussian.map_rotation_eq_self`),
applied on `ℝ` or `ℂ`; the standard complex Gaussian is a Gaussian measure as a convolution of
two images of real Gaussians. The lift to the matrix uses that the entries are a product measure
(`map_prod_pi_pi_eq_map_pi`, again by independence) and that `Matrix.hermitianOfUpper` is linear
over the reals.

## Conventions

* The matrices are not rescaled: the entries have size `1`, as everywhere in this library. In
  Erdős–Yau (12.1) the matrix is divided by `√N` and the noise is `dB / √N`.
* `t` is a real number; the definition is meant for `t ≥ 0`. For `t < 0` the square root is `0`
  by convention.

## References

* Erdős, Yau, *A dynamical approach to random matrix theory*, Sections 5.2 and 12.1, and (12.21).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace ProbabilityTheory

variable {n : Type*} {𝕜 : Type*} [RCLike 𝕜]

/-- **The Gaussian divisible ensemble**: the law of `e ^ (-t / 2) H₀ + √(1 - e ^ (-t)) G`, where
`H₀` has law `μ`, `G` has law `γ`, and they are independent. With `γ` a Gaussian ensemble it is
the law at time `t` of the matrix Ornstein–Uhlenbeck process started from `μ`.
Erdős–Yau (12.21). -/
noncomputable def gaussianDivisible (γ : Measure (Matrix n n 𝕜)) (t : ℝ)
    (μ : Measure (Matrix n n 𝕜)) : Measure (Matrix n n 𝕜) :=
  (μ.prod γ).map fun p ↦
    ((Real.exp (-t / 2) : ℝ) : 𝕜) • p.1 + ((√(1 - Real.exp (-t)) : ℝ) : 𝕜) • p.2

/-- The map `(H₀, G) ↦ a H₀ + b G` is measurable. -/
theorem measurable_smul_fst_add_smul_snd (a b : 𝕜) :
    Measurable fun p : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ a • p.1 + b • p.2 :=
  Measurable.of_eval_matrix _ fun i j ↦ by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((Matrix.measurable_apply.comp measurable_fst).const_mul _).add
      ((Matrix.measurable_apply.comp measurable_snd).const_mul _)

variable {γ μ : Measure (Matrix n n 𝕜)} {t : ℝ}

instance [IsProbabilityMeasure γ] [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (gaussianDivisible γ t μ) := by
  unfold gaussianDivisible
  infer_instance

/-- At time `0` the flow is at its initial law. -/
theorem gaussianDivisible_zero [IsProbabilityMeasure γ] [SFinite μ] :
    gaussianDivisible γ 0 μ = μ := by
  have h : (fun p : Matrix n n 𝕜 × Matrix n n 𝕜 ↦
      ((Real.exp (-0 / 2) : ℝ) : 𝕜) • p.1 + ((√(1 - Real.exp (-0)) : ℝ) : 𝕜) • p.2) = Prod.fst := by
    funext p
    simp
  rw [gaussianDivisible, h, Measure.map_fst_prod]
  simp

/-- The Gaussian divisible ensemble is carried by Hermitian matrices when `μ` and `γ` are. -/
theorem isHermitian_gaussianDivisible [Countable n] [SFinite μ] [SFinite γ]
    (hμ : ∀ᵐ A ∂μ, A.IsHermitian) (hγ : ∀ᵐ A ∂γ, A.IsHermitian) (t : ℝ) :
    ∀ᵐ A ∂gaussianDivisible γ t μ, A.IsHermitian := by
  rw [gaussianDivisible, ae_map_iff (measurable_smul_fst_add_smul_snd _ _).aemeasurable
    Matrix.measurableSet_isHermitian]
  have h1 : ∀ᵐ p ∂μ.prod γ, p.1.IsHermitian := Measure.quasiMeasurePreserving_fst.ae hμ
  have h2 : ∀ᵐ p ∂μ.prod γ, p.2.IsHermitian := Measure.quasiMeasurePreserving_snd.ae hγ
  filter_upwards [h1, h2] with p hp1 hp2
  exact (Matrix.IsHermitian.smul_ofReal hp1 _).add (Matrix.IsHermitian.smul_ofReal hp2 _)

/-- **The second moment of an entry along the flow**: `𝔼 ‖H t i j‖ ^ 2` is
`e ^ (-t) 𝔼 ‖H₀ i j‖ ^ 2 + (1 - e ^ (-t)) 𝔼 ‖G i j‖ ^ 2` when the entry of `G` is centred. In
particular, if the two entries have the same variance, the flow preserves it. -/
theorem integral_norm_sq_apply_gaussianDivisible [IsProbabilityMeasure μ]
    [IsProbabilityMeasure γ] (i j : n) (hμ : MemLp (fun A : Matrix n n 𝕜 ↦ A i j) 2 μ)
    (hγ : MemLp (fun A : Matrix n n 𝕜 ↦ A i j) 2 γ) (hγ0 : ∫ A, A i j ∂γ = 0) (ht : 0 ≤ t) :
    ∫ A, ‖A i j‖ ^ 2 ∂gaussianDivisible γ t μ =
      Real.exp (-t) * ∫ A, ‖A i j‖ ^ 2 ∂μ + (1 - Real.exp (-t)) * ∫ A, ‖A i j‖ ^ 2 ∂γ := by
  set a : ℝ := Real.exp (-t / 2) with ha
  set b : ℝ := √(1 - Real.exp (-t)) with hb
  have ha2 : a ^ 2 = Real.exp (-t) := by
    rw [ha, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hb2 : b ^ 2 = 1 - Real.exp (-t) :=
    Real.sq_sqrt (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)))
  have hx : Integrable (fun A : Matrix n n 𝕜 ↦ A i j) μ := hμ.integrable one_le_two
  have hy : Integrable (fun A : Matrix n n 𝕜 ↦ A i j) γ := hγ.integrable one_le_two
  have hx2 : Integrable (fun A : Matrix n n 𝕜 ↦ ‖A i j‖ ^ 2) μ :=
    hμ.integrable_norm_pow (by norm_num)
  have hy2 : Integrable (fun A : Matrix n n 𝕜 ↦ ‖A i j‖ ^ 2) γ :=
    hγ.integrable_norm_pow (by norm_num)
  have key : ∀ x y : 𝕜, ‖(a : 𝕜) * x + (b : 𝕜) * y‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 +
      2 * (a * b) * (RCLike.re x * RCLike.re y + RCLike.im x * RCLike.im y) := by
    intro x y
    rw [← RCLike.normSq_eq_def', ← RCLike.normSq_eq_def', ← RCLike.normSq_eq_def',
      RCLike.normSq_apply, RCLike.normSq_apply, RCLike.normSq_apply]
    simp only [map_add, RCLike.re_ofReal_mul, RCLike.im_ofReal_mul]
    ring
  have i1 : Integrable (fun p : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ a ^ 2 * ‖p.1 i j‖ ^ 2)
      (μ.prod γ) := (hx2.comp_fst γ).const_mul _
  have i2 : Integrable (fun p : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ b ^ 2 * ‖p.2 i j‖ ^ 2)
      (μ.prod γ) := (hy2.comp_snd μ).const_mul _
  have i3 : Integrable (fun p : Matrix n n 𝕜 × Matrix n n 𝕜 ↦
      RCLike.re (p.1 i j) * RCLike.re (p.2 i j)) (μ.prod γ) := hx.re.mul_prod hy.re
  have i4 : Integrable (fun p : Matrix n n 𝕜 × Matrix n n 𝕜 ↦
      RCLike.im (p.1 i j) * RCLike.im (p.2 i j)) (μ.prod γ) := hx.im.mul_prod hy.im
  have i12 : Integrable (fun p : Matrix n n 𝕜 × Matrix n n 𝕜 ↦
      a ^ 2 * ‖p.1 i j‖ ^ 2 + b ^ 2 * ‖p.2 i j‖ ^ 2) (μ.prod γ) := i1.add i2
  have i34 : Integrable (fun p : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ 2 * (a * b) *
      (RCLike.re (p.1 i j) * RCLike.re (p.2 i j) + RCLike.im (p.1 i j) * RCLike.im (p.2 i j)))
      (μ.prod γ) := (i3.add i4).const_mul _
  have hre0 : ∫ A : Matrix n n 𝕜, RCLike.re (A i j) ∂γ = 0 := by
    have h := integral_re hy
    rw [h, hγ0, map_zero]
  have him0 : ∫ A : Matrix n n 𝕜, RCLike.im (A i j) ∂γ = 0 := by
    have h := integral_im hy
    rw [h, hγ0, map_zero]
  rw [gaussianDivisible, ← ha, ← hb,
    integral_map (measurable_smul_fst_add_smul_snd _ _).aemeasurable
      (Matrix.measurable_apply.norm.pow_const 2).aestronglyMeasurable]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, key]
  rw [integral_add i12 i34, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_add i3 i4,
    integral_prod_mul (fun A : Matrix n n 𝕜 ↦ RCLike.re (A i j))
      (fun A : Matrix n n 𝕜 ↦ RCLike.re (A i j)),
    integral_prod_mul (fun A : Matrix n n 𝕜 ↦ RCLike.im (A i j))
      (fun A : Matrix n n 𝕜 ↦ RCLike.im (A i j)), hre0, him0,
    integral_fun_fst (f := fun A : Matrix n n 𝕜 ↦ ‖A i j‖ ^ 2),
    integral_fun_snd (f := fun A : Matrix n n 𝕜 ↦ ‖A i j‖ ^ 2), ha2, hb2]
  simp

/-- Independent families on two factors of a product, combined index by index, form an
independent family. -/
theorem iIndepFun.prod_map₂ {ι Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {μ : Measure Ω} {γ : Measure Ω'} {β β' δ : ι → Type*} {mβ : ∀ i, MeasurableSpace (β i)}
    {mβ' : ∀ i, MeasurableSpace (β' i)} {mδ : ∀ i, MeasurableSpace (δ i)}
    {X : ∀ i, Ω → β i} {Y : ∀ i, Ω' → β' i} (hX : iIndepFun X μ) (hY : iIndepFun Y γ)
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ i, Measurable (Y i))
    {φ : ∀ i, β i → β' i → δ i} (hφ : ∀ i, Measurable (Function.uncurry (φ i))) :
    iIndepFun (fun i (q : Ω × Ω') ↦ φ i (X i q.1) (Y i q.2)) (μ.prod γ) := by
  classical
  have hμ := hX.isProbabilityMeasure
  have hγ := hY.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets H
  have hW : ∀ i ∈ S, MeasurableSet
      ((fun q : Ω × Ω' ↦ φ i (X i q.1) (Y i q.2)) ⁻¹' sets i) := fun i hi ↦
    ((hφ i).comp (((hXm i).comp measurable_fst).prodMk ((hYm i).comp measurable_snd))) (H i hi)
  -- the conditional probability of the event of index `i`, as a function of `X i`
  let G : ∀ i, β i → ℝ≥0∞ := fun i x ↦
    if i ∈ S then γ {ω' | φ i x (Y i ω') ∈ sets i} else 1
  have hG : ∀ i, Measurable (G i) := by
    intro i
    by_cases hi : i ∈ S
    · have hV : MeasurableSet {p : β i × Ω' | φ i p.1 (Y i p.2) ∈ sets i} :=
        ((hφ i).comp (measurable_fst.prodMk ((hYm i).comp measurable_snd))) (H i hi)
      have := measurable_measure_prodMk_left (ν := γ) hV
      simpa [G, hi] using this
    · simp only [G, hi, ↓reduceIte]
      exact measurable_const
  have hinner : ∀ ω, γ (Prod.mk ω ⁻¹' ⋂ i ∈ S,
      (fun q : Ω × Ω' ↦ φ i (X i q.1) (Y i q.2)) ⁻¹' sets i) = ∏ i ∈ S, G i (X i ω) := by
    intro ω
    have hset : Prod.mk ω ⁻¹' (⋂ i ∈ S, (fun q : Ω × Ω' ↦ φ i (X i q.1) (Y i q.2)) ⁻¹' sets i) =
        ⋂ i ∈ S, Y i ⁻¹' {y | φ i (X i ω) y ∈ sets i} := by
      ext ω'
      simp
    rw [hset, hY.measure_inter_preimage_eq_mul S (sets := fun i ↦ {y | φ i (X i ω) y ∈ sets i})
      fun i hi ↦ ((hφ i).comp measurable_prodMk_left) (H i hi)]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp only [G, hi, ↓reduceIte]
    rfl
  rw [Measure.prod_apply (Finset.measurableSet_biInter S hW)]
  simp_rw [hinner]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun S (fun i ω ↦ G i (X i ω))
    (hX.comp G hG) fun i ↦ (hG i).comp (hXm i)]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Measure.prod_apply (hW i hi)]
  refine lintegral_congr fun ω ↦ ?_
  simp only [G, hi, ↓reduceIte]
  rfl

section VarianceProfile

variable [LinearOrder n] [Countable n] {S S' : Matrix n n ℝ}

/-- **The flow of a matrix with independent entries has independent entries**: if `μ` has
variance profile `S` and `γ` has variance profile `S'`, the Gaussian divisible ensemble at time
`t ≥ 0` has variance profile `e ^ (-t) S + (1 - e ^ (-t)) S'`. -/
theorem HasVarianceProfile.gaussianDivisible (hμ : HasVarianceProfile S μ)
    (hγ : HasVarianceProfile S' γ) (ht : 0 ≤ t) :
    HasVarianceProfile (Real.exp (-t) • S + (1 - Real.exp (-t)) • S')
      (gaussianDivisible γ t μ) := by
  have hPμ := hμ.isProbabilityMeasure
  have hPγ := hγ.isProbabilityMeasure
  have hΦ := measurable_smul_fst_add_smul_snd (n := n) ((Real.exp (-t / 2) : ℝ) : 𝕜)
    ((√(1 - Real.exp (-t)) : ℝ) : 𝕜)
  have hentry : ∀ i j, Measurable fun A : Matrix n n 𝕜 ↦ A i j := fun i j ↦
    Matrix.measurable_apply
  refine ⟨isHermitian_gaussianDivisible hμ.isHermitian hγ.isHermitian t, ?_, fun i j ↦ ?_,
    fun i j ↦ ?_, fun i j ↦ ?_⟩
  · -- independence: the entries of the two matrices are independent families on the two factors
    refine iIndepFun.map ?_ hΦ.aemeasurable fun p ↦ hentry _ _
    exact hμ.iIndepFun.prod_map₂ hγ.iIndepFun (fun p ↦ hentry _ _) (fun p ↦ hentry _ _)
      (φ := fun _ x y ↦ ((Real.exp (-t / 2) : ℝ) : 𝕜) * x + ((√(1 - Real.exp (-t)) : ℝ) : 𝕜) * y)
      fun _ ↦ by fun_prop
  · rw [ProbabilityTheory.gaussianDivisible,
      memLp_map_measure_iff (hentry i j).aestronglyMeasurable hΦ.aemeasurable]
    exact (((hμ.memLp i j).comp_fst γ).const_mul _).add (((hγ.memLp i j).comp_snd μ).const_mul _)
  · rw [ProbabilityTheory.gaussianDivisible,
      integral_map hΦ.aemeasurable (hentry i j).aestronglyMeasurable]
    have h1 : Integrable (fun p : Matrix n n 𝕜 × Matrix n n 𝕜 ↦
        ((Real.exp (-t / 2) : ℝ) : 𝕜) * p.1 i j) (μ.prod γ) :=
      ((hμ.integrable_apply i j).comp_fst γ).const_mul _
    have h2 : Integrable (fun p : Matrix n n 𝕜 × Matrix n n 𝕜 ↦
        ((√(1 - Real.exp (-t)) : ℝ) : 𝕜) * p.2 i j) (μ.prod γ) :=
      ((hγ.integrable_apply i j).comp_snd μ).const_mul _
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
      integral_fun_fst (f := fun A : Matrix n n 𝕜 ↦ A i j),
      integral_fun_snd (f := fun A : Matrix n n 𝕜 ↦ A i j), hμ.integral_eq_zero,
      hγ.integral_eq_zero]
    simp
  · rw [integral_norm_sq_apply_gaussianDivisible i j (hμ.memLp i j) (hγ.memLp i j)
      (hγ.integral_eq_zero i j) ht, hμ.integral_norm_sq, hγ.integral_norm_sq]
    simp

/-- The flow of a Wigner matrix towards a Wigner matrix is a Wigner matrix. -/
theorem IsWigner.gaussianDivisible (hμ : IsWigner μ) (hγ : IsWigner γ) (ht : 0 ≤ t) :
    IsWigner (gaussianDivisible γ t μ) := by
  obtain ⟨S, hS, hS1⟩ := hμ
  obtain ⟨S', hS', hS1'⟩ := hγ
  refine ⟨_, hS.gaussianDivisible hS' ht, fun i j hij ↦ ?_⟩
  simp [hS1 i j hij, hS1' i j hij]

end VarianceProfile

/-! ### Stable laws -/

/-- **Stability of centred Gaussian measures**: if `x` and `y` are independent with the centred
Gaussian law `ν`, then `a • x + b • y` has the law of `√(a ^ 2 + b ^ 2) • x`. It follows from the
invariance of `ν.prod ν` under rotations. -/
theorem IsGaussian.map_smul_add_smul_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {ν : Measure E} [IsGaussian ν] (hν : ν[id] = 0) (a b : ℝ) :
    (ν.prod ν).map (fun p ↦ a • p.1 + b • p.2) = ν.map fun x ↦ √(a ^ 2 + b ^ 2) • x := by
  set c : ℝ := √(a ^ 2 + b ^ 2) with hc
  obtain ⟨θ, hcos, hsin⟩ : ∃ θ : ℝ, a = c * Real.cos θ ∧ b = c * Real.sin θ := by
    have hnorm : ‖(⟨a, b⟩ : ℂ)‖ = c := by
      rw [Complex.norm_def, Complex.normSq_mk, hc]
      congr 1
      ring
    by_cases hz : (⟨a, b⟩ : ℂ) = 0
    · have ha : a = 0 := congrArg Complex.re hz
      have hb : b = 0 := congrArg Complex.im hz
      refine ⟨0, ?_, ?_⟩ <;> simp [hc, ha, hb]
    · have hc0 : c ≠ 0 := by rw [← hnorm]; exact norm_ne_zero_iff.2 hz
      refine ⟨Complex.arg ⟨a, b⟩, ?_, ?_⟩
      · rw [Complex.cos_arg hz, hnorm]
        field_simp
      · rw [Complex.sin_arg, hnorm]
        field_simp
  have hfun : (fun p : E × E ↦ a • p.1 + b • p.2) =
      (fun q : E × E ↦ c • q.1) ∘ ContinuousLinearMap.rotation θ := by
    funext p
    simp only [Function.comp_apply, ContinuousLinearMap.rotation_apply, smul_add, smul_smul]
    rw [← hcos, ← hsin]
  have hm : Measurable fun q : E × E ↦ c • q.1 := measurable_fst.const_smul c
  rw [hfun, ← Measure.map_map hm (ContinuousLinearMap.rotation θ).continuous.measurable,
    IsGaussian.map_rotation_eq_self hν θ]
  have hcomp : (fun q : E × E ↦ c • q.1) = (fun x : E ↦ c • x) ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map (measurable_const_smul c) measurable_fst, Measure.map_fst_prod]
  simp

/-- A relation between `(x, y) ↦ φ x y` and `ψ` that holds in law for each factor of a product
measure holds in law for the product, coordinate by coordinate. -/
theorem map_prod_pi_pi_eq_map_pi {P E : Type*} [Fintype P] {mE : MeasurableSpace E}
    (ν : P → Measure E) [∀ p, IsProbabilityMeasure (ν p)] {φ : E → E → E}
    (hφ : Measurable (Function.uncurry φ)) {ψ : E → E} (hψ : Measurable ψ)
    (h : ∀ p, ((ν p).prod (ν p)).map (fun q ↦ φ q.1 q.2) = (ν p).map ψ) :
    ((Measure.pi ν).prod (Measure.pi ν)).map (fun q p ↦ φ (q.1 p) (q.2 p)) =
      (Measure.pi ν).map fun g p ↦ ψ (g p) := by
  have hpi : iIndepFun (fun (p : P) (g : P → E) ↦ g p) (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hind : iIndepFun (fun (p : P) (q : (P → E) × (P → E)) ↦ φ (q.1 p) (q.2 p))
      ((Measure.pi ν).prod (Measure.pi ν)) :=
    hpi.prod_map₂ hpi (fun p ↦ measurable_pi_apply p) (fun p ↦ measurable_pi_apply p)
      (φ := fun _ ↦ φ) fun _ ↦ hφ
  have hf : ∀ p, Measurable fun q : (P → E) × (P → E) ↦ φ (q.1 p) (q.2 p) := by
    intro p
    have hg : Measurable fun q : (P → E) × (P → E) ↦ (q.1 p, q.2 p) :=
      ((measurable_pi_apply p).comp measurable_fst).prodMk
        ((measurable_pi_apply p).comp measurable_snd)
    exact hφ.comp hg
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun p ↦ (hf p).aemeasurable).1 hind,
    Measure.pi_map_pi fun p ↦ hψ.aemeasurable]
  congr 1
  funext p
  have hcomp : (fun q : (P → E) × (P → E) ↦ φ (q.1 p) (q.2 p)) =
      (fun r : E × E ↦ φ r.1 r.2) ∘ Prod.map (fun g : P → E ↦ g p) (fun g : P → E ↦ g p) := rfl
  have hφ' : Measurable fun r : E × E ↦ φ r.1 r.2 := hφ
  rw [hcomp, ← Measure.map_map hφ' ((measurable_pi_apply p).prodMap (measurable_pi_apply p)),
    ← Measure.map_prod_map _ _ (measurable_pi_apply p) (measurable_pi_apply p),
    (measurePreserving_eval ν p).map_eq]
  exact h p


open scoped ComplexConjugate in
/-- `Matrix.hermitianOfUpper` is linear over the real numbers. -/
theorem _root_.Matrix.hermitianOfUpper_ofReal_mul_add {n : Type*} [LinearOrder n] {𝕜 : Type*}
    [RCLike 𝕜] (a b : ℝ) (g g' : {p : n × n // p.1 ≤ p.2} → 𝕜) :
    Matrix.hermitianOfUpper (fun p ↦ (a : 𝕜) * g p + (b : 𝕜) * g' p) =
      (a : 𝕜) • Matrix.hermitianOfUpper g + (b : 𝕜) • Matrix.hermitianOfUpper g' := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [Matrix.hermitianOfUpper_apply_of_lt _ h, RCLike.real_smul_eq_coe_mul]
  · simp [Matrix.hermitianOfUpper_apply_self]
  · simp [Matrix.hermitianOfUpper_apply_of_gt _ h, RCLike.real_smul_eq_coe_mul]

section Stable

variable {n : Type*} [Fintype n] [LinearOrder n] {𝕜 : Type*} [RCLike 𝕜]
  {ν : {p : n × n // p.1 ≤ p.2} → Measure 𝕜}

/-- A Hermitian ensemble whose entries satisfy `a x + b y ∼ c x` in law, for independent copies,
satisfies it as a matrix. -/
theorem hermitianEnsemble_prod_map_smul_add_smul [∀ p, IsProbabilityMeasure (ν p)] {a b c : ℝ}
    (h : ∀ p, ((ν p).prod (ν p)).map (fun q ↦ (a : 𝕜) * q.1 + (b : 𝕜) * q.2) =
      (ν p).map fun x ↦ (c : 𝕜) * x) :
    ((hermitianEnsemble ν).prod (hermitianEnsemble ν)).map
        (fun q ↦ (a : 𝕜) • q.1 + (b : 𝕜) • q.2) =
      (hermitianEnsemble ν).map fun A ↦ (c : 𝕜) • A := by
  have hH := Matrix.measurable_hermitianOfUpper (n := n) (𝕜 := 𝕜)
  have hΦ := measurable_smul_fst_add_smul_snd (n := n) (a : 𝕜) (b : 𝕜)
  have hsmul : Measurable fun A : Matrix n n 𝕜 ↦ (c : 𝕜) • A :=
    Measurable.of_eval_matrix _ fun i j ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact Matrix.measurable_apply.const_mul _
  have hcomb : Measurable fun (q : ({p : n × n // p.1 ≤ p.2} → 𝕜) ×
      ({p : n × n // p.1 ≤ p.2} → 𝕜)) p ↦ (a : 𝕜) * q.1 p + (b : 𝕜) * q.2 p :=
    measurable_pi_iff.2 fun p ↦ by fun_prop
  have hscale : Measurable fun (g : {p : n × n // p.1 ≤ p.2} → 𝕜) p ↦ (c : 𝕜) * g p :=
    measurable_pi_iff.2 fun p ↦ by fun_prop
  have h1 : (fun q : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ (a : 𝕜) • q.1 + (b : 𝕜) • q.2) ∘
      Prod.map Matrix.hermitianOfUpper Matrix.hermitianOfUpper =
      Matrix.hermitianOfUpper ∘ fun (q : ({p : n × n // p.1 ≤ p.2} → 𝕜) ×
        ({p : n × n // p.1 ≤ p.2} → 𝕜)) p ↦ (a : 𝕜) * q.1 p + (b : 𝕜) * q.2 p := by
    funext q
    simp [Matrix.hermitianOfUpper_ofReal_mul_add]
  have h2 : (fun A : Matrix n n 𝕜 ↦ (c : 𝕜) • A) ∘ Matrix.hermitianOfUpper =
      Matrix.hermitianOfUpper ∘ fun (g : {p : n × n // p.1 ≤ p.2} → 𝕜) p ↦ (c : 𝕜) * g p := by
    funext g
    have := Matrix.hermitianOfUpper_ofReal_mul_add c 0 g g
    simpa using this.symm
  unfold hermitianEnsemble
  rw [Measure.map_prod_map _ _ hH hH, Measure.map_map hΦ (hH.prodMap hH),
    Measure.map_map hsmul hH, h1, h2, ← Measure.map_map hH hcomb, ← Measure.map_map hH hscale,
    map_prod_pi_pi_eq_map_pi ν (φ := fun x y ↦ (a : 𝕜) * x + (b : 𝕜) * y) (by fun_prop)
      (ψ := fun x ↦ (c : 𝕜) * x) (by fun_prop) h]

end Stable

/-- Stability of a centred Gaussian measure on `ℝ` or `ℂ`, with the scalars written in the field. -/
theorem IsGaussian.map_ofReal_mul_add_prod {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {ν : Measure 𝕜} [IsGaussian ν] (hν : ν[id] = 0) (a b : ℝ) :
    (ν.prod ν).map (fun q ↦ (a : 𝕜) * q.1 + (b : 𝕜) * q.2) =
      ν.map fun x ↦ ((√(a ^ 2 + b ^ 2) : ℝ) : 𝕜) * x := by
  have h := IsGaussian.map_smul_add_smul_prod hν a b
  simpa only [RCLike.real_smul_eq_coe_mul] using h


section Flow

variable {n : Type*} {𝕜 : Type*} [RCLike 𝕜] {γ : Measure (Matrix n n 𝕜)}

/-- Multiplication of a matrix by a scalar is measurable. -/
theorem measurable_const_smul_matrix (c : 𝕜) : Measurable fun A : Matrix n n 𝕜 ↦ c • A :=
  Measurable.of_eval_matrix _ fun i j ↦ by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact Matrix.measurable_apply.const_mul _

/-- A law that is stable, `a G + b G' ∼ √(a ^ 2 + b ^ 2) G` for independent copies, is invariant
under its own flow. -/
theorem gaussianDivisible_self_of_stable [IsProbabilityMeasure γ]
    (hstab : ∀ a b : ℝ, (γ.prod γ).map (fun q ↦ (a : 𝕜) • q.1 + (b : 𝕜) • q.2) =
      γ.map fun A ↦ ((√(a ^ 2 + b ^ 2) : ℝ) : 𝕜) • A) {t : ℝ} (ht : 0 ≤ t) :
    gaussianDivisible γ t γ = γ := by
  have hc : √(Real.exp (-t / 2) ^ 2 + √(1 - Real.exp (-t)) ^ 2) = 1 := by
    have h2 : Real.exp (-t / 2) ^ 2 = Real.exp (-t) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [Real.sq_sqrt (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))), h2]
    simp
  rw [gaussianDivisible, hstab, hc]
  simp

/-- The flow towards a stable law is a semigroup. -/
theorem gaussianDivisible_gaussianDivisible_of_stable [IsProbabilityMeasure γ]
    (hstab : ∀ a b : ℝ, (γ.prod γ).map (fun q ↦ (a : 𝕜) • q.1 + (b : 𝕜) • q.2) =
      γ.map fun A ↦ ((√(a ^ 2 + b ^ 2) : ℝ) : 𝕜) • A)
    (μ : Measure (Matrix n n 𝕜)) [IsProbabilityMeasure μ] {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    gaussianDivisible γ s (gaussianDivisible γ t μ) = gaussianDivisible γ (s + t) μ := by
  set αs : ℝ := Real.exp (-s / 2) with hαs
  set βs : ℝ := √(1 - Real.exp (-s)) with hβs
  set αt : ℝ := Real.exp (-t / 2) with hαt
  set βt : ℝ := √(1 - Real.exp (-t)) with hβt
  have hα : αs * αt = Real.exp (-(s + t) / 2) := by
    rw [hαs, hαt, ← Real.exp_add]
    congr 1
    ring
  have hβ : √((αs * βt) ^ 2 + βs ^ 2) = √(1 - Real.exp (-(s + t))) := by
    congr 1
    have h1 : αs ^ 2 = Real.exp (-s) := by
      rw [hαs, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [mul_pow, h1, hβt, hβs, Real.sq_sqrt (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))),
      Real.sq_sqrt (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))), neg_add, Real.exp_add]
    ring
  have hΦt := measurable_smul_fst_add_smul_snd (n := n) (αt : 𝕜) (βt : 𝕜)
  have hΦs := measurable_smul_fst_add_smul_snd (n := n) (αs : 𝕜) (βs : 𝕜)
  have hK := measurable_smul_fst_add_smul_snd (n := n) ((αs * βt : ℝ) : 𝕜) (βs : 𝕜)
  have hΨ := measurable_smul_fst_add_smul_snd (n := n) ((αs * αt : ℝ) : 𝕜) (1 : 𝕜)
  have hc := measurable_const_smul_matrix (n := n) ((√((αs * βt) ^ 2 + βs ^ 2) : ℝ) : 𝕜)
  -- the left side as the image of a product of three laws
  have e1 := Measure.map_prod_map (μ.prod γ) γ hΦt measurable_id
  rw [Measure.map_id] at e1
  have e2 : (fun q : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ (αs : 𝕜) • q.1 + (βs : 𝕜) • q.2) ∘
      Prod.map (fun q : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ (αt : 𝕜) • q.1 + (βt : 𝕜) • q.2) id =
      ((fun q : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ ((αs * αt : ℝ) : 𝕜) • q.1 + (1 : 𝕜) • q.2) ∘
        Prod.map id
          (fun q : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ ((αs * βt : ℝ) : 𝕜) • q.1 + (βs : 𝕜) • q.2)) ∘
        MeasurableEquiv.prodAssoc := by
    funext ⟨⟨A, G⟩, G'⟩
    change (αs : 𝕜) • ((αt : 𝕜) • A + (βt : 𝕜) • G) + (βs : 𝕜) • G' =
      ((αs * αt : ℝ) : 𝕜) • A + (1 : 𝕜) • (((αs * βt : ℝ) : 𝕜) • G + (βs : 𝕜) • G')
    rw [smul_add, smul_smul, smul_smul, one_smul, RCLike.ofReal_mul, RCLike.ofReal_mul,
      add_assoc]
  have e3 := Measure.map_prod_map μ (γ.prod γ) measurable_id hK
  rw [Measure.map_id] at e3
  have e4 := Measure.map_prod_map μ γ measurable_id hc
  rw [Measure.map_id] at e4
  have e5 : (fun q : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ ((αs * αt : ℝ) : 𝕜) • q.1 + (1 : 𝕜) • q.2) ∘
      Prod.map id (fun A : Matrix n n 𝕜 ↦ ((√((αs * βt) ^ 2 + βs ^ 2) : ℝ) : 𝕜) • A) =
      fun q : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ ((Real.exp (-(s + t) / 2) : ℝ) : 𝕜) • q.1 +
        ((√(1 - Real.exp (-(s + t))) : ℝ) : 𝕜) • q.2 := by
    funext ⟨A, G⟩
    simp only [Function.comp_apply, Prod.map_apply, id_eq, one_smul]
    rw [hα, hβ]
  unfold gaussianDivisible
  rw [e1, Measure.map_map hΦs (hΦt.prodMap measurable_id), e2,
    ← Measure.map_map (hΨ.comp (measurable_id.prodMap hK)) MeasurableEquiv.prodAssoc.measurable,
    Measure.prodAssoc_prod, ← Measure.map_map hΨ (measurable_id.prodMap hK), ← e3, hstab, e4,
    Measure.map_map hΨ (measurable_id.prodMap hc), e5]

end Flow

/-! ### The Gaussian ensembles -/

section Gaussian

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- The flow of a complex Hermitian generalized Wigner matrix towards the GUE is a generalized
Wigner matrix with the same constants. Erdős–Yau, proof of Corollary 12.5. -/
theorem IsGeneralizedWigner.gaussianDivisible_gaussianUnitaryEnsemble [Nonempty n] {c C : ℝ}
    {μ : Measure (Matrix n n ℂ)} (hμ : IsGeneralizedWigner c C μ) {t : ℝ} (ht : 0 ≤ t) :
    IsGeneralizedWigner c C (gaussianDivisible (gaussianUnitaryEnsemble n) t μ) := by
  obtain ⟨hc, hC⟩ := hμ.le_one_and_one_le
  obtain ⟨S, hS, hsum, hb⟩ := hμ
  have he0 : 0 < Real.exp (-t) := Real.exp_pos _
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine ⟨_, hS.gaussianDivisible hasVarianceProfile_gaussianUnitaryEnsemble ht, fun i ↦ ?_,
    fun i j ↦ ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
      Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
    constructor <;> nlinarith [(hb i j).1, (hb i j).2]

/-- The standard complex Gaussian is a Gaussian measure on `ℂ`: it is the convolution of the laws
of `x` and of `y * I` for `x`, `y` real Gaussian. -/
instance isGaussian_stdComplexGaussian : IsGaussian stdComplexGaussian := by
  have h : stdComplexGaussian =
      ((gaussianReal 0 2⁻¹).map Complex.ofRealCLM) ∗
        ((gaussianReal 0 2⁻¹).map (Complex.I • Complex.ofRealCLM)) := by
    rw [Measure.conv, Measure.map_prod_map _ _ Complex.ofRealCLM.continuous.measurable
      (Complex.I • Complex.ofRealCLM).continuous.measurable,
      Measure.map_map measurable_add
        (Complex.ofRealCLM.continuous.measurable.prodMap
          (Complex.I • Complex.ofRealCLM).continuous.measurable), stdComplexGaussian]
    congr 1
    funext p
    simp [mul_comm]
  rw [h]
  infer_instance

/-- The law of a real Gaussian variable seen in `ℂ` is a Gaussian measure on `ℂ`. -/
instance isGaussian_map_ofReal_gaussianReal (v : NNReal) :
    IsGaussian ((gaussianReal 0 v).map Complex.ofReal) :=
  inferInstanceAs (IsGaussian ((gaussianReal 0 v).map Complex.ofRealCLM))

/-- **The GOE is stable**: for independent `G`, `G'` with the law of the GOE, `a G + b G'` has
the law of `√(a ^ 2 + b ^ 2) G`. -/
theorem gaussianOrthogonalEnsemble_prod_map_smul_add_smul (a b : ℝ) :
    ((gaussianOrthogonalEnsemble n).prod (gaussianOrthogonalEnsemble n)).map
        (fun q ↦ ((a : ℝ) : ℝ) • q.1 + ((b : ℝ) : ℝ) • q.2) =
      (gaussianOrthogonalEnsemble n).map fun A ↦ √(a ^ 2 + b ^ 2) • A :=
  hermitianEnsemble_prod_map_smul_add_smul (𝕜 := ℝ) fun _ ↦
    IsGaussian.map_ofReal_mul_add_prod (𝕜 := ℝ) (by simp) a b

/-- **The GUE is stable**: for independent `G`, `G'` with the law of the GUE, `a G + b G'` has
the law of `√(a ^ 2 + b ^ 2) G`. -/
theorem gaussianUnitaryEnsemble_prod_map_smul_add_smul (a b : ℝ) :
    ((gaussianUnitaryEnsemble n).prod (gaussianUnitaryEnsemble n)).map
        (fun q ↦ (a : ℂ) • q.1 + (b : ℂ) • q.2) =
      (gaussianUnitaryEnsemble n).map fun A ↦ ((√(a ^ 2 + b ^ 2) : ℝ) : ℂ) • A := by
  refine hermitianEnsemble_prod_map_smul_add_smul (𝕜 := ℂ) fun p ↦ ?_
  split_ifs
  · have : IsGaussian ((gaussianReal 0 1).map (RCLike.ofReal : ℝ → ℂ)) :=
      isGaussian_map_ofReal_gaussianReal 1
    exact IsGaussian.map_ofReal_mul_add_prod (𝕜 := ℂ)
      (integral_id_map_ofReal_gaussianReal (𝕜 := ℂ) 1) a b
  · exact IsGaussian.map_ofReal_mul_add_prod (𝕜 := ℂ) integral_id_stdComplexGaussian a b

/-- **The GOE is invariant under its flow.** -/
theorem gaussianDivisible_gaussianOrthogonalEnsemble_self {t : ℝ} (ht : 0 ≤ t) :
    gaussianDivisible (gaussianOrthogonalEnsemble n) t (gaussianOrthogonalEnsemble n) =
      gaussianOrthogonalEnsemble n :=
  gaussianDivisible_self_of_stable gaussianOrthogonalEnsemble_prod_map_smul_add_smul ht

/-- **The GUE is invariant under its flow.** -/
theorem gaussianDivisible_gaussianUnitaryEnsemble_self {t : ℝ} (ht : 0 ≤ t) :
    gaussianDivisible (gaussianUnitaryEnsemble n) t (gaussianUnitaryEnsemble n) =
      gaussianUnitaryEnsemble n :=
  gaussianDivisible_self_of_stable gaussianUnitaryEnsemble_prod_map_smul_add_smul ht

/-- **The flow towards the GOE is a semigroup**: running it for time `t` and then for time `s` is
running it for time `s + t`. -/
theorem gaussianDivisible_gaussianDivisible_gaussianOrthogonalEnsemble
    (μ : Measure (Matrix n n ℝ)) [IsProbabilityMeasure μ] {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    gaussianDivisible (gaussianOrthogonalEnsemble n) s
      (gaussianDivisible (gaussianOrthogonalEnsemble n) t μ) =
      gaussianDivisible (gaussianOrthogonalEnsemble n) (s + t) μ :=
  gaussianDivisible_gaussianDivisible_of_stable
    gaussianOrthogonalEnsemble_prod_map_smul_add_smul μ hs ht

/-- **The flow towards the GUE is a semigroup**: running it for time `t` and then for time `s` is
running it for time `s + t`. -/
theorem gaussianDivisible_gaussianDivisible_gaussianUnitaryEnsemble
    (μ : Measure (Matrix n n ℂ)) [IsProbabilityMeasure μ] {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    gaussianDivisible (gaussianUnitaryEnsemble n) s
      (gaussianDivisible (gaussianUnitaryEnsemble n) t μ) =
      gaussianDivisible (gaussianUnitaryEnsemble n) (s + t) μ :=
  gaussianDivisible_gaussianDivisible_of_stable
    gaussianUnitaryEnsemble_prod_map_smul_add_smul μ hs ht

end Gaussian

end ProbabilityTheory
