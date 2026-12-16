/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Stochastic domination

Stochastic domination is the notion of "bounded with high probability, up to a factor `N ^ ε`" in
which local laws are stated. A family `X` of random variables is stochastically dominated by a
family `Y`, written `X ≺ Y` in the literature, if for all `ε > 0` and `D > 0`

`ℙ (X > N ^ ε * Y) ≤ N ^ (-D)`

for all large `N`, uniformly in whatever parameters the families depend on.

## Main definitions

* `ProbabilityTheory.StochasticallyDominated P X Y`: the family `X` is stochastically dominated
  by the family `Y`.

## Main statements

* `ProbabilityTheory.StochasticallyDominated.of_le`: a pointwise bound is a stochastic one.
* `ProbabilityTheory.StochasticallyDominated.trans`,
  `ProbabilityTheory.StochasticallyDominated.add`, `ProbabilityTheory.StochasticallyDominated.mul`:
  the relation is transitive and compatible with sums and products.

## Conventions

The index `N` is a natural number. The probability space `(Ω N, P N)` and the parameter set `U N`
are both allowed to depend on `N`: in a local law the probability space is the space of matrices
of size `N` with its law, and the parameter is a point of a spectral domain that grows with `N`
together with a pair of indices in `Fin N`.

Uniformity in the parameter is built in: the threshold beyond which the bound holds does not
depend on `u : U N`. The probability is an outer measure, so no measurability is assumed. The
measures `P N` are arbitrary; see the docstring of the definition for what it says when they are
not probability measures.

The families are real-valued and are not assumed nonnegative in the definition. The lemmas that
need a sign say so.

## References

* Erdős, Yau, *A dynamical approach to random matrix theory*, Definition 6.4 and
  Proposition 6.5.
-/

@[expose] public section

open MeasureTheory Filter

namespace ProbabilityTheory

variable {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}
  {U : ℕ → Type*} {X Y Z X' Y' : ∀ N, U N → Ω N → ℝ}

/-- **Stochastic domination**, `X ≺ Y`: for all `ε > 0` and `D > 0`, for all large `N` and all
values `u` of the parameter, `ℙ (X N u > N ^ ε * Y N u) ≤ N ^ (-D)`.
Erdős–Yau, Definition 6.4.

The definition is one-sided and is meant for `X ≥ 0` and `Y ≥ 0`, as in the book. For a signed
quantity apply it to the absolute value: `X N = -N ^ 2` is dominated by `1` in this sense, and
`X = Y = -1` is not dominated by itself.

The measures `P N` are not asked to be probability measures. The definition bounds the mass of
the set where `X > N ^ ε * Y`, and says that `X ≤ N ^ ε * Y` with probability at least
`1 - N ^ (-D)` only when `P N` is a probability measure: for `P N` of total mass `exp (-N)`
every `X` is dominated by every `Y`. The algebra of this file holds for all measures. The
predicates on random matrices built on this definition (`HasEntrywiseLocalLaw`, `HasRigidity`
and the others) ask for probability measures themselves. -/
def StochasticallyDominated (P : ∀ N, Measure (Ω N)) (X Y : ∀ N, U N → Ω N → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∀ᶠ N : ℕ in atTop, ∀ u : U N,
    P N {ω | (N : ℝ) ^ ε * Y N u ω < X N u ω} ≤ ENNReal.ofReal ((N : ℝ) ^ (-D))

namespace StochasticallyDominated

/-- A pointwise bound by a nonnegative family is a stochastic bound. -/
theorem of_le (hY : ∀ N u ω, 0 ≤ Y N u ω) (h : ∀ N u ω, X N u ω ≤ Y N u ω) :
    StochasticallyDominated P X Y := by
  intro ε hε D _
  filter_upwards [eventually_ge_atTop 1] with N hN u
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hempty : {ω | (N : ℝ) ^ ε * Y N u ω < X N u ω} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    calc X N u ω ≤ 1 * Y N u ω := by rw [one_mul]; exact h N u ω
      _ ≤ (N : ℝ) ^ ε * Y N u ω :=
        mul_le_mul_of_nonneg_right (Real.one_le_rpow hN' hε.le) (hY N u ω)
  simp [hempty]

/-- The union bound behind the algebra of stochastic domination: if the event that `X` exceeds
`N ^ ε * Y` is contained in the union of the corresponding events for two dominated pairs, at an
exponent `δ ε > 0`, then `X` is dominated by `Y`. -/
theorem of_subset_union {X₁ Y₁ X₂ Y₂ : ∀ N, U N → Ω N → ℝ}
    (h₁ : StochasticallyDominated P X₁ Y₁) (h₂ : StochasticallyDominated P X₂ Y₂) (δ : ℝ → ℝ)
    (hδ : ∀ ε, 0 < ε → 0 < δ ε)
    (hsub : ∀ ε, 0 < ε → ∀ N : ℕ, 2 ≤ N → ∀ u : U N,
      {ω | (N : ℝ) ^ ε * Y N u ω < X N u ω} ⊆
        {ω | (N : ℝ) ^ δ ε * Y₁ N u ω < X₁ N u ω} ∪ {ω | (N : ℝ) ^ δ ε * Y₂ N u ω < X₂ N u ω}) :
    StochasticallyDominated P X Y := by
  intro ε hε D hD
  filter_upwards [h₁ (δ ε) (hδ ε hε) (D + 1) (by positivity),
    h₂ (δ ε) (hδ ε hε) (D + 1) (by positivity), eventually_ge_atTop 2] with N h1 h2 hN u
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hbound : 2 * (N : ℝ) ^ (-(D + 1)) ≤ (N : ℝ) ^ (-D) := by
    have : (N : ℝ) ^ (-(D + 1)) = (N : ℝ) ^ (-D) * (N : ℝ)⁻¹ := by
      rw [neg_add, Real.rpow_add hNpos, Real.rpow_neg_one]
    rw [this]
    have hD' : 0 < (N : ℝ) ^ (-D) := Real.rpow_pos_of_pos hNpos _
    have hinv : (N : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hN'
    nlinarith
  calc P N {ω | (N : ℝ) ^ ε * Y N u ω < X N u ω}
      ≤ P N {ω | (N : ℝ) ^ δ ε * Y₁ N u ω < X₁ N u ω} +
          P N {ω | (N : ℝ) ^ δ ε * Y₂ N u ω < X₂ N u ω} :=
        (measure_mono (hsub ε hε N hN u)).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal ((N : ℝ) ^ (-(D + 1))) + ENNReal.ofReal ((N : ℝ) ^ (-(D + 1))) :=
        add_le_add (h1 u) (h2 u)
    _ = ENNReal.ofReal (2 * (N : ℝ) ^ (-(D + 1))) := by
        rw [← ENNReal.ofReal_add (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hNpos.le _),
          two_mul]
    _ ≤ ENNReal.ofReal ((N : ℝ) ^ (-D)) := ENNReal.ofReal_le_ofReal hbound

/-- Stochastic domination is transitive. -/
theorem trans (hXY : StochasticallyDominated P X Y) (hYZ : StochasticallyDominated P Y Z) :
    StochasticallyDominated P X Z := by
  refine of_subset_union hXY hYZ (fun ε ↦ ε / 2) (fun ε hε ↦ half_pos hε) fun ε _ N hN u ω hω ↦ ?_
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon
  have hpow : (N : ℝ) ^ ε = (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add hNpos, add_halves]
  have h3 : X N u ω ≤ (N : ℝ) ^ ε * Z N u ω := by
    calc X N u ω ≤ (N : ℝ) ^ (ε / 2) * Y N u ω := hcon.1
      _ ≤ (N : ℝ) ^ (ε / 2) * ((N : ℝ) ^ (ε / 2) * Z N u ω) :=
        mul_le_mul_of_nonneg_left hcon.2 (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ ε * Z N u ω := by rw [hpow, mul_assoc]
  exact absurd hω (not_lt.2 h3)

/-- Stochastic domination is compatible with sums. -/
theorem add (h : StochasticallyDominated P X Y) (h' : StochasticallyDominated P X' Y') :
    StochasticallyDominated P (fun N u ω ↦ X N u ω + X' N u ω)
      (fun N u ω ↦ Y N u ω + Y' N u ω) := by
  refine of_subset_union h h' (fun ε ↦ ε) (fun ε hε ↦ hε) fun ε _ N _ u ω hω ↦ ?_
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon
  simp only [Set.mem_ofPred_eq] at hω
  linarith [hcon.1, hcon.2]

/-- Stochastic domination is compatible with products of nonnegative families. -/
theorem mul (h : StochasticallyDominated P X Y) (h' : StochasticallyDominated P X' Y')
    (hX : ∀ N u ω, 0 ≤ X N u ω) (hX' : ∀ N u ω, 0 ≤ X' N u ω) :
    StochasticallyDominated P (fun N u ω ↦ X N u ω * X' N u ω)
      (fun N u ω ↦ Y N u ω * Y' N u ω) := by
  refine of_subset_union h h' (fun ε ↦ ε / 2) (fun ε hε ↦ half_pos hε) fun ε _ N hN u ω hω ↦ ?_
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon
  have hpow : (N : ℝ) ^ ε = (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add hNpos, add_halves]
  have h3 : X N u ω * X' N u ω ≤ (N : ℝ) ^ ε * (Y N u ω * Y' N u ω) := by
    calc X N u ω * X' N u ω
        ≤ ((N : ℝ) ^ (ε / 2) * Y N u ω) * ((N : ℝ) ^ (ε / 2) * Y' N u ω) :=
          mul_le_mul hcon.1 hcon.2 (hX' N u ω) ((hX N u ω).trans hcon.1)
      _ = (N : ℝ) ^ ε * (Y N u ω * Y' N u ω) := by rw [hpow]; ring
  exact absurd hω (not_lt.2 h3)

/-- A family dominated uniformly in the parameter is dominated along any choice of parameters. -/
theorem comp {V : ℕ → Type*} (h : StochasticallyDominated P X Y) (g : ∀ N, V N → U N) :
    StochasticallyDominated P (fun N v ↦ X N (g N v)) (fun N v ↦ Y N (g N v)) :=
  fun ε hε D hD ↦ (h ε hε D hD).mono fun _ hN _ ↦ hN _

/-- **The union bound over polynomially many parameters.** If `X ≺ Y` uniformly in a parameter
ranging over a finite set of at most `N ^ k` elements, then with high probability the bound
`X ≤ N ^ ε * Y` holds for all values of the parameter at once. -/
theorem measure_exists_lt_le {V : ℕ → Type*} [∀ N, Fintype (V N)] {X Y : ∀ N, V N → Ω N → ℝ}
    (h : StochasticallyDominated P X Y) {k : ℕ}
    (hcard : ∀ᶠ N : ℕ in atTop, Fintype.card (V N) ≤ N ^ k) {ε : ℝ} (hε : 0 < ε) {D : ℝ}
    (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop, P N {ω | ∃ v : V N, (N : ℝ) ^ ε * Y N v ω < X N v ω} ≤
      ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
  filter_upwards [h ε hε (D + k) (by positivity), hcard, eventually_gt_atTop 0] with N hN hc hpos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hpos
  have hset : {ω | ∃ v : V N, (N : ℝ) ^ ε * Y N v ω < X N v ω} =
      ⋃ v : V N, {ω | (N : ℝ) ^ ε * Y N v ω < X N v ω} := by
    ext ω
    simp
  have hcast : ((Fintype.card (V N) : ℕ) : ENNReal) ≤ ENNReal.ofReal ((N : ℝ) ^ k) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hc)
  rw [hset]
  calc P N (⋃ v : V N, {ω | (N : ℝ) ^ ε * Y N v ω < X N v ω})
      ≤ ∑ v : V N, P N {ω | (N : ℝ) ^ ε * Y N v ω < X N v ω} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _v : V N, ENNReal.ofReal ((N : ℝ) ^ (-(D + k))) := Finset.sum_le_sum fun v _ ↦ hN v
    _ = (Fintype.card (V N) : ENNReal) * ENNReal.ofReal ((N : ℝ) ^ (-(D + k))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal ((N : ℝ) ^ k) * ENNReal.ofReal ((N : ℝ) ^ (-(D + k))) := by gcongr
    _ = ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_add hNpos]
        congr 2
        ring

end StochasticallyDominated

end ProbabilityTheory
