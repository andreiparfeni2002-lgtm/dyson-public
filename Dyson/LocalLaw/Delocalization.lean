/-
Copyright (c) 2026 Andrei Parfeni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrei Parfeni, Claude
-/
module

public import Dyson.LocalLaw.Semicircle

/-!
# Delocalization of eigenvectors

The eigenvectors of a Wigner matrix are delocalized: with high probability every unit eigenvector
`u` of `A / √N` has `|u j| ^ 2 ≤ N ^ (-1 + ε)` for all `j`, so that its mass is spread over
essentially all the coordinates. This file derives delocalization from the entrywise local
semicircle law. The derivation is proved; the local law itself is not.

## Main definitions

* `ProbabilityTheory.localizedSet N ε s`: the matrices `A` of size `N` for which `A / √N` has a
  unit eigenvector, with eigenvalue in `s`, one of whose entries exceeds `N ^ (-1 + ε)` in square
  modulus.
* `ProbabilityTheory.IsDelocalizedOn μ s`: for all `ε` and `D`, the laws `μ N` give probability
  at most `N ^ (-D)` to `localizedSet N ε s`, for large `N`.
* `ProbabilityTheory.HasSpectralBound μ K`: with high probability, `A / √N` has no eigenvalue
  larger than `K` in absolute value.

## Main results

* `ProbabilityTheory.isDelocalizedOn_Icc_of_hasEntrywiseLocalLaw`: **the entrywise local law
  implies delocalization** of the eigenvectors with eigenvalue in any bounded interval. Proved.
* `ProbabilityTheory.IsDelocalizedOn.of_hasSpectralBound`: with a bound on the spectrum, all the
  eigenvectors are delocalized. Proved.
* `ProbabilityTheory.hasSpectralBound_of_isSubexponentialWigner`: Wigner matrices with
  subexponential tails have spectrum in `[-2 - ε, 2 + ε]` with high probability. Stated.
* `ProbabilityTheory.isDelocalizedOn_univ_of_isSubexponentialWigner`: the eigenvectors of Wigner
  matrices with subexponential tails are delocalized. Proved from the statements above and the
  local law.

## The proof

For a unit eigenvector `u` of a Hermitian matrix with eigenvalue `x`, and `z = E + i η`,

`|u j| ^ 2 ≤ |x - z| ^ 2 * im (G j j (z)) / η`

(`Matrix.IsHermitian.normSq_apply_le_of_mulVec_eq`, a consequence of the Ward identity). Take
`η = N ^ (-1 + τ)` and `E` within `η` of `x`: then `|x - z| ^ 2 ≤ 2 η ^ 2`, and the local law
bounds `im (G j j (z))` by a small power of `N`, so `|u j| ^ 2 ≤ N ^ (-1 + ε)`.

The eigenvalue `x` is random, and the local law is a statement about each fixed `z`. So `E` is
taken on a grid of mesh `η`, which has at most `N ^ 2` points, and the local law is applied at
all the grid points and all `j` at once by a union bound
(`ProbabilityTheory.StochasticallyDominated.measure_exists_lt_le`).

Bourgade's chapter draft (Lemma 6.2) takes `z = x + i η` directly and chooses `η` depending on
`x`. The grid replaces that step, which needs the local law uniformly in `z`.

## Conventions

An eigenvector is any `u` with `(A / √N) *ᵥ u = x • u` and `∑ k, |u k| ^ 2 = 1`, for a real `x`.
The statement covers every unit vector of every eigenspace, with no choice of a basis of
eigenvectors.

The bound on the spectrum is stated through eigenvalues: no eigenvalue exceeds `K` in absolute
value. For a Hermitian matrix this says that its operator norm is at most `K`.

## Unproved statements

The following are stated here and their proofs are `sorry`:
* `ProbabilityTheory.hasSpectralBound_of_isSubexponentialWigner`

## References

* Bourgade, *The local semicircle law* (January 2026), Lemmas 6.1 and 6.2.
* Benaych-Georges, Knowles, arXiv:1601.04055, Proposition 9.1 and Theorem 2.10.
-/

@[expose] public section

open MeasureTheory Filter Matrix

namespace ProbabilityTheory

/-! ### Definitions -/

/-- The set of matrices `A` of size `N` such that `A / √N` has a unit eigenvector `u`, with
eigenvalue in `s`, and an index `j` with `|u j| ^ 2 > N ^ (-1 + ε)`. The eigenvalue is real,
since `s` is a set of real numbers; `IsDelocalizedOn` asks for Hermitian matrices, for which
every eigenvalue is. -/
def localizedSet (N : ℕ) (ε : ℝ) (s : Set ℝ) : Set (Matrix (Fin N) (Fin N) ℂ) :=
  {A | ∃ (x : ℝ) (u : Fin N → ℂ), x ∈ s ∧
    ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A) *ᵥ u = (x : ℂ) • u ∧ ∑ k, ‖u k‖ ^ 2 = 1 ∧
    ∃ j, (N : ℝ) ^ (-1 + ε) < ‖u j‖ ^ 2}

/-- **Delocalization of the eigenvectors with eigenvalue in `s`**: the laws are probability
measures, the matrices are Hermitian almost surely and, for all `ε > 0` and `D > 0`, for large
`N`, with probability at least `1 - N ^ (-D)` every unit eigenvector `u` of `A / √N` with
eigenvalue in `s` satisfies `|u j| ^ 2 ≤ N ^ (-1 + ε)` for all `j`.

Hermitian matrices are part of the definition: `s` is a set of real numbers, and for a matrix
that is not Hermitian the eigenvectors with an eigenvalue that is not real would not be tested.
Probability measures are part of the definition too: the last clause bounds the mass of a set of
matrices, which is a probability only then, and measures of total mass `exp (-N)` would satisfy
it whatever they are carried by. -/
def IsDelocalizedOn (μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℂ)) (s : Set ℝ) : Prop :=
  (∀ N, IsProbabilityMeasure (μ N)) ∧ (∀ N, ∀ᵐ A ∂μ N, A.IsHermitian) ∧
    ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∀ᶠ N : ℕ in atTop,
      μ N (localizedSet N ε s) ≤ ENNReal.ofReal ((N : ℝ) ^ (-D))

/-- **A bound on the spectrum**: the laws are probability measures and, for all `D > 0`, for
large `N`, with probability at least `1 - N ^ (-D)` the matrix `A / √N` has no eigenvalue larger
than `K` in absolute value.

The eigenvalues are complex numbers, so this is a bound on the spectral radius of any matrix,
Hermitian or not. Probability measures are part of the definition, for the reason given at
`IsDelocalizedOn`. -/
def HasSpectralBound (μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℂ)) (K : ℝ) : Prop :=
  (∀ N, IsProbabilityMeasure (μ N)) ∧ ∀ D : ℝ, 0 < D → ∀ᶠ N : ℕ in atTop,
    μ N {A | ∃ (x : ℂ) (u : Fin N → ℂ), u ≠ 0 ∧
      ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A) *ᵥ u = x • u ∧ K < ‖x‖} ≤
      ENNReal.ofReal ((N : ℝ) ^ (-D))

theorem localizedSet_mono (N : ℕ) (ε : ℝ) {s t : Set ℝ} (h : s ⊆ t) :
    localizedSet N ε s ⊆ localizedSet N ε t :=
  fun _ ⟨x, u, hx, hu⟩ ↦ ⟨x, u, h hx, hu⟩

variable {μ : ∀ N : ℕ, Measure (Matrix (Fin N) (Fin N) ℂ)}

/-- The laws in `IsDelocalizedOn` are carried by Hermitian matrices. -/
theorem IsDelocalizedOn.isHermitian {s : Set ℝ} (h : IsDelocalizedOn μ s) (N : ℕ) :
    ∀ᵐ A ∂μ N, A.IsHermitian :=
  h.2.1 N

/-- The laws in `IsDelocalizedOn` are probability measures. -/
theorem IsDelocalizedOn.isProbabilityMeasure {s : Set ℝ} (h : IsDelocalizedOn μ s) (N : ℕ) :
    IsProbabilityMeasure (μ N) :=
  h.1 N

/-- The laws in `HasSpectralBound` are probability measures. -/
theorem HasSpectralBound.isProbabilityMeasure {K : ℝ} (h : HasSpectralBound μ K) (N : ℕ) :
    IsProbabilityMeasure (μ N) :=
  h.1 N

theorem IsDelocalizedOn.mono {s t : Set ℝ} (h : IsDelocalizedOn μ t) (hst : s ⊆ t) :
    IsDelocalizedOn μ s :=
  ⟨h.1, h.2.1, fun ε hε D hD ↦ (h.2.2 ε hε D hD).mono fun N hN ↦
    (measure_mono (localizedSet_mono N ε hst)).trans hN⟩

/-! ### The local law implies delocalization -/

/-- **The deterministic step of delocalization.** Let `A` be Hermitian of size `N`, and suppose
that the diagonal entries of the resolvent of `A / √N` are within `N ^ (ε / 4)` times the control
parameter of the local law of `m (z)`, at the points `z = E + i η` with `η = N ^ (-1 + τ)` and
`E` on a grid of mesh `η` covering `[-K₀, K₀]`. Then every unit eigenvector of `A / √N` with
eigenvalue in `[-K₀, K₀]` has all its entries at most `N ^ (-1 + ε)` in square modulus. -/
theorem normSq_eigenvector_apply_le_of_greenFunctionError_le {N : ℕ} (hN : 1 ≤ N)
    {τ ε K₀ : ℝ} {L : ℕ} (hτ : 0 < τ) (hτε : τ ≤ ε / 2) (hτK : K₀ + 1 ≤ τ⁻¹) (hK₀ : 0 ≤ K₀)
    (hL : 2 * K₀ ≤ L) (h6 : 6 ≤ (N : ℝ) ^ (ε / 4)) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian)
    (hgrid : ∀ m : ℕ, m ≤ L * N → ∀ z : ℂ, z ∈ spectralDomain τ N →
      z = ((-K₀ + m * (N : ℝ) ^ (-1 + τ) : ℝ) : ℂ) + (((N : ℝ) ^ (-1 + τ) : ℝ) : ℂ) * Complex.I →
      ∀ j, greenFunctionError N z j j A ≤ (N : ℝ) ^ (ε / 4) * localLawControl N z)
    {x : ℝ} {u : Fin N → ℂ} (hx : |x| ≤ K₀)
    (hu : ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A) *ᵥ u = (x : ℂ) • u) (hnorm : ∑ k, ‖u k‖ ^ 2 = 1)
    (j : Fin N) : ‖u j‖ ^ 2 ≤ (N : ℝ) ^ (-1 + ε) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  set H : Matrix (Fin N) (Fin N) ℂ := (((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A with hH
  have hHerm : H.IsHermitian := by
    rw [hH, Matrix.IsHermitian, conjTranspose_smul, hA.eq]
    simp
  set η : ℝ := (N : ℝ) ^ (-1 + τ) with hη
  have hηpos : 0 < η := Real.rpow_pos_of_pos hNpos _
  have hτ1 : τ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ τ⁻¹ := by linarith
    simpa using inv_le_one_of_one_le₀ h1
  have hη1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hηinv : (N : ℝ)⁻¹ ≤ η := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hNη : (N : ℝ) * η = (N : ℝ) ^ τ := by
    have h := Real.rpow_add hNpos 1 (-1 + τ)
    rw [Real.rpow_one] at h
    rw [hη, ← h]
    congr 1
    ring
  have hNη1 : 1 ≤ (N : ℝ) * η := by
    rw [hNη]
    exact Real.one_le_rpow hN1 hτ.le
  -- the grid point to the left of `x`
  obtain ⟨hxl, hxr⟩ := abs_le.1 hx
  set t : ℝ := (x + K₀) / η with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hηpos.le
  set m : ℕ := ⌊t⌋₊ with hm
  have hmt : (m : ℝ) ≤ t := Nat.floor_le ht0
  have htm : t < m + 1 := Nat.lt_floor_add_one t
  have hmη : (m : ℝ) * η ≤ x + K₀ := by
    have := mul_le_mul_of_nonneg_right hmt hηpos.le
    rwa [ht, div_mul_cancel₀ _ hηpos.ne'] at this
  have hmη' : x + K₀ < (m + 1) * η := by
    have := mul_lt_mul_of_pos_right htm hηpos
    rwa [ht, div_mul_cancel₀ _ hηpos.ne'] at this
  have hmle : m ≤ L * N := by
    have h1 : t ≤ 2 * K₀ * N := by
      rw [ht, div_le_iff₀ hηpos]
      have : 2 * K₀ * (N : ℝ) * η = 2 * K₀ * ((N : ℝ) * η) := by ring
      rw [this]
      nlinarith
    have h2 : (m : ℝ) ≤ (L : ℝ) * N := hmt.trans (h1.trans (by gcongr))
    exact_mod_cast h2
  set E : ℝ := -K₀ + m * η with hE
  set z : ℂ := ((E : ℝ) : ℂ) + ((η : ℝ) : ℂ) * Complex.I with hz
  have hzre : z.re = E := by simp [hz]
  have hzim : z.im = η := by simp [hz]
  have hEx : E ≤ x := by rw [hE]; linarith
  have hxE : x - E < η := by rw [hE]; linarith
  have hEl : -K₀ ≤ E := by rw [hE]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hηpos.le]
  have hzmem : z ∈ spectralDomain τ N := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hzre, abs_le]
      constructor <;> linarith
    · rw [hzim]
    · rw [hzim]
      linarith
  have hzpos : 0 < z.im := by rw [hzim]; exact hηpos
  have hv := hgrid m hmle z hzmem rfl j
  -- bounds on the error terms
  have hm0 := im_resolventTransform_nonneg (semicircle 0 1) hzpos
  have hm1 := im_resolventTransform_semicircle_le_one hzpos
  have hY : localLawControl N z ≤ 2 := by
    unfold localLawControl
    rw [hzim]
    have h1 : (resolventTransform (semicircle 0 1) z).im / ((N : ℝ) * η) ≤ 1 :=
      (div_le_one (by linarith)).2 (by linarith)
    have h2 : √((resolventTransform (semicircle 0 1) z).im / ((N : ℝ) * η)) ≤ 1 :=
      Real.sqrt_le_one.2 h1
    have h3 : ((N : ℝ) * η)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hNη1
    linarith
  have hNε : 1 ≤ (N : ℝ) ^ (ε / 4) := by linarith
  have hG : (H.greenFunction z j j).im ≤ 3 * (N : ℝ) ^ (ε / 4) := by
    have herr : ‖H.greenFunction z j j - resolventTransform (semicircle 0 1) z‖ ≤
        (N : ℝ) ^ (ε / 4) * localLawControl N z := by
      simpa [greenFunctionError, hH] using hv
    have h1 : (H.greenFunction z j j).im = (resolventTransform (semicircle 0 1) z).im +
        (H.greenFunction z j j - resolventTransform (semicircle 0 1) z).im := by simp
    have h2 := (Complex.abs_im_le_norm
      (H.greenFunction z j j - resolventTransform (semicircle 0 1) z))
    have h3 := le_abs_self (H.greenFunction z j j - resolventTransform (semicircle 0 1) z).im
    nlinarith
  -- the eigenvector bound
  have heig := hHerm.normSq_apply_le_of_mulVec_eq hzpos.ne' hu j
  rw [hnorm, mul_one, hzim] at heig
  have hW : 0 ≤ (H.greenFunction z j j).im / η := by
    rw [← hzim, ← hHerm.sum_normSq_greenFunction_apply hzpos.ne' j]
    positivity
  have hnz : ‖(x : ℂ) - z‖ ^ 2 ≤ 2 * η ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, hzre, hzim]
    nlinarith [sq_nonneg (x - E)]
  have hGpos : 0 ≤ (H.greenFunction z j j).im := by
    have := mul_nonneg hW hηpos.le
    rwa [div_mul_cancel₀ _ hηpos.ne'] at this
  have hfin : ‖u j‖ ^ 2 ≤ 6 * η * (N : ℝ) ^ (ε / 4) := by
    calc ‖u j‖ ^ 2 ≤ ‖(x : ℂ) - z‖ ^ 2 * ((H.greenFunction z j j).im / η) := heig
      _ ≤ 2 * η ^ 2 * ((H.greenFunction z j j).im / η) := mul_le_mul_of_nonneg_right hnz hW
      _ = 2 * η * (H.greenFunction z j j).im := by field_simp
      _ ≤ 2 * η * (3 * (N : ℝ) ^ (ε / 4)) := by gcongr
      _ = 6 * η * (N : ℝ) ^ (ε / 4) := by ring
  have hηε : η ≤ (N : ℝ) ^ (-1 + ε / 2) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hsplit : (N : ℝ) ^ (-1 + ε) =
      (N : ℝ) ^ (ε / 4) * (N : ℝ) ^ (-1 + ε / 2) * (N : ℝ) ^ (ε / 4) := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    congr 1
    ring
  rw [hsplit]
  have hpos4 : 0 < (N : ℝ) ^ (ε / 4) := Real.rpow_pos_of_pos hNpos _
  calc ‖u j‖ ^ 2 ≤ 6 * η * (N : ℝ) ^ (ε / 4) := hfin
    _ ≤ (N : ℝ) ^ (ε / 4) * (N : ℝ) ^ (-1 + ε / 2) * (N : ℝ) ^ (ε / 4) := by gcongr

/-- **The entrywise local semicircle law implies delocalization.** If the laws `μ N` are carried
by Hermitian matrices and satisfy the entrywise local law on every spectral domain, then the
eigenvectors of `A / √N` with eigenvalue in `[-K, K]` are delocalized, for every `K`.
Compare the proofs of Bourgade, Lemma 6.2, and Benaych-Georges and Knowles, Theorem 2.10. -/
theorem isDelocalizedOn_Icc_of_hasEntrywiseLocalLaw
    (hLL : ∀ τ : ℝ, 0 < τ → HasEntrywiseLocalLaw μ τ)
    (hH : ∀ N, ∀ᵐ A ∂μ N, A.IsHermitian) (K : ℝ) : IsDelocalizedOn μ (Set.Icc (-K) K) := by
  classical
  refine ⟨(hLL 1 one_pos).1, hH, ?_⟩
  intro ε hε D hD
  set K₀ : ℝ := |K| with hK₀
  have hK₀0 : 0 ≤ K₀ := abs_nonneg K
  set τ : ℝ := min (ε / 2) (K₀ + 1)⁻¹ with hτdef
  have hτ : 0 < τ := lt_min (half_pos hε) (inv_pos.2 (by positivity))
  have hτε : τ ≤ ε / 2 := min_le_left _ _
  have hτK : K₀ + 1 ≤ τ⁻¹ := by
    have h := min_le_right (ε / 2) (K₀ + 1)⁻¹
    have h2 := inv_anti₀ hτ h
    rwa [inv_inv] at h2
  set L : ℕ := ⌈2 * K₀⌉₊ with hLdef
  have hL : 2 * K₀ ≤ L := Nat.le_ceil _
  -- the grid of spectral parameters, and the finite family of events of the local law
  let grid : ∀ N : ℕ, Fin (L * N + 1) → ℂ := fun N m ↦
    ((-K₀ + (m : ℕ) * (N : ℝ) ^ (-1 + τ) : ℝ) : ℂ) + (((N : ℝ) ^ (-1 + τ) : ℝ) : ℂ) * Complex.I
  let g : ∀ N : ℕ, {m : Fin (L * N + 1) // grid N m ∈ spectralDomain τ N} × Fin N →
      spectralDomain τ N × Fin N × Fin N := fun N v ↦ (⟨grid N v.1.1, v.1.2⟩, v.2, v.2)
  have hcard : ∀ᶠ N : ℕ in atTop,
      Fintype.card ({m : Fin (L * N + 1) // grid N m ∈ spectralDomain τ N} × Fin N) ≤ N ^ 3 := by
    filter_upwards [eventually_ge_atTop (L + 1)] with N hN
    have h1 : L * N + 1 ≤ N * N :=
      calc L * N + 1 ≤ L * N + N := Nat.add_le_add_left (by omega) _
        _ = (L + 1) * N := by ring
        _ ≤ N * N := Nat.mul_le_mul_right _ hN
    calc Fintype.card ({m : Fin (L * N + 1) // grid N m ∈ spectralDomain τ N} × Fin N)
        ≤ (L * N + 1) * N := by
          rw [Fintype.card_prod, Fintype.card_fin]
          exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans (by simp))
      _ ≤ N * N * N := Nat.mul_le_mul_right _ h1
      _ = N ^ 3 := by ring
  have hunion := ((hLL τ hτ).2.comp g).measure_exists_lt_le hcard (ε := ε / 4) (by positivity) hD
  have hgrow : ∀ᶠ N : ℕ in atTop, (6 : ℝ) ≤ (N : ℝ) ^ (ε / 4) :=
    ((tendsto_rpow_atTop (by positivity : 0 < ε / 4)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 6
  filter_upwards [hunion, hgrow, eventually_ge_atTop 1] with N hN h6 hN1
  refine (measure_mono_ae ?_).trans hN
  filter_upwards [hH N] with A hA
  rintro ⟨x, u, hx, hu, hnorm, j, hj⟩
  by_contra hbad
  simp only [not_exists, not_lt] at hbad
  have hxK : |x| ≤ K₀ := by
    have h1 := hx.1
    have h2 := hx.2
    have h3 := le_abs_self K
    have h4 := neg_abs_le K
    rw [abs_le]
    constructor <;> linarith
  refine absurd hj (not_lt.2 ?_)
  refine normSq_eigenvector_apply_le_of_greenFunctionError_le hN1 hτ hτε hτK hK₀0 hL h6 hA
    (fun m hm z hz hzeq i ↦ ?_) hxK hu hnorm j
  have hmlt : m < L * N + 1 := Nat.lt_succ_of_le hm
  have hgz : grid N ⟨m, hmlt⟩ = z := hzeq.symm
  have hmem : grid N ⟨m, hmlt⟩ ∈ spectralDomain τ N := hgz ▸ hz
  have h := hbad (⟨⟨m, hmlt⟩, hmem⟩, i)
  simpa [g, hgz] using h

/-- With a bound on the spectrum, delocalization of the eigenvectors with eigenvalue in
`[-K, K]` is delocalization of all the eigenvectors. -/
theorem IsDelocalizedOn.of_hasSpectralBound {K : ℝ} (h : IsDelocalizedOn μ (Set.Icc (-K) K))
    (hB : HasSpectralBound μ K) : IsDelocalizedOn μ Set.univ := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro ε hε D hD
  filter_upwards [h.2.2 ε hε (D + 1) (by positivity), hB.2 (D + 1) (by positivity),
    eventually_ge_atTop 2] with N h1 h2 hN
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hsub : localizedSet N ε Set.univ ⊆ localizedSet N ε (Set.Icc (-K) K) ∪
      {A | ∃ (x : ℂ) (u : Fin N → ℂ), u ≠ 0 ∧
        ((((√(N : ℝ))⁻¹ : ℝ) : ℂ) • A) *ᵥ u = x • u ∧ K < ‖x‖} := by
    rintro A ⟨x, u, -, hu, hnorm, hj⟩
    by_cases hx : |x| ≤ K
    · exact Or.inl ⟨x, u, abs_le.1 hx, hu, hnorm, hj⟩
    · refine Or.inr ⟨(x : ℂ), u, ?_, hu, ?_⟩
      · rintro rfl
        simp at hnorm
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact not_le.1 hx
  have hbound : 2 * (N : ℝ) ^ (-(D + 1)) ≤ (N : ℝ) ^ (-D) := by
    have : (N : ℝ) ^ (-(D + 1)) = (N : ℝ) ^ (-D) * (N : ℝ)⁻¹ := by
      rw [neg_add, Real.rpow_add hNpos, Real.rpow_neg_one]
    rw [this]
    have hD' : 0 < (N : ℝ) ^ (-D) := Real.rpow_pos_of_pos hNpos _
    have hinv : (N : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hN'
    nlinarith
  calc μ N (localizedSet N ε Set.univ)
      ≤ ENNReal.ofReal ((N : ℝ) ^ (-(D + 1))) + ENNReal.ofReal ((N : ℝ) ^ (-(D + 1))) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add h1 h2))
    _ = ENNReal.ofReal (2 * (N : ℝ) ^ (-(D + 1))) := by
        rw [← ENNReal.ofReal_add (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hNpos.le _),
          two_mul]
    _ ≤ ENNReal.ofReal ((N : ℝ) ^ (-D)) := ENNReal.ofReal_le_ofReal hbound

/-! ### Wigner matrices with subexponential tails -/

variable {C₀ c : ℝ}

/-- **The spectrum of a Wigner matrix with subexponential tails is in `[-2 - ε, 2 + ε]`**, with
high probability. Compare Bourgade, Lemma 6.1, and Benaych-Georges and Knowles, Prop. 9.1. -/
theorem hasSpectralBound_of_isSubexponentialWigner (hC₀ : 0 < C₀) (hc : 0 < c)
    (hμ : ∀ N, IsSubexponentialWigner C₀ c (μ N)) {ε : ℝ} (hε : 0 < ε) :
    HasSpectralBound μ (2 + ε) := by
  sorry

/-- **The eigenvectors of a Wigner matrix with subexponential tails are delocalized.**
Compare Bourgade, Lemma 6.2, and Benaych-Georges and Knowles, Theorem 2.10.

The proof is complete given the local law for these matrices
(`hasEntrywiseLocalLaw_of_isSubexponentialWigner`) and the bound on their spectrum
(`hasSpectralBound_of_isSubexponentialWigner`), neither of which is proved yet. -/
theorem isDelocalizedOn_univ_of_isSubexponentialWigner (hC₀ : 0 < C₀) (hc : 0 < c)
    (hμ : ∀ N, IsSubexponentialWigner C₀ c (μ N)) : IsDelocalizedOn μ Set.univ := by
  have hH : ∀ N, ∀ᵐ A ∂μ N, A.IsHermitian := fun N ↦
    let ⟨_, hS, _⟩ := (hμ N).isWigner
    hS.isHermitian
  exact (isDelocalizedOn_Icc_of_hasEntrywiseLocalLaw
    (fun τ hτ ↦ hasEntrywiseLocalLaw_of_isSubexponentialWigner hc hμ hτ) hH
    (2 + 1)).of_hasSpectralBound (hasSpectralBound_of_isSubexponentialWigner hC₀ hc hμ one_pos)

end ProbabilityTheory
