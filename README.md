# dyson

A Lean 4 library of definitions and core results in random matrix theory, written in
[mathlib](https://github.com/leanprover-community/mathlib4) style.

Dyson defines matrix ensembles and modes of convergence independently of the theorems that
use them. **Many of the main theorems are stated without proof.** See [Status](#status) for
the results in each area.

Its organizing ideas:

* **One spectral measure.** The empirical spectral measure of a matrix, with its moments and its
  Stieltjes transform, is the object every global law is stated about.
* **Ensembles are predicates.** Wigner matrices, the Gaussian ensembles and β-ensembles are
  definitions plus predicates on laws, and theorems take those predicates as hypotheses.
* **Stieltjes transforms first.** Limit laws carry the equation their transform solves.
* **Loop equations.** The first Dyson–Schwinger equation of a β-ensemble, its form with a
  multiplier, and the equations of higher rank for products of linear statistics are proved as
  identities on `ℝᴺ`. The Schwinger–Dyson equations of the GUE are proved for the matrix, by
  Gaussian integration by parts on its entries, without the joint law of the eigenvalues.

## Choosing an import

Use `import Dyson.Core` for the part of the library free of `sorry`. It includes the global
semicircle and Marchenko–Pastur laws, the β-ensemble loop equations and the GUE Schwinger–Dyson
equations. To build just this entry point, run `lake build Dyson.Core`.

Use `import Dyson` for the full library. It re-exports `Dyson.Core` and adds the modules on
Nevanlinna functions, local laws, delocalization, rigidity, bulk universality, Gaussian joint
eigenvalue laws and the examples that import them.

## Status

Every unproved statement is a `theorem` whose proof is `sorry`. These checks run in CI:

* `scripts/hygiene.sh` lists each `sorry`, rejects added axioms, and rejects a file of the
  library missing from both public import lists.
* `scripts/CheckCore.lean` imports only `Dyson.Core`. It checks every Dyson declaration in
  that environment, including transitive imports, for dependencies on axioms other than
  `propext`, `Classical.choice` and `Quot.sound`. There are no exceptions for `sorryAx`.
* `scripts/AxiomReport.lean` asks Lean, for every theorem, whether its proof depends on a `sorry`
  anywhere below it, or on an axiom other than the three standard ones. A theorem in neither
  list is proved with nothing assumed. The command fails if the second list is not empty, or if
  the theorems that depend on a `sorry` are not exactly those named in
  `scripts/sorry_allowlist.txt`, each under its kind: `direct` if its own proof is a `sorry`,
  `inherited` if it is proved from a theorem that depends on one. A proved result therefore
  cannot lose its proof, and a result proved from unproved statements cannot have its own proof
  replaced by a `sorry`, without a visible change to that file.
* `scripts/Consumers.lean` states a few of the main theorems in full and proves each by the
  theorem of the library. The axiom report does not look at statements; this file fails if one
  of those theorems gains a hypothesis or loses generality.

| Area | Proved | Stated, not proved |
| --- | --- | --- |
| β-ensembles | Definition, normalization, symmetry, for continuous confining potentials (`\|x\|` is one); the first loop equation, in general, resolvent and Gaussian form, for continuously differentiable potentials with an integrable weight and an integrable force term `V' f` (a hypothesis of the theorems: smoothness and confinement do not imply it); the loop equation with a multiplier, and the equations of higher rank for products of linear statistics, in general, resolvent (Bourgade–Mody–Pain, Proposition A.3) and Gaussian form | The equations of higher rank for cumulants and for centred statistics are not stated |
| Gaussian integration by parts | **For a centred Gaussian measure on a separable Banach space**, `𝔼 [B x (F x)] = 𝔼 [B y (F' x y)]` with an independent copy `y`, for a bilinear `B` and `F` with a polynomially bounded derivative or of temperate growth; a Hermitian ensemble with Gaussian entries is a Gaussian measure; the covariance of the entries of the GUE and its contractions (`𝔼 [B M B] = tr M`, `𝔼 [tr (B M) T B] = T M`); **integration by parts for the GUE**, `𝔼 [A i j F A] = 𝔼 [∂F / ∂A j i]` for complex differentiable `F`; **the Schwinger–Dyson equations of the GUE** for products of traces of powers (Guionnet, Lemma 2.1, uncentred), with a multiplier; the values `𝔼 tr A² = N²`, `𝔼 (tr A)² = N`, `𝔼 tr A⁴ = 2N³ + N` | The same for the GOE, and for several matrices, is not stated |
| Empirical and spectral measures | Definitions and basic theory; moments and Stieltjes transform of the spectral measure of a Hermitian matrix; moments of the spectral measure of a general complex matrix, through the trace of a power as the sum of the powers of the roots of the characteristic polynomial | |
| Stieltjes transform | Basic theory; the inversion formula in weak form; a finite measure is determined by its transform; **the continuity theorem**, also in a quantitative form (finitely many points of a countable set suffice) | Nothing |
| Random measures | Weak convergence almost surely, in probability and in expectation, and the implications between them; **the criteria by Stieltjes transforms**, almost surely and in probability, and in expectation from convergence in mean on a sequence of probability spaces; almost sure convergence from a summable fourth-moment bound; random probability measures as a predicate (`IsRandomProbabilityMeasure`), satisfied by spectral measures; on a metric space such a measure gives a measurable mass to every Borel set | Nothing |
| Concentration | **Variance and fourth moment of a function with bounded differences** on a product of probability spaces, real or complex (`Dyson/Probability/BoundedDifferences.lean`) | Exponential tails (McDiarmid's inequality) are not stated |
| Wigner matrices | Variance profiles and the Wigner predicates; the construction with independent entries; the GOE and GUE are Wigner matrices; **the characteristic functions of the GOE and the GUE**, and **their invariance under conjugation by orthogonal, respectively unitary, matrices**; the characteristic function of a law on matrices determines it (`Dyson/Probability/MatrixCharFun.lean`); three examples that are not Gaussian: random signs, complex signs `(±1 ± i) / √2`, and centred Erdős–Rényi matrices | Nothing |
| Semicircle distribution | **Everything stated**: probability measure, support, affine images, mean, variance, Catalan moments, the equation `s² + z s + 1 = 0` for its Stieltjes transform and uniqueness of the solution | Nothing |
| Wigner's semicircle law | **The law, almost surely, in probability and in expectation, for real or complex Wigner matrices under the Lindeberg condition** (the hypothesis of Bai–Silverstein, Theorem 2.9), with no moment assumption on the diagonal beyond finite variance (the Lindeberg condition is imposed on all the entries, the diagonal included, and the law can fail without it there: diagonal entries `±4√N` are an example); in particular **for independent identically distributed entries with finite variance** (Tao, Theorem 2.4.2, with the diagonal centred; Tao allows it a nonzero mean), under bounded fourth moments, and **for the GOE and the GUE**. Concentration of the Stieltjes transform for any Hermitian matrix with independent entries; a general theorem: the spectral measure converges as soon as its mean Stieltjes transform does. **The Lindeberg condition is not implied by the other hypotheses, and the law is false without it**: centred Erdős–Rényi matrices satisfy the condition when `N p (1 - p) → ∞`; for `p = 1 / (N + 2)` they do not, and their spectral measures do not converge to the semicircle distribution, in expectation, in probability or almost surely (`Dyson/Examples/Lindeberg.lean`) | Nothing |
| Resolvents | **Everything stated**: resolvent identities, Ward identity, bounds on the entries and on the operator norm, derivative, Schur complement formula; **for sample covariance matrices**: the diagonal of the resolvent of `c X Xᴴ` as a quadratic form in the resolvent of `c Yᴴ Y`, the trace relation between `Xᴴ X` and `X Xᴴ`, the self-consistent identity with its error (`Dyson/LinearAlgebra/Matrix/SampleCovariance.lean`) | Nothing |
| Eigenvalue perturbation | **Everything stated**: **Weyl's inequality** for the ordered eigenvalues of Hermitian matrices, in operator norm; **the Hoffman–Wielandt inequality**, from von Neumann's trace inequality for Hermitian matrices; linear statistics of a Lipschitz function are Lipschitz in the normalized Hilbert–Schmidt norm; **the rank inequality** for distribution functions of spectral measures, and its consequence for Stieltjes transforms; continuity of the ordered eigenvalues and of linear statistics | Nothing |
| Nevanlinna functions | Stieltjes transforms are Nevanlinna functions | Integral representation, Schwarz–Pick |
| Local laws | Stochastic domination and its algebra, with a union bound; the predicates "with high probability" (local laws, delocalization, bounds on the spectrum, density, rigidity) are for probability laws, by a clause of their definitions; moment bounds for the GOE and the GUE; subexponential tails give bounds on all moments, so that the local law for Wigner matrices with subexponential tails follows from the one for Wigner matrices with bounded moments | **The local semicircle law**, for Wigner matrices with bounded moments (any variances on the diagonal, zero included) and for generalized Wigner matrices with bounded moments |
| Consequences of the local law | **Delocalization of eigenvectors from the entrywise local law**; optimal density from deterministic half-line estimates uniform in the energy; convergence in probability to bulk classical locations from rigidity | The bound on the spectrum; the density of eigenvalues on the optimal scale from the averaged local law; rigidity from the density |
| Correlation measures | **Everything stated**: the `k`-point correlation measure of a random configuration of points (total mass, symmetry, independence of the labelling, behaviour under maps, the exchangeable case); the eigenvalues of a matrix in increasing order as a measurable function of the matrix; the correlation measures of the eigenvalues of a random matrix, the one-point measure being `N` times the mean spectral measure | Nothing |
| Bulk universality | The four notions of Erdős–Yau (fixed and averaged energy, fixed and averaged gap) as predicates comparing two sequences of laws, meant for probability laws carried by Hermitian matrices (`IsHermitianLaw`): two tests show that fixed energy universality fails for a pair of such laws and holds for no reason once the mass is `exp (-N)`; local correlation measures and their continuity in the energy; fixed gap universality implies the averaged one; for complex matrix laws with uniform bulk eigenvalue convergence, the two averaged gap comparisons agree at each common exponent `0 ≤ ξ < 1`; the sine kernel and the correlation measures of the sine process, whose density is nonnegative (the kernel is positive semidefinite); the GUE is in the complex Hermitian class; the hypotheses of the theorems are met by matrices of real signs and of complex signs | **Universality for generalized Wigner matrices**, real symmetric and complex Hermitian, in the four senses (Erdős–Yau, Theorems 18.1, 18.3, 18.4, Corollary 18.2; the corollary in two forms, with the density at the eigenvalue as in the book and with the density at the classical location); the sine process as the limit for the GUE, in the sense that the correlation measures of each fixed order converge against continuous test functions with compact support (no point process is constructed, and convergence in law of the configuration is not stated). |
| Eigenvalues of the Gaussian ensembles | Sorting a configuration is measurable; a rearrangement of the points does not change the correlation measures; from the law of the ordered eigenvalues to symmetric statistics and correlation measures | **The joint law of the eigenvalues of the GOE and of the GUE** is the Gaussian β-ensemble with `β = 1, 2` (Weyl integration formula) |
| Gaussian divisible ensembles | **Everything stated**: the law of `e^(-t/2) H₀ + √(1 - e^(-t)) G` (the matrix Ornstein–Uhlenbeck flow at time `t`); it has independent entries with the interpolated variance profile, so Wigner matrices stay Wigner; the GOE and the GUE are stable (`a G + b G' ∼ √(a² + b²) G`), invariant under their flow, and the flow is a semigroup | Nothing. The process itself is not defined |
| Marchenko–Pastur | Matrices with independent entries, Ginibre ensembles; the sample covariance matrix `N⁻¹ X Xᴴ` as `Matrix.sampleCovariance`; **the distribution**: probability measure, support, mean, second moment, the equation for its Stieltjes transform, its stability and the continuity of the transform in the ratio; **the law, almost surely and in expectation, for real or complex matrices with independent entries with bounded fourth moments** (Bai–Silverstein, Theorem 3.10, under a stronger moment hypothesis), for every ratio `y > 0`, and **for real and complex Wishart matrices**; a bound at a fixed size for the Stieltjes transform in mean; concentration of the Stieltjes transform with no moment assumption. The outline of the proof is in the header of `Dyson/GlobalLaw/MarchenkoPastur.lean` | The law under the Lindeberg condition or for identically distributed entries with finite variance is not stated |

### An external test

`Dyson/Examples/LeanEval.lean` copies, without change, the statement `wigner_semicircle` of the
[lean-eval benchmark](https://github.com/leanprover/lean-eval) and the definitions it uses, and
proves it from this library. The benchmark's statement was written independently, with its own
empirical spectral measure, semicircle measure and matrix; that it follows is evidence that the
definitions here say what they are meant to say. This is not a submission to the benchmark,
which checks solutions with its own toolchain and limits what they may import.

## Building

Install Lean through [elan](https://github.com/leanprover/elan), or through the Lean 4 extension
of VS Code, then run:

```
lake exe cache get
lake build
```

The first command downloads prebuilt mathlib, so the build takes minutes rather than hours.

To see what is proved and what is assumed:

```
bash scripts/hygiene.sh
lake env lean scripts/AxiomReport.lean
lake env lean scripts/CheckCore.lean
```

## Blueprint

**The blueprint is AI-written.** Andrei Alexandru Parfeni has reviewed and verified its contents.

`blueprint/blueprint.pdf` is the mathematical companion to the library: every definition and
the main statements in ordinary notation, each with the name of its Lean declaration, a sketch
of the proof for what is proved, and a notice on what is not. It has a web version with a
dependency graph. The source is in `blueprint/src`, built with
[leanblueprint](https://github.com/PatrickMassot/leanblueprint).

The build checks that each referenced declaration exists in Lean. It uses the Lean terms to
generate and verify the proof status of each result and the arrows in the dependency graph.
These checks do not verify the prose or the proof sketches.

After `lake build`, run these commands to regenerate the blueprint and build both versions.

```
lake env lean scripts/BlueprintIndex.lean > blueprint/index.jsonl
python3 scripts/blueprint_sync.py
leanblueprint pdf && leanblueprint web
python3 scripts/blueprint_site.py site
```

The local build writes the pages to `site/`. In the
[public repository](https://github.com/andreiparfeni2002-lgtm/dyson-public), the
[Blueprint workflow](https://github.com/andreiparfeni2002-lgtm/dyson-public/actions/workflows/blueprint.yml)
saves the PDF and web pages as artifacts. To use the interactive graph, run
`python3 -m http.server` in `site/`. You can also open the static graph directly at
`site/blueprint/dep_graph_static.html`.

## Continuous integration

GitHub Actions builds the library on every pull request and every push to `main`. It lists
all uses of `sorry` and runs the [blueprint checks](#blueprint). Each run replaces the logs
on the `ci-log` branch. Its `status.txt` identifies the branch and commit tested.

## Documentation

- [Human-written project report](docs/report/report.pdf) by Andrei Alexandru Parfeni
  ([LaTeX source](docs/report/report.tex)).
- [AI-written blueprint](blueprint/blueprint.pdf) by Claude and Codex, as credited on its title page.
  Andrei Alexandru Parfeni reviewed and verified its contents. [Build instructions](#blueprint).

## Sources

The main texts are Anderson, Guionnet and Zeitouni, *An Introduction to Random Matrices*,
and Tao, *Topics in Random Matrix Theory*. References to Bai and Silverstein follow the
second edition of *Spectral Analysis of Large Dimensional Random Matrices*.

For the loop equations, see [Guionnet’s lecture notes](https://perso.ens-lyon.fr/aguionne/ColumbiaCBMS.pdf)
and [Bourgade, Mody and Pain, Appendix A](https://arxiv.org/abs/2103.06841).
For local laws and universality, the numbering follows
[Erdős and Yau’s May 2017 manuscript](https://people.math.harvard.edu/~htyau/RM-Aug-2016.pdf),
[Benaych-Georges and Knowles](https://arxiv.org/abs/1601.04055) and Bourgade’s January 2026
chapter draft. The docstrings explain differences in hypotheses, normalization and scope.

## Licence

Apache 2.0, as for mathlib. See `LICENSE`.
