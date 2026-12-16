<!-- header:start: banner and badges are generated; edit the generator, not this block -->
<p>
<picture>
  <source media="(prefers-color-scheme: dark)" srcset=".github/assets/banner-dark.svg">
  <img alt="Uniform equilibrium in finite stochastic games. Existence from every initial state, any number of players; checked in Lean 4. The 30,047 lines of the 243 UniformEquilibrium modules as one ribbon cut by section of the paper in the order the proof builds them (§1, §2, §7, §3, §5, §4, §13, §6, §7, §9, §11, §12, §8, §10, §14), ending with Section 14, which proves UE.main; Section 9 is the longest with 6,878 lines." src=".github/assets/banner-light.svg" width="100%">
</picture>
</p>

<p>
<a href="https://doi.org/10.5281/zenodo.25130585"><img alt="DOI 10.5281/zenodo.25130585" src="https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25130585-a3341f?style=flat-square&labelColor=1c1b19"></a>
<img alt="Lean v4.37.0-rc2" src="https://img.shields.io/badge/Lean-v4.37.0--rc2-4b4842?style=flat-square&labelColor=1c1b19">
<a href="LICENSE"><img alt="Licence: Apache-2.0" src="https://img.shields.io/badge/licence-Apache--2.0-4b4842?style=flat-square&labelColor=1c1b19"></a>
</p>
<!-- CI badge, off until .github/workflows/lean.yml has had a green run on GitHub; then show it (at most three badges in the row):
<a href="https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/actions/workflows/lean.yml"><img alt="check: lean.yml" src="https://img.shields.io/github/actions/workflow/status/yannikoleschiffner-afk/uniform-equilibrium-lean/lean.yml?style=flat-square&labelColor=1c1b19&label=check"></a>
-->
<!-- header:end -->

Supplementary material for the paper **Uniform equilibrium in finite stochastic games** by Yannik Ole Schiffner: a
Lean 4 formalization of its main theorem, and scripts that replay the proof in an external checker.

- Archived on Zenodo: the code here is version 1.1 of 16 December 2026 (https://doi.org/10.5281/zenodo.25285193), and
  the paper refers to version 1 of 12 December 2026 (https://doi.org/10.5281/zenodo.25130585); see
  [Changes since version 1](#changes-since-version-1).
- Paper: preprint, 12 December 2026.
- Code license: Apache-2.0.

## The theorem

Theorem 1.1 of the paper concerns finite stochastic games in which the current state and the realised actions are
observed by all players, who randomise independently. It gives a payoff vector v(s) for every initial state s such
that, for every ε > 0, one behaviour profile and two cutoffs N and λ₀ satisfy the following from every initial state
and for every player: in the average of the first n stages for every n ≥ N, and in the λ-discounted evaluation for
every 0 < λ ≤ λ₀, the expected payoff lies within ε of v(s), and no unilateral deviation gains more than ε.

`uniform-equilibrium/Statement.lean` states the same result with finite tables and real probabilities. `P` is the
transition table and `r` the reward table; `q` plays the role of λ, and date k in Lean is stage k + 1 in the paper.

```lean
def Statement : Prop :=
  ∃ v : S → I → ℝ, (∀ s i, |v s i| ≤ 1) ∧
  ∀ ε : ℝ, 0 < ε → ∃ (σ : Plan A) (N : ℕ) (q₀ : ℝ),
    0 < N ∧ 0 < q₀ ∧ q₀ < 1 ∧ ∀ s,
      (∀ n ≥ N, ∀ i, |average P r s σ i n - v s i| ≤ ε ∧
        ∀ τ : Behavior A i, average P r s (Function.update σ i τ) i n ≤
          average P r s σ i n + ε) ∧
      (∀ q : ℝ, 0 < q → q ≤ q₀ → ∀ i, |discounted P r s σ i q - v s i| ≤ ε ∧
        ∀ τ : Behavior A i, discounted P r s (Function.update σ i τ) i q ≤
          discounted P r s σ i q + ε)

theorem uniform [∀ s i, Nonempty (A s i)]
    (hp : ∀ s a t, 0 ≤ P s a t) (ht : ∀ s a, ∑ t, P s a t = 1)
    (hr : ∀ s a i, |r s a i| ≤ 1) : Statement P r
```

<details>
<summary>The definitions that the statement uses</summary>

```lean
abbrev Lottery (T : Type) [Fintype T] :=
  {p : T → ℝ // (∀ t, 0 ≤ p t) ∧ ∑ t, p t = 1}

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable (A : S → I → Type) [∀ s i, Fintype (A s i)]

abbrev Move (s : S) := ∀ i, A s i
abbrev Past := List (Σ s, Move A s)
abbrev Behavior (i : I) := Past A → (s : S) → Lottery (A s i)
abbrev Plan := ∀ i, Behavior A i

variable {A}
variable (P : ∀ s, Move A s → S → ℝ) (r : ∀ s, Move A s → I → ℝ)

/-- The current state is public. The most recent completed stage comes
first in the list. The first reward is at date zero. -/
def expected (σ : Plan A) (i : I) : ℕ → Past A → S → ℝ
  | 0, h, s => ∑ a : Move A s, (∏ j, (σ j h s).val (a j)) * r s a i
  | n+1, h, s => ∑ a : Move A s, (∏ j, (σ j h s).val (a j)) *
      ∑ t, P s a t * expected σ i n (⟨s,a⟩ :: h) t

def average (s : S) (σ : Plan A) (i : I) (n : ℕ) :=
  (∑ k ∈ Finset.range n, expected P r σ i k [] s) / (n : ℝ)

def discounted (s : S) (σ : Plan A) (i : I) (q : ℝ) :=
  ∑' k : ℕ, q * (1-q)^k * expected P r σ i k [] s
```

</details>

These definitions do not use the library. `Paper.uniform` derives the statement from `UE.Game.uniform_equilibrium`
and depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## How the proof is organised

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/figures/architecture-dark.svg">
  <img alt="Import structure of the library UniformEquilibrium: 243 modules in 15 groups, one per section of the paper with Section 7 split in two, leading from the model in Section 1 to UE.main in Section 14 and to Paper.uniform in Statement.lean." src="docs/figures/architecture-light.svg">
</picture>

The 243 modules of `UniformEquilibrium` (30,047 lines) are grouped by section of the paper: each box holds the
modules listed for that section in [the table below](#from-the-paper-to-the-modules), together with the supporting
modules they are the first to need. An arrow means that a module of the lower box imports one of the upper box;
arrows implied by a longer path are omitted. The boxes follow the imports rather than the section numbers, so the
equilibrium index of Section 7 and the occupation results of Section 13 come early and the allocation argument of
Section 7 late. The Brouwer degree is built in `BrouwerCore`, `BrouwerApprox` and `BrouwerDegree`.
[`docs/make_architecture.py`](docs/make_architecture.py) draws the figure from the import lines.

## Contents

| Path | What it is |
|---|---|
| `lean/` | Lean 4 + Mathlib project. The library `UniformEquilibrium` (243 modules in `lean/UniformEquilibrium/`, 30,047 lines) proves `UE.main` and `UE.Game.uniform_equilibrium`: every finite stochastic game with public states and actions has a uniform equilibrium payoff from every initial state. Its construction of the Brouwer degree is copied from the supplement to "Existence of ε-equilibria in quitting games with any number of players" (https://doi.org/10.5281/zenodo.25012846, repository [quitting-games-lean](https://github.com/yannikoleschiffner-afk/quitting-games-lean)). |
| `uniform-equilibrium/Statement.lean` | States Theorem 1.1 of the paper with finite tables and real probabilities (`Paper.Statement`), derives it from the library (`Paper.uniform`) and prints the axioms of that proof. The definitions above the divider do not use the library. |
| `uniform-equilibrium/rebuild-isolated.py` | Compiles the 244 source files of the library `UniformEquilibrium` into an empty directory with `lean` alone, exports `UE.main` and `UE.Game.uniform_equilibrium` and replays the export in the external checker Nanoda. |
| `uniform-equilibrium/verify-statement.py` | Compiles `Statement.lean`, exports `Paper.uniform` and replays it in Nanoda. |
| `uniform-equilibrium/verify-lean.py` | Builds the library with Lake, checks the sources for placeholders and prints the axioms of the main theorems. |

This README's additions, `LICENSE`, `.gitignore`, `.gitattributes`, `CITATION.cff`, the figure and its generator in
`docs/`, and the workflow in `.github/workflows/` were added for GitHub and are not part of the Zenodo record.

## Changes since version 1

On Zenodo, version 1 is commit [878e6e4](https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/tree/878e6e4),
up to line endings, and version 1.1 has the code of commit
[78ea43e](https://github.com/yannikoleschiffner-afk/uniform-equilibrium-lean/tree/78ea43e). The main
theorems, the definitions in their statements and the files in `uniform-equilibrium/` have not changed since then. In
the library,

- unused declarations, hypotheses and instance arguments have been removed;
- comments cite the sections of the paper and no longer those of earlier drafts;
- the degree construction is part of `UniformEquilibrium`, in the namespace `UE.Brouwer`. Version 1 contained the whole
  library `QuittingGames` instead, under the same package name as quitting-games-lean, so the two were hard to use in
  one project.

## Lean

Requires [elan](https://github.com/leanprover/elan), the Lean toolchain manager. The toolchain is fixed in
`lean/lean-toolchain` (`leanprover/lean4:v4.37.0-rc2`) and the Mathlib commit in `lean/lake-manifest.json` (`0c200c9b54fe`).

```
cd lean
lake exe cache get                                    # Mathlib's build cache (network access, several GB)
lake build                                            # the library UniformEquilibrium
lake env lean ../uniform-equilibrium/Statement.lean   # Theorem 1.1 and the axioms of its proof
```

On Windows clone the repository or unpack the archive close to the root of a drive: Mathlib's object files have
paths of up to 158 characters below the folder that holds `lean`, and unless long paths are enabled Windows opens no
path longer than 259 characters.

The last command prints

```
'Paper.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`UE.main` and `UE.Game.uniform_equilibrium` depend on the same three axioms. No source file contains `sorry`,
`admit`, `native_decide` or an `axiom` declaration.

The workflow [`.github/workflows/lean.yml`](.github/workflows/lean.yml) runs these three commands on GitHub's
machines for every push and pull request to `main`, together with a scan of the sources for placeholders and
`uniform-equilibrium/verify-lean.py`.

## Replay in an external checker

The three scripts need Python 3.11 or later. `rebuild-isolated.py` and `verify-statement.py` also need
[lean4export](https://github.com/leanprover/lean4export) and [Nanoda](https://github.com/ammkrn/nanoda_lib) as
`leanexport` and `nanoda_bin` in the `bin` directory of the toolchain, and the Mathlib packages from
`lake exe cache get`. Run them from the directory that contains `lean` and `uniform-equilibrium`:

```
python uniform-equilibrium/rebuild-isolated.py        # writes uniform-equilibrium/lean-isolated.txt
python uniform-equilibrium/verify-statement.py        # after lake build; writes uniform-equilibrium/statement-replay.txt
```

`python uniform-equilibrium/verify-lean.py` writes `uniform-equilibrium/lean-build.txt`. With `--deep` it also
exports the 84 theorems whose axioms `lean/UniformEquilibrium.lean` prints, together with 11 definitions, checks the
export with `leanchecker`, `leanchecker-paranoid`, `con-leche` and Nanoda, and confirms that Nanoda rejects it when
`Classical.choice` is forbidden; it then writes `lean-replay.txt` and `lean-statements.txt` in place of
`lean-build.txt`. This needs `leanexport`, `leanchecker`, `leanchecker-paranoid`, `con-leche` and `nanoda_bin` in the
`bin` directory of the toolchain. Each export takes about 573 MB of temporary disk space. `rebuild-isolated.py`
compiles with 7 parallel workers by default; on a machine with less memory pass a smaller number with `--jobs`.

## From the paper to the modules

Modules are files in `lean/UniformEquilibrium` with the extension `.lean`. Section numbers refer to the version of the
paper dated 12 December 2026. Section 15 of that version says where the formal proof takes a
different route from the written one.

| Section of the paper | Modules |
|---|---|
| 1 | `Game`, `Abel`, `Reduction`, `OnePlan`, `ArticleTarget` |
| 2 | `VariationCrossings`, `VariationPunishment`, `OccupationSafe` |
| 3 | `Detection`, `OfferJoin`, `Cost`, `CostRecursion`, `SmoothedCost`, `Foundation` |
| 4 | `Correction`, `Direction`, `MinimalExit` |
| 5 | `Landscape`, `MorseGeneric`, `MorseLevels`, `MorseContinuation` |
| 6 | `NoLottery`, `SaddleExclusion`, `Rectangles` |
| 7 | `Index`, `IndexProduct`, `Switching`, `AllocationGlobal` |
| 8 | `TopGuardianOccupation`, `TopGuardianPairing`, `TopGuardianIntegration` |
| 9 | `NestedAccount`, `NestedTest`, `NestedTransfer`, `NestedNormalize` |
| 10 | `NestedMatch`, `NestedForward`, `NestedLimit`, `NestedAscent` |
| 11 | `NestedBirth`, `NestedBirthUpper` |
| 12 | `IndexSaddleCount`, `NestedIncomingLift`, `NestedIncomingCount` |
| 13 | `TopAggregate`, `TopOccupation`, `TopBottom`, `TopTests`, `TopCertificate` |
| 14 | `NestedIncomingDescent`, `Existence` |

## Scope

As Section 16 of the same version explains, the incentive bounds hold from every initial state for play that begins
with the prescribed profile; the theorem makes no claim of subgame perfection. Both evaluations concern expected
payoffs, not almost sure convergence of realised averages. The proof gives no algorithm for finding a profile and no
quantitative bound on the cutoffs N and λ₀.

## Cite

[`CITATION.cff`](CITATION.cff) describes this code and names the paper as its preferred citation, which GitHub shows
under "Cite this repository". For the archived code:

```bibtex
@software{schiffner_2026_uniform_equilibrium_lean,
  author    = {Schiffner, Yannik Ole},
  title     = {Lean 4 formalization for ``Uniform equilibrium in finite stochastic games''},
  year      = {2026},
  version   = {1.1},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25285193},
  url       = {https://doi.org/10.5281/zenodo.25285193}
}
```
