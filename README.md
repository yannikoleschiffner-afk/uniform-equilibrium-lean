# Supplementary material

For the paper **Uniform equilibrium in finite stochastic games**.
Paper: SSRN preprint 7816902 (https://ssrn.com/abstract=7816902). Archived release: https://doi.org/10.5281/zenodo.25130585.
Code license: Apache-2.0.

## Contents

| Path | What it is |
|---|---|
| `lean/` | Lean 4 + Mathlib project. The library `UniformEquilibrium` (241 modules, 30,197 lines) proves `UE.main` and `UE.Game.uniform_equilibrium`: every finite stochastic game with public states and actions has a uniform equilibrium payoff from every initial state. It uses the degree theory of the library `QuittingGames`, included unchanged from the supplement to "Existence of ε-equilibria in quitting games with any number of players" (https://doi.org/10.5281/zenodo.25012846). |
| `uniform-equilibrium/Statement.lean` | States Theorem 1.1 of the paper with finite tables and real probabilities (`Paper.Statement`), derives it from the library (`Paper.uniform`) and prints the axioms of that proof. The definitions above the divider do not use the library. |
| `uniform-equilibrium/rebuild-isolated.py` | Compiles the 246 source files that `UniformEquilibrium` imports into an empty directory with `lean` alone, exports `UE.main` and `UE.Game.uniform_equilibrium` and replays the export in the external checker Nanoda. |
| `uniform-equilibrium/verify-statement.py` | Compiles `Statement.lean`, exports `Paper.uniform` and replays it in Nanoda. |
| `uniform-equilibrium/verify-lean.py` | Builds the library with Lake, checks the sources for placeholders and prints the axioms of the main theorems. |

## Lean

Requires [elan](https://github.com/leanprover/elan), the Lean toolchain manager. The toolchain is fixed in
`lean/lean-toolchain` (`leanprover/lean4:v4.37.0-rc2`) and the Mathlib commit in `lean/lake-manifest.json` (`0c200c9b54fe`).

```
cd lean
lake exe cache get                                    # Mathlib's build cache (network access, several GB)
lake build UniformEquilibrium                         # the library; name the target, the default one is QuittingGames
lake env lean ../uniform-equilibrium/Statement.lean   # Theorem 1.1 and the axioms of its proof
```

On Windows unpack the archive close to the root of a drive: Mathlib's object files have paths of up to 158
characters below the folder that holds `lean`, and unless long paths are enabled Windows opens no path longer
than 259 characters.

The last command prints

```
'Paper.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`UE.main` and `UE.Game.uniform_equilibrium` depend on the same three axioms. No source file contains `sorry`,
`admit`, `native_decide` or an `axiom` declaration.

## Replay in an external checker

The three scripts need Python 3.11 or later. `rebuild-isolated.py` and `verify-statement.py` also need
[lean4export](https://github.com/leanprover/lean4export) and [Nanoda](https://github.com/ammkrn/nanoda_lib) as
`leanexport` and `nanoda_bin` in the `bin` directory of the toolchain, and the Mathlib packages from
`lake exe cache get`. Run them from the directory that contains `lean` and `uniform-equilibrium`:

```
python uniform-equilibrium/rebuild-isolated.py        # writes uniform-equilibrium/lean-isolated.txt
python uniform-equilibrium/verify-statement.py        # after lake build; writes uniform-equilibrium/statement-replay.txt
```

## From the paper to the modules

Modules are files in `lean/UniformEquilibrium` with the extension `.lean`. Section 15 of the paper says where the
formal proof takes a different route from the written one.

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
