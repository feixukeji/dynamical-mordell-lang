# Dynamical Mordell–Lang for Quasi-Projective Surfaces and Rational Self-Maps

Companion repository for the paper:

- **Paper source**: `main.tex`
- **Compiled PDF**: `main.pdf`
- **Partial Lean 4.34.1 formalization**: `lean/` (unified entry point: `lean/atg/AllSevenTheorems.lean`, verification script: `lean/atg/verify_all.sh`)

## Repository Layout

- `main.tex`, `main.pdf`: Full paper (62 pages) covering Theorems 1.1–1.7 and Corollary `cor:pcfall`.
- `lean/atg/` and `lean/DML/`: Transitive import closure of the verified Lean 4.34.1 chapter-level components and conditional reductions toward Theorems 1.1–1.7 and Corollary `cor:pcfall`.
- `lean/atg/verify_all.sh`: Full Lean 4.34.1 verification script covering top-level `Rapid.lean`, all 1,321 modules in the closure (including `FullPaperDML` and `AllSevenTheorems`), `#print axioms` checks, and `leanchecker` replay.

## Entry Points (`lean/atg/AllSevenTheorems.lean`)

| Paper Result | Top-Level Export (`DML.AllSevenTheorems`) | Key Modules |
|---|---|---|
| **Theorem 1.1** (`th:qp`, quasi-projective surfaces) | `all_theorem_1_1`, `all_theorem_1_1_of_sharpBridges` | `QuasiProjectiveSurfaceDML`, `OpenSurfaceReduction`, `FullPaperDML` |
| **Theorem 1.2** (`th:birmor`, birational self-morphisms) | `all_theorem_1_2` | `BiratMorphismDML`, `BiratTheorem`, `HodgeIndex`, `KodairaHOneVanish`, `BiratOneStep` |
| **Theorem 1.3** (`th:rat`, dominant rational self-maps, cases 1–4) | `all_theorem_1_3`, `all_theorem_1_3_all_cases`, `all_section16_lem_action`, `all_section16_th_rat_part3` | `RationalSurfaceDML`, `RapidDML`, `ExpandingRationalDML`, `ExpandingBridgeClose`, `EqualDegreeDML`, `SkewLinearDML`, `BoundedFamilyClosure`, `FiniteGroupActionAssembly`, `PlaneClass`, `SimultaneousMarkings` |
| **Theorem 1.4** (`th:surface`, smooth projective surfaces) | `all_theorem_1_4`, `all_theorem_1_4_surjective` | `SmoothProjectiveSurfaceDML`, `MinimalSurfaceReduction`, `RuledSurfaceReduction`, `NegativeSectionDML` |
| **Corollary `cor:pcfall`** (smooth projective surfaces, PCF) | `all_corollary_pcfall`, `all_corollary_pcfall_surjective` | `SmoothProjectiveSurfaceDML`, `PCFSurfaceDML` (**unconditional** for geometrically integral smooth projective surfaces) |
| **Theorem 1.5** (`th:plane`, projective plane & uniformity `(U)`) | `all_theorem_1_5`, `all_theorem_1_5_uniformity_of_fj` | `PlaneUniformityDML`, `ValuationTreeSkew/Coords/Orbit/Eigen`, `ValuationToPencil`, `OrderedPreimagesRamification`, `SplittingCoverGeneralType` |
| **Theorem 1.6** (`th:G`, PCF polarized surfaces) | `all_theorem_1_6` | `PCFSurfaceDML`, `FibrationHeight`, `CartierCriterion`, `BlowupClasses` (**unconditional** for geometrically integral smooth projective surfaces) |
| **Theorem 1.7** (`th:L`, curve targets in any dimension) | `all_theorem_1_7`, `all_theorem_1_7_smooth_pcf_polarized`, `all_theorem_1_7_dim_le_one`, `all_theorem_1_7_smooth_pcf_polarized_dim_le_two` | `CurveTargetsDML`, `FormalBallDML*`, `FormalBallEvalDML`, `FormalBallDeepDML`, `TameLift*`, `EtaleStratum`, `TamePurity`, `FormalDisc` |
| **Unconditional summary** | `all_seven_theorems_unconditional_summary` | Collects all zero-assumption results across Theorems 1.1–1.7 |

## Toolchain & Verification

- **Lean version**: `leanprover/lean4:v4.34.1`
- **External dependency**: [`openai/math`](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean) at commit `d8a83e95f278` (`OAI` Vojta/ATG library and its pinned Mathlib4).
- **Verification**: Every module in `lean/` contains zero `sorry`, zero `admit`, and zero custom axioms, compiles cleanly with `lean -DwarningAsError=true`, passes `leanchecker` replay (including `Rapid`, `FullPaperDML`, and `AllSevenTheorems`), and uses only `[propext, Classical.choice, Quot.sound]`.

## Formalization Scope (Unconditional vs. Explicit Interfaces)

- **Unconditional**: Theorem 1.6 (`th:G`) and Corollary `cor:pcfall` for geometrically integral smooth projective surfaces, §16 `lem:action` / `th_rat_part3` (given `RegularizedCommutativeAction`), §7 `prop:exclude` / `prop:base`, and all boundary cases in `DML.AllSevenTheorems.all_seven_theorems_unconditional_summary`.
- **Conditional / not yet formalized end-to-end from first principles**: Enriques–Manin classification and Castelnuovo contractibility (Theorem 1.4), Lang–Néron / normal compactification and smooth resolution (`SmoothPicardCompactificationProperty` / `NormalCompactificationExtensionProperty`, Theorems 1.1–1.2), Xie's affine plane theorem `AffinePlaneDML` and Favre–Jonsson [FJ07, Thm 4.2] `ExistsQuasimonomialEigenvaluation` (Theorem 1.5), the geometric-arithmetic bridge bundles for Theorem 1.3(1)–(3), and the integral-model arithmetic reduction `CurveTargetsArithmeticReduction` (Theorem 1.7 in arbitrary dimension).
