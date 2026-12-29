# Dynamical Mordell–Lang for Quasi-Projective Surfaces and Rational Self-Maps

Companion repository for the paper:

- **Paper source**: `main.tex`
- **Compiled PDF**: `main.pdf`
- **Lean 4.34.1 formalization**: `lean/` (unified entry point: `lean/atg/AllSevenTheorems.lean`)

## Repository Layout

- `main.tex`, `main.pdf`: Full paper covering Theorems 1.1–1.7 and Corollary `cor:pcfall`.
- `lean/atg/` and `lean/DML/`: Exact transitive import closure (1,315 `.lean` files, 216,097 lines) of all verified Lean 4.34.1 modules for Theorems 1.1–1.7 and Corollary `cor:pcfall`.

## Main Theorem Entry Points (`lean/atg/AllSevenTheorems.lean`)

| Paper Result | Top-Level Export (`DML.AllSevenTheorems`) | Key Modules |
|---|---|---|
| **Theorem 1.1** (`th:qp`, quasi-projective surfaces) | `all_theorem_1_1`, `all_theorem_1_1_of_sharpBridges` | `QuasiProjectiveSurfaceDML`, `OpenSurfaceReduction`, `FullPaperDML` |
| **Theorem 1.2** (`th:birmor`, birational self-morphisms) | `all_theorem_1_2` | `BiratMorphismDML`, `BiratTheorem`, `HodgeIndex`, `KodairaHOneVanish`, `BiratOneStep` |
| **Theorem 1.3** (`th:rat`, dominant rational self-maps, cases 1–4) | `all_theorem_1_3`, `all_theorem_1_3_all_cases`, `all_section16_lem_action`, `all_section16_th_rat_part3` | `RationalSurfaceDML`, `RapidDML`, `ExpandingRationalDML`, `ExpandingBridgeClose`, `EqualDegreeDML`, `SkewLinearDML`, `BoundedFamilyClosure`, `FiniteGroupActionAssembly`, `PlaneClass`, `SimultaneousMarkings` |
| **Theorem 1.4** (`th:surface`, smooth projective surfaces) | `all_theorem_1_4`, `all_theorem_1_4_surjective` | `SmoothProjectiveSurfaceDML`, `MinimalSurfaceReduction`, `RuledSurfaceReduction`, `NegativeSectionDML` |
| **Corollary `cor:pcfall`** (all smooth projective surfaces, PCF) | `all_corollary_pcfall`, `all_corollary_pcfall_surjective` | `SmoothProjectiveSurfaceDML`, `PCFSurfaceDML` (**100% unconditional**) |
| **Theorem 1.5** (`th:plane`, projective plane & uniformity `(U)`) | `all_theorem_1_5`, `all_theorem_1_5_uniformity_of_fj` | `PlaneUniformityDML`, `ValuationTreeSkew/Coords/Orbit/Eigen`, `ValuationToPencil`, `OrderedPreimagesRamification`, `SplittingCoverGeneralType` |
| **Theorem 1.6** (`th:G`, PCF polarized surfaces) | `all_theorem_1_6` | `PCFSurfaceDML`, `FibrationHeight`, `CartierCriterion`, `BlowupClasses` (**100% unconditional**) |
| **Theorem 1.7** (`th:L`, curve targets in any dimension) | `all_theorem_1_7`, `all_theorem_1_7_smooth_pcf_polarized`, `all_theorem_1_7_dim_le_one`, `all_theorem_1_7_smooth_pcf_polarized_dim_le_two` | `CurveTargetsDML`, `FormalBallDML*`, `FormalBallEvalDML`, `FormalBallDeepDML`, `TameLift*`, `EtaleStratum`, `TamePurity`, `FormalDisc` |
| **Unconditional summary** | `all_seven_theorems_unconditional_summary` | Collects all zero-assumption results across Theorems 1.1–1.7 |

## Toolchain & Verification

- **Lean version**: `leanprover/lean4:v4.34.1`
- **External dependency**: [`openai/math`](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean) at commit `d8a83e95f278` (`OAI` Vojta/ATG library and its pinned Mathlib4).
- **Verification**: Every module in `lean/` was compiled with `lean -DwarningAsError=true` (0 warnings, 0 errors), independently replayed with `leanchecker` (exit 0), audited with `#print axioms` (strictly subsets of `[propext, Classical.choice, Quot.sound]`), and contains zero `sorry`, zero `admit`, and zero custom axioms.

## Formalization Scope (Unconditional vs. Explicit Interfaces)

- **100% unconditional**: Theorem 1.6 (`th:G`), Corollary `cor:pcfall`, Theorem 1.7 for `dim ≤ 2`, §16 `lem:action` / `th_rat_part3`, §7 `prop:exclude` / `prop:base`, and all boundary cases collected in `DML.AllSevenTheorems.all_seven_theorems_unconditional_summary`.
- **Explicitly isolated external interfaces**: Enriques–Manin classification and Castelnuovo contractibility (Theorem 1.4), Lang–Néron / `SmoothPicardCompactificationProperty` (Theorems 1.1–1.2), Xie's affine plane theorem `AffinePlaneDML` and Favre–Jonsson [FJ07, Thm 4.2] `ExistsQuasimonomialEigenvaluation` (Theorem 1.5), the geometric-arithmetic bridge bundles for Theorem 1.3(1)–(3), and the higher-dimensional arithmetic reduction `CurveTargetsArithmeticReduction` (Theorem 1.7 for `dim ≥ 3`).
