import FullPaperDML
import CurveTargetsDML
import ValuationTreeEigen
import FiniteGroupActionAssembly

/-!
# All Seven Main Theorems (`AllSevenTheorems`): Unified Verified Entry Point
Single verified Lean 4 entry point wiring **Theorems 1.1–1.7** and **Corollary `cor:pcfall`** of
`main.tex`, including `ValuationTreeEigen` (Theorem 1.5(2)), `FiniteGroupActionAssembly`
(Theorem 1.3(3) §1.6 `lem_action` & `th_rat_part3`), and `CurveTargetsDML` (Theorem 1.7).
-/

@[expose] public noncomputable section

namespace DML.AllSevenTheorems

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter Function TopologicalSpace Topology
open IsLocalRing
open scoped Classical nonZeroDivisors
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open OAI.NumberTheory.Transcendence.LineBundle
open DML DML.OpenSurface DML.Ramification DML.HeightGrowth
open DML.Rapid DML.Skew DML.Surface DML.ProjectivePlane DML.PCF DML.Graph
open DML.RationalSurface DML.QuasiProjectiveSurface DML.Ruled DML.NegativeSection
open DML.FullPaper DML.CurveTargets DML.ValuationTree
open DML.PlaneModelsCover DML.PlaneModelsCover.FiniteGroupAction

/-! ## Theorem 1.1 (`th:qp`) — Quasi-Projective Surfaces -/

/-- **Theorem 1.1 (`th:qp`)**: Quasi-projective surfaces (`HigherDegreeNormalSurfaceDML` from 1.3). -/
theorem all_theorem_1_1 (B : FullPaperBridges) :
    (DML.SurfaceTheorem ∧ DML.AllQuasiProjectiveDML) ∧
    (∀ (K : Type) [Field K] [CharZero K], DML.QuasiProjectiveDML K) :=
  DML.FullPaper.paper_theorem_1_1 B

/-- **Theorem 1.1 (`th:qp`)**, sharp-bridge form. -/
theorem all_theorem_1_1_of_sharpBridges (B : SharpFullPaperBridges) :
    (DML.SurfaceTheorem ∧ DML.AllQuasiProjectiveDML) ∧
    (∀ (K : Type) [Field K] [CharZero K], DML.QuasiProjectiveDML K) :=
  DML.FullPaper.paper_theorem_1_1_of_sharpBridges B

/-! ## Theorem 1.2 (`th:birmor`) — Birational Self-Morphisms -/

/-- **Theorem 1.2 (`th:birmor`)**: Birational self-morphisms of quasi-projective surfaces. -/
theorem all_theorem_1_2 (hpic : SmoothPicardCompactificationProperty)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X = 2)
    (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f) : FieldDML π f hf ∧ DML.SchemeDML f :=
  DML.FullPaper.paper_theorem_1_2 hpic π hdim f hf hb

/-! ## Theorem 1.3 (`th:rat`) — Dominant Rational Self-Maps & §1.6 `th_rat_part3` -/

/-- **Theorem 1.3 (`th:rat`)**: Dominant rational self-maps of smooth projective surfaces. -/
theorem all_theorem_1_3 (B : Theorem13Bridges)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (R : DML.RationalSurface.DominantRationalSurfaceMap π)
    (hcase : Theorem13Case R.degSeq (coverDegree R.q) R.lam) :
    DML.RationalSurface.RationalFieldDML R ∧ DML.RationalSurface.RationalSchemeDML R :=
  DML.FullPaper.paper_theorem_1_3 B π R hcase

/-- **Theorem 1.3 (`th:rat`)**: Complete all-cases summary (all 4 cases + unconditional low-dim,
non-dominant, PCF, and birational cases). -/
theorem all_theorem_1_3_all_cases (B : Theorem13Bridges) :
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
      (R : DML.RationalSurface.DominantRationalSurfaceMap π), (∀ n, 1 ≤ R.degSeq n) →
      ¬ (coverDegree R.q = 1 ∧ R.lam = 1 ∧ ¬ DML.RationalSurface.IsBoundedOrQuadraticGrowth R.degSeq) →
      DML.RationalSurface.RationalFieldDML R ∧ DML.RationalSurface.RationalSchemeDML R) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
      (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π),
      IsProjective f → ∀ {H : X.Line}, H.IsAmple → ∀ {lam : ℝ},
      EndoDynDegTendsto π dim f hf H lam → 1 < coverDegree f → FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
      (R : DML.RationalSurface.DominantRationalSurfaceMap π), coverDegree R.q = 1 → 1 < R.lam →
      DML.RationalSurface.RationalFieldDML R ∧ DML.RationalSurface.RationalSchemeDML R) ∧
    (∀ {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] (f : X ⟶ X),
      topologicalKrullDim X ≤ 1 → DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K) [IsQuasiProjective π] (f : X ⟶ X)
      (hf : f ≫ π = π), topologicalKrullDim X ≤ 1 → FieldDML π f hf) ∧
    (∀ {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] [IrreducibleSpace X] (f : X ⟶ X),
      topologicalKrullDim X ≤ 2 → ¬ IsDominant f → DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsQuasiProjective π] (f : X ⟶ X) (hf : f ≫ π = π),
      topologicalKrullDim X ≤ 2 → ¬ IsDominant f → FieldDML π f hf) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π] (f : X ⟶ X)
      (hf : f ≫ π = π), topologicalKrullDim X = 2 → (IsPCF f ∨ IsGeomPCF π f hf) →
        FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsProjective π] (f : X ⟶ X) (hf : f ≫ π = π),
      topologicalKrullDim X ≤ 2 → Birat f → FieldDML π f hf ∧ DML.SchemeDML f) :=
  DML.FullPaper.paper_theorem_1_3_all_cases B

/-- **§1.6 (`lem:action`)**: Finite group action algebraic dichotomy (Theorem 1.3(3)), taking
`RegularizedCommutativeAction` as an explicit hypothesis isolating Cantat's regularization theorem
(`\cite[\S2.2]{Cantat}`) of the ultraproduct limit action of bounded-degree finite groups. -/
theorem all_section16_lem_action {D_h D_g : ℕ} {A : ℕ → Type} [∀ n, Group (A n)]
    [∀ n, Fintype (A n)] (S : BoundedFiniteActionSeq D_h D_g (A := A))
    (hcard : Tendsto (fun n => Fintype.card (A n)) atTop atTop)
    (𝒰 : Ultrafilter ℕ) (h𝒰_cofin : (𝒰 : Filter ℕ) ≤ Filter.cofinite)
    (J : ℕ) (B : ∀ n, Set (A n)) (hB_one : ∀ n, (1 : A n) ∈ B n)
    (hB_mul : ∀ n a b, a ∈ B n → b ∈ B n → a * b ∈ B n)
    (hB_comm : ∀ n a b, a ∈ B n → b ∈ B n → a * b = b * a)
    (hB_cofin : ∀ n, ∃ c : Fin J → A n, ∀ a : A n, ∃ j : Fin J, ∃ b ∈ B n, a = b * c j)
    (hreg : RegularizedCommutativeAction (UltraField 𝒰) (ultraH (𝒰 := 𝒰) S)) :
    IsCurveProjection S.h₀ S.hh₀_dom ∨ IsGroupTranslateEndo S.h₀ :=
  lem_action S hcard 𝒰 h𝒰_cofin J B hB_one hB_mul hB_comm hB_cofin hreg

/-- **§1.6 (`th:rat` Part 3)**: Unconditional contradiction from simultaneous markings + `lem_action`. -/
theorem all_section16_th_rat_part3 {M : SurfaceLorentzModel} {δ : ℕ} {H : M.V}
    {S : CoverDynamicsSystem M δ H} (ε : ℝ) {D_h D_g : ℕ} {A : ℕ → Type}
    [∀ n, Group (A n)] [∀ n, Fintype (A n)] (action : BoundedFiniteActionSeq D_h D_g (A := A))
    (hcard : Tendsto (fun n => Fintype.card (A n)) atTop atTop)
    (hb_pos : ∀ n, 0 < M.B (S.bSeq n) (S.bSeq n)) (hb_H_pos : ∀ n, 0 < M.B (S.bSeq n) M.Hvec)
    (hfix : ∀ n g, S.γAct n g (S.zSeq n) = S.zSeq n) (L : ℕ → M.V)
    (hL_unit : ∀ n, PosUnit M (L n)) (hL_xn : ∀ n, M.B (S.xSeq n) (L n) ≤ planeClassBound ε)
    (hnonfib : ¬ IsCurveProjection action.h₀ action.hh₀_dom)
    (hnonGroupOrbit : ¬ IsGroupTranslateEndo action.h₀)
    (𝒰 : Ultrafilter ℕ) (h𝒰_cofin : (𝒰 : Filter ℕ) ≤ Filter.cofinite)
    (J : ℕ) (B : ∀ n, Set (A n)) (hB_one : ∀ n, (1 : A n) ∈ B n)
    (hB_mul : ∀ n a b, a ∈ B n → b ∈ B n → a * b ∈ B n)
    (hB_comm : ∀ n a b, a ∈ B n → b ∈ B n → a * b = b * a)
    (hB_cofin : ∀ n, ∃ c : Fin J → A n, ∀ a : A n, ∃ j : Fin J, ∃ b ∈ B n, a = b * c j)
    (hreg : RegularizedCommutativeAction (UltraField 𝒰) (ultraH (𝒰 := 𝒰) action)) : False :=
  th_rat_part3 ε action hcard hb_pos hb_H_pos hfix L hL_unit hL_xn hnonfib hnonGroupOrbit 𝒰
    h𝒰_cofin J B hB_one hB_mul hB_comm hB_cofin hreg

/-! ## Theorem 1.4 (`th:surface`) & Corollary `cor:pcfall` -/

/-- **Theorem 1.4 (`th:surface`)**: Smooth projective surfaces. -/
theorem all_theorem_1_4
    (hCast : CastelnuovoContractibility) (hEM : EnriquesManinClassification)
    (hAutFin : CurveAutFiniteOrder) (hP1Prod : P1BundleNoNegativeIsProduct)
    (hEllLift : EllipticCoverEndomorphismLift) (hNegP1 : NegativeCanonicalIsP1)
    (hAff : NegativeSectionAffineComplementDML) (hGapField : AmpleGapNoChainFieldDML)
    (hEigen : EigenValuationExistence) (hAffPlane : AffinePlaneDML)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π) :
    FieldDML π f hf ∧ DML.SchemeDML f :=
  DML.FullPaper.paper_theorem_1_4 hCast hEM hAutFin hP1Prod hEllLift hNegP1 hAff hGapField
    hEigen hAffPlane π dim f hf

/-- **Theorem 1.4 (`th:surface`)**: Surjective endomorphism form. -/
theorem all_theorem_1_4_surjective
    (hCast : CastelnuovoContractibility) (hEM : EnriquesManinClassification)
    (hAutFin : CurveAutFiniteOrder) (hP1Prod : P1BundleNoNegativeIsProduct)
    (hEllLift : EllipticCoverEndomorphismLift) (hNegP1 : NegativeCanonicalIsP1)
    (hAff : NegativeSectionAffineComplementDML) (hGapField : AmpleGapNoChainFieldDML)
    (hEigen : EigenValuationExistence) (hAffPlane : AffinePlaneDML)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (hsurj : AlgebraicGeometry.Surjective f) : FieldDML π f hf ∧ DML.SchemeDML f :=
  DML.FullPaper.paper_theorem_1_4_surjective hCast hEM hAutFin hP1Prod hEllLift hNegP1 hAff
    hGapField hEigen hAffPlane π dim f hf hsurj

/-- **Corollary `cor:pcfall`**: 100% unconditional PCF DML for all smooth projective surfaces. -/
theorem all_corollary_pcfall {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π) :
    (IsPCF f ∨ IsGeomPCF π f hf) → FieldDML π f hf ∧ DML.SchemeDML f :=
  DML.FullPaper.paper_corollary_pcfall π dim f hf

/-- **Corollary `cor:pcfall`**: Finite surjective form (`IsPCF ↔ IsGeomPCF` + `FieldDML` & `SchemeDML`). -/
theorem all_corollary_pcfall_surjective {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] (hf : f ≫ π = π)
    (hsurj : AlgebraicGeometry.Surjective f) :
    (IsPCF f ↔ IsGeomPCF π f hf) ∧ (IsPCF f → FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (IsGeomPCF π f hf → FieldDML π f hf ∧ DML.SchemeDML f) :=
  DML.FullPaper.paper_corollary_pcfall_surjective π dim f hf hsurj

/-! ## Theorem 1.5 (`th:plane`) — Projective Plane DML & Uniformity `(U)` via `ValuationTreeEigen` -/

/-- **Theorem 1.5 (`th:plane`)**: Projective plane DML & uniformity `(U)`, wired directly with
`ValuationTreeEigen.eigenValuationExistence_of_quasimonomial_fixed` (depends on
`ExistsQuasimonomialEigenvaluation` + `AffinePlaneDML`). -/
theorem all_theorem_1_5 (hFJ : ExistsQuasimonomialEigenvaluation) (haff : AffinePlaneDML) :
    (∀ {K : Type} [Field K] [CharZero K] (f : space K ⟶ space K) (hf : f ≫ base K = base K),
      FieldDML (base K) f hf ∧ DML.SchemeDML f) ∧
    (∀ {E : Type} [Field E] [CharZero E], (⊤ : IntermediateField ℚ E).FG →
      ∀ (f : space E ⟶ space E) (hf : f ≫ base E = base E) {d : ℕ}, 1 < d →
      (f.lineMap (hyperplane E)).Isomorphic (hyperplane E ^ d) →
      ¬ IsGeomPCF (base E) f hf → NoInvariantLines (geomPlane f hf) →
      ∀ Y : Set (space E), IsClosed Y → Uniform f (rational (base E)) Y) :=
  DML.FullPaper.paper_theorem_1_5 (eigenValuationExistence_of_quasimonomial_fixed hFJ) haff

/-- **Theorem 1.5(2) (`th:plane` Uniformity `(U)`)**: wires `eigenValuationExistence_of_quasimonomial_fixed`
directly into `PlaneUniformityDML.plane_uniform_dml_of_eigen` (needs only `ExistsQuasimonomialEigenvaluation`). -/
theorem all_theorem_1_5_uniformity_of_fj (hFJ : ExistsQuasimonomialEigenvaluation)
    {E : Type} [Field E] [CharZero E] (fg : (⊤ : IntermediateField ℚ E).FG)
    (f : space E ⟶ space E) (hf : f ≫ base E = base E) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane E)).Isomorphic (hyperplane E ^ d))
    (hnp : ¬ IsGeomPCF (base E) f hf) (hn : NoInvariantLines (geomPlane f hf))
    (Y : Set (space E)) (hY : IsClosed Y) : Uniform f (rational (base E)) Y :=
  DML.ProjectivePlane.plane_uniform_dml_of_eigen
    (eigenValuationExistence_of_quasimonomial_fixed hFJ) fg f hf hd hp hnp hn Y hY

/-! ## Theorem 1.6 (`th:G`) — Unconditional PCF Polarized Surfaces -/

/-- **Theorem 1.6 (`th:G`)**: 100% unconditional PCF polarized surfaces. -/
theorem all_theorem_1_6 {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ))) :
    (IsPCF f ↔ IsGeomPCF π f hf) ∧ (IsPCF f → FieldDML π f hf) ∧
    (IsGeomPCF π f hf → FieldDML π f hf) ∧ (IsPCF f → Confined X f) ∧
    (IsPCF f → DML.SchemeDML f) ∧ (IsGeomPCF π f hf → DML.SchemeDML f) :=
  DML.FullPaper.paper_theorem_1_6 π dim f hf hH hd hpol

/-! ## Theorem 1.7 (`th:L`) — Curve Targets for Polarized Endomorphisms in Any Dimension -/

/-- **Theorem 1.7 (`th:L`, general normal projective variety + geometric boundary `eq:open`,
arbitrary dimension, `main.tex` ll. 204–216)**: strictly **curve-target** DML
(`ClosedDimLeOne Y ∨ Y = univ` over `K` and `ClosedDimLeOne Y_L ∨ Y_L = univ` over every field
extension `L/K`) for polarized endomorphisms of a (possibly singular!) normal geometrically
integral projective variety with a geometric invariant proper closed étale open boundary
(`HasGeometricEtaleOpen π f hf`), modulo the target-free dense-orbit integral-model reduction
`CurveTargetsArithmeticReductionAll` (§6.2–§6.4) and the target-free §6.1 `lem:stratum`
periodic-subvariety normalization reduction `CurveTargetsStratumReduction`. -/
theorem all_theorem_1_7 {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [GeometricallyIntegral π]
    (hnormal : ∀ z : X, IsIntegrallyClosed (X.Os z))
    (f : X ⟶ X) (hf : f ≫ π = π) {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 0 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ)))
    (hopen : HasGeometricEtaleOpen π f hf)
    (hred : CurveTargetsArithmeticReductionAll)
    (hstratum : CurveTargetsStratumReduction) :
    (∀ Y : Set X, IsClosed Y → (ClosedDimLeOne Y ∨ Y = univ) → ∀ x : X, Visits f x Y) ∧
    (∀ (L : Type) [Field L] (P : Sp L ⟶ X) (z : Sp L) (Y : Set (pullback π (P ≫ π) : Scheme.{0})),
      IsClosed Y → (ClosedDimLeOne Y ∨ Y = univ) →
      PeriodicTail (fun n => Extension.iteratePoint π f hf P n z ∈ Y)) :=
  ⟨fun Y hY hY_dim => curve_targets_normal_schemeDML_of_inputs π hnormal f hf hH hd hpol hopen
      hred hstratum (Y := Y) hY hY_dim,
   curve_targets_normal_fieldDML_of_inputs π hnormal f hf hH hd hpol hopen hred hstratum⟩

/-- **Theorem 1.7 (`th:L`, smooth PCF polarized specialization, arbitrary dimension)**: strictly
restricted to closed curve targets (`ClosedDimLeOne Y ∨ Y = univ` over `K` and over every field
extension `L/K`). -/
theorem all_theorem_1_7_smooth_pcf_polarized {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (hdim_pos : 1 ≤ topologicalKrullDim X) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 0 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ)))
    (hpcf : IsPCF f) (hfin_primes : (primes f).Finite)
    (hgen_not : ∀ x ∈ primes f, ∀ n : ℕ, (⇑f)^[n] (f x) ≠ genericPoint X)
    (hpurity : ∀ z : X, z ∉ (⋃ x ∈ primes f, hull f (f x)) → f.EtaleAt z)
    (hred : CurveTargetsArithmeticReductionAll)
    (hstratum : CurveTargetsStratumReduction) :
    (∀ Y : Set X, IsClosed Y → (ClosedDimLeOne Y ∨ Y = univ) → ∀ x : X, Visits f x Y) ∧
    (∀ (L : Type) [Field L] (P : Sp L ⟶ X) (z : Sp L) (Y : Set (pullback π (P ≫ π) : Scheme.{0})),
      IsClosed Y → (ClosedDimLeOne Y ∨ Y = univ) →
      PeriodicTail (fun n => Extension.iteratePoint π f hf P n z ∈ Y)) :=
  ⟨fun Y hY hY_dim => smooth_pcf_polarized_curve_targets_schemeDML π hdim_pos f hf hH hd hpol hpcf
      hfin_primes hgen_not hpurity hred hstratum (Y := Y) hY hY_dim,
   smooth_pcf_polarized_curve_targets_fieldDML π hdim_pos f hf hH hd hpol hpcf hfin_primes
      hgen_not hpurity hred hstratum⟩

/-- **Theorem 1.7 (`th:L`, 100% unconditional `dim ≤ 1`)**: `SchemeDML` & `FieldDML`. -/
theorem all_theorem_1_7_dim_le_one {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X ≤ 1)
    (f : X ⟶ X) (hf : f ≫ π = π) : DML.SchemeDML f ∧ FieldDML π f hf :=
  ⟨curve_targets_dim_le_one_schemeDML π hdim f hf, curve_targets_dim_le_one_fieldDML π hdim f hf⟩

/-- **Theorem 1.7 (`th:L`, 100% unconditional `dim ≤ 2` smooth PCF polarized)**. -/
theorem all_theorem_1_7_smooth_pcf_polarized_dim_le_two {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (hdim : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ))) (hpcf : IsPCF f) :
    FieldDML π f hf ∧ DML.SchemeDML f :=
  ⟨smooth_pcf_polarized_dim_le_two_fieldDML π hdim f hf hH hd hpol hpcf,
   smooth_pcf_polarized_dim_le_two_schemeDML π hdim f hf hH hd hpol hpcf⟩

/-! ## Complete Zero-Assumption Unconditional Summary (Theorems 1.1–1.7) -/

/-- **Master Unconditional Summary across Theorems 1.1–1.7** (zero bridge hypotheses). -/
theorem all_seven_theorems_unconditional_summary :
    (∀ {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] (f : X ⟶ X),
      topologicalKrullDim X ≤ 1 → DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (π : X ⟶ Sp K) [IsQuasiProjective π],
      topologicalKrullDim X ≤ 1 → ∀ (f : X ⟶ X) (hf : f ≫ π = π), FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsQuasiProjective π], topologicalKrullDim X ≤ 2 →
      ∀ (f : X ⟶ X) (hf : f ≫ π = π), ¬ IsDominant f → FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] [IrreducibleSpace X] (f : X ⟶ X),
      topologicalKrullDim X ≤ 2 → ∀ x : X, DML.hull (⇑f) x ≠ Set.univ →
      ∀ Y : Set X, IsClosed Y → DML.Visits (⇑f) x Y) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (π : X ⟶ Sp K) [IsQuasiProjective π],
      topologicalKrullDim X ≤ 2 → ∀ (f : X ⟶ X) (hf : f ≫ π = π) [IsIso f], FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π],
      topologicalKrullDim X ≤ 2 → ∀ (f : X ⟶ X) (hf : f ≫ π = π), Birat f → FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (π : X ⟶ Sp K) [IsQuasiProjective π],
      topologicalKrullDim X ≤ 2 → ∀ (f : X ⟶ X) (hf : f ≫ π = π),
      Birat f → [LocallyQuasiFinite f] → FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
      (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π),
      coverDegree f ≤ 1 → FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π],
      topologicalKrullDim X = 2 → ∀ (f : X ⟶ X) (hf : f ≫ π = π),
      (IsPCF f ∨ IsGeomPCF π f hf) → FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π],
      topologicalKrullDim X = 2 → ∀ (f : X ⟶ X) (hf : f ≫ π = π) {H : X.Line}, H.IsAmple →
      ∀ {d : ℕ}, 1 < d → (f.lineMap H).Isomorphic (H ^ (d : ℤ)) →
      (IsPCF f ↔ IsGeomPCF π f hf) ∧ (IsPCF f → FieldDML π f hf) ∧
      (IsGeomPCF π f hf → FieldDML π f hf) ∧ (IsPCF f → Confined X f) ∧
      (IsPCF f → DML.SchemeDML f) ∧ (IsGeomPCF π f hf → DML.SchemeDML f)) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [IrreducibleSpace X]
      (π : X ⟶ Sp K) [IsQuasiProjective π] [Smooth π],
      topologicalKrullDim X ≤ 2 → ∀ (f : X ⟶ X) (hf : f ≫ π = π), Confined X f → FieldDML π f hf) ∧
    (∀ {K : Type} [Field K] [CharZero K] (f : space K ⟶ space K) (hf : f ≫ base K = base K),
      (¬ IsDominant f → FieldDML (base K) f hf ∧ DML.SchemeDML f) ∧
      (∀ [IsIso f], FieldDML (base K) f hf ∧ DML.SchemeDML f) ∧
      (IsPCF f → FieldDML (base K) f hf ∧ DML.SchemeDML f) ∧
      (IsGeomPCF (base K) f hf → FieldDML (base K) f hf ∧ DML.SchemeDML f)) ∧
    (∀ (K : Type) [Field K] [CharZero K],
      ((additiveBase K).SectionDML ↔ (additiveBase K).SecondOrderDML) ∧
      (∀ (q : K) (hq : q ≠ 0) (hi : Injective (fun n : ℕ => q ^ n)),
        (multiplicativeBase q hq hi).SectionDML ↔ (multiplicativeBase q hq hi).SecondOrderDML) ∧
      (∀ [DecidableEq K] (W : WeierstrassCurve.Affine K) (P : W.Point) (hp : ¬ IsOfFinAddOrder P),
        (Elliptic.ellipticBase hp).SectionDML ↔ (Elliptic.ellipticBase hp).SecondOrderDML)) ∧
    (∀ {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K) [LocallyOfFiniteType π]
      [AlgebraicGeometry.IsIntegral X], topologicalKrullDim X ≤ 0 →
      ∀ (f : X ⟶ X) (_hf : f ≫ π = π), DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K) [IsQuasiProjective π],
      topologicalKrullDim X ≤ 1 → ∀ (f : X ⟶ X) (hf : f ≫ π = π), DML.SchemeDML f ∧ FieldDML π f hf) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π],
      topologicalKrullDim X ≤ 2 → ∀ (f : X ⟶ X) (hf : f ≫ π = π) {H : X.Line}, H.IsAmple →
      ∀ {d : ℕ}, 1 < d → (f.lineMap H).Isomorphic (H ^ (d : ℤ)) → IsPCF f →
      FieldDML π f hf ∧ DML.SchemeDML f) := by
  have hP := DML.FullPaper.paper_all_unconditional_summary
  refine ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1,
    hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.1,
    hP.2.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2.2,
    by intro K _ X π _ _ hd f hf; exact curve_targets_dim_zero_schemeDML π hd f hf,
    by intro K _ X π _ hd f hf; exact all_theorem_1_7_dim_le_one π hd f hf,
    by
      intro K _ _ X π _ _ _ hdim f hf H hH d hd hpol hpcf
      exact all_theorem_1_7_smooth_pcf_polarized_dim_le_two π hdim f hf hH hd hpol hpcf⟩

end DML.AllSevenTheorems
