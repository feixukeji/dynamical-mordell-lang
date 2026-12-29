import SurfaceStatement
import BiratReduction
import BiratStatement
import Normalize
import FieldDescent
import ProjectiveDML
import AbsoluteDML
import OpenSurfaceReduction
import BiratMorphismDML
import Rapid
import ExpandingRationalDML
import EqualDegreeDML
import SkewLinearDML
import SkewLinearRecurrence
import SmoothProjectiveSurfaceDML
import PlaneUniformityDML
import PCFSurfaceDML

/-!
# Theorem 1.1 (`th:qp`): Dynamical Mordell–Lang for Quasi-Projective Surfaces

Master assembly of **Theorem 1.1** (endomorphism DML for arbitrary quasi-projective surfaces
in characteristic zero — possibly singular, nonnormal, reducible, non-reduced, and not
necessarily dominant), cleanly reducing via finitely generated descent, integral component
reduction, finite normalization, and the generic-degree dichotomy `coverDegree f = 1 ↔ Birat f`
to:
- **Theorem 1.2** (`BiratMorphismDML`): birational self-morphisms of quasi-projective surfaces;
- **Theorem 1.3(1)–(4)** (`Rapid`, `ExpandingRationalDML`, `EqualDegreeDML`, `SkewLinearDML`,
  `SkewLinearRecurrence`): dominant rational self-maps of projective surfaces;
- **Theorem 1.4** (`SmoothProjectiveSurfaceDML`): smooth projective surfaces;
- **Theorem 1.5** (`PlaneUniformityDML`, incl. `AffinePlaneDML`): the projective and affine plane;
- All unconditional subcases (dimension `≤ 1`, non-dominant, automorphisms, projective
  birational, quasi-finite birational, bounded-growth birational, smooth projective degree `≤ 1`,
  smooth projective PCF, quasi-projective smooth confined, and `ℙ²` / invariant-boundary `U ⊂ ℙ²`).
-/

@[expose] public noncomputable section

namespace DML.QuasiProjectiveSurface

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter Function TopologicalSpace Topology
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML DML.OpenSurface DML.Ramification DML.HeightGrowth DML.ExpandingRational DML.EqualDegree
open DML.Rapid DML.Skew DML.Surface DML.ProjectivePlane DML.PCF DML.Graph

attribute [local instance] integral

/-! ## Part 1: Generic-Degree Dichotomy and Unconditional `FieldDML` Transfer -/
section DegreeAndTransfer

/-- For any finite dominant morphism `f : X ⟶ Y` between integral schemes, `Birat f` forces `coverDegree f = 1`. -/
theorem coverDegree_eq_one_of_birat {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (f : X ⟶ Y) (hf : Birat f) [IsFinite f] [IsDominant f] : coverDegree f = 1 := by
  let _ := f.mapFn.toAlgebra
  have hg : IsFinite (Sp.map f.mapFn) :=
    MorphismProperty.of_isPullback (DML.Ramification.generic_square f) (inferInstance : IsFinite f)
  have : Module.Finite Y.Fn X.Fn := (IsFinite.SpecMap_iff _).mp hg
  unfold coverDegree
  let lin : Y.Fn ≃ₗ[Y.Fn] X.Fn := LinearEquiv.ofBijective (Algebra.ofId Y.Fn X.Fn) hf.bijective_mapFn
  rw [lin.symm.finrank_eq, Module.finrank_self]

/-- For any separated locally-of-finite-type finite dominant morphism `f : X ⟶ Y` between
integral schemes, `coverDegree f = 1 ↔ Birat f`. -/
theorem coverDegree_eq_one_iff_birat {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (f : X ⟶ Y) [IsFinite f] [IsDominant f] [LocallyOfFiniteType f] [IsSeparated f] :
    coverDegree f = 1 ↔ Birat f := by
  constructor
  · intro hdeg
    let _ := f.mapFn.toAlgebra
    have hg : IsFinite (Sp.map f.mapFn) :=
      MorphismProperty.of_isPullback (DML.Ramification.generic_square f) (inferInstance : IsFinite f)
    have : Module.Finite Y.Fn X.Fn := (IsFinite.SpecMap_iff _).mp hg
    have hd : Module.finrank Y.Fn X.Fn = 1 := le_antisymm hdeg.le Module.finrank_pos
    exact birat_iff_bijective_mapFn.mpr (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd)
  · exact fun hf => coverDegree_eq_one_of_birat f hf

/-- For any separated locally-of-finite-type finite dominant morphism `f : X ⟶ Y` between
integral schemes, `1 < coverDegree f ↔ ¬ Birat f`. -/
theorem one_lt_coverDegree_iff_not_birat {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (f : X ⟶ Y) [IsFinite f] [IsDominant f] [LocallyOfFiniteType f] [IsSeparated f] :
    1 < coverDegree f ↔ ¬ Birat f := by
  let _ := f.mapFn.toAlgebra
  have hg : IsFinite (Sp.map f.mapFn) :=
    MorphismProperty.of_isPullback (DML.Ramification.generic_square f) (inferInstance : IsFinite f)
  have : Module.Finite Y.Fn X.Fn := (IsFinite.SpecMap_iff _).mp hg
  have hpos : 0 < coverDegree f := by
    unfold coverDegree
    have : Nontrivial X.Fn := inferInstance
    exact Module.finrank_pos
  rw [← coverDegree_eq_one_iff_birat f]; omega

private theorem iteratePoint_succ {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (f : X ⟶ X) (hf : f ≫ π = π) (P : Sp L ⟶ X) (n : ℕ) :
    Extension.iteratePoint π f hf P (n + 1) =
      Extension.iteratePoint π f hf P n ≫ Extension.baseMap π f hf (P ≫ π) := by
  apply pullback.hom_ext
  · simp only [Extension.iteratePoint, Extension.baseMap, pullback.lift_fst, Category.assoc,
      pullback.lift_fst_assoc, morphismIterate]
  · simp only [Extension.iteratePoint, Extension.baseMap, Category.assoc, pullback.lift_snd]

/-- Pullback pasting along a base-preserving morphism `τ : X' ⟶ X` (`τ ≫ π = π'`) over `Sp K`:
the induced map `pullback π' e ⟶ pullback π e` forms a pullback square with `τ`. -/
theorem isPullback_baseChange_lift {K L : Type} [Field K] [Field L] {X' X : Scheme.{0}}
    (π' : X' ⟶ Sp K) (π : X ⟶ Sp K) (τ : X' ⟶ X) (hτ : τ ≫ π = π') (e : Sp L ⟶ Sp K) :
    IsPullback (pullback.fst π' e)
      (pullback.lift (pullback.fst π' e ≫ τ) (pullback.snd π' e)
        (by rw [Category.assoc, hτ, pullback.condition]))
      τ (pullback.fst π e) := by
  let q : (pullback π' e : Scheme.{0}) ⟶ (pullback π e : Scheme.{0}) :=
    pullback.lift (pullback.fst π' e ≫ τ) (pullback.snd π' e)
      (by rw [Category.assoc, hτ, pullback.condition])
  have hw : pullback.fst π' e ≫ τ = q ≫ pullback.fst π e := (pullback.lift_fst _ _ _).symm
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
    (fun s => pullback.lift s.fst (s.snd ≫ pullback.snd π e) (by
      rw [← hτ, ← Category.assoc, s.condition, Category.assoc, pullback.condition, Category.assoc]))
    (fun s => pullback.lift_fst _ _ _)
    (fun s => pullback.hom_ext
      (by rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, s.condition])
      (by
        have hq2 : q ≫ pullback.snd π e = pullback.snd π' e := pullback.lift_snd _ _ _
        rw [Category.assoc, hq2]; exact pullback.lift_snd _ _ _))
    (fun s m hm1 hm2 => pullback.hom_ext (hm1.trans (pullback.lift_fst _ _ _).symm)
      (by
        have h1 : m ≫ pullback.snd π' e = m ≫ (q ≫ pullback.snd π e) := by rw [pullback.lift_snd]
        rw [h1, ← Category.assoc, hm2]
        exact (pullback.lift_snd _ _ _).symm)))

/-- `SchemeDML` ascends along any finite surjective semiconjugacy `f' ≫ τ = τ ≫ f`. -/
theorem schemeDML_of_finite_surjective_semiconj {X' X : Scheme.{0}}
    (τ : X' ⟶ X) [IsFinite τ] [AlgebraicGeometry.Surjective τ]
    (f' : X' ⟶ X') (f : X ⟶ X) (hcomm : f' ≫ τ = τ ≫ f)
    (hf' : DML.SchemeDML f') : DML.SchemeDML f :=
  schemeDML_of_finite_surjective_cover τ f' f hcomm hf'

/-- `FieldDML` descends along any finite surjective semiconjugacy `f' ≫ τ = τ ≫ f` over `Sp K`. -/
theorem fieldDML_of_finite_surjective_cover {K : Type} [Field K]
    {X' X : Scheme.{0}} (π' : X' ⟶ Sp K) (π : X ⟶ Sp K)
    (τ : X' ⟶ X) [IsFinite τ] [AlgebraicGeometry.Surjective τ] (hτ : τ ≫ π = π')
    (f' : X' ⟶ X') (f : X ⟶ X) (hf' : f' ≫ π' = π') (hf : f ≫ π = π)
    (hcomm : f' ≫ τ = τ ≫ f) (hDML : FieldDML π' f' hf') :
    FieldDML π f hf := by
  apply FieldDML.of_extension
  intro L _ e
  let f'_L := Extension.baseMap π' f' hf' e
  let f_L := Extension.baseMap π f hf e
  have hsq := isPullback_baseChange_lift π' π τ hτ e
  let q : (pullback π' e : Scheme.{0}) ⟶ (pullback π e : Scheme.{0}) :=
    pullback.lift (pullback.fst π' e ≫ τ) (pullback.snd π' e)
      (by rw [Category.assoc, hτ, pullback.condition])
  have hq_fin : IsFinite q := MorphismProperty.of_isPullback hsq inferInstance
  have hq_surj : AlgebraicGeometry.Surjective q := MorphismProperty.of_isPullback hsq inferInstance
  have hcomm_L : f'_L ≫ q = q ≫ f_L := by
    have hf'_fst : f'_L ≫ pullback.fst π' e = pullback.fst π' e ≫ f' := pullback.lift_fst _ _ _
    have hf'_snd : f'_L ≫ pullback.snd π' e = pullback.snd π' e := pullback.lift_snd _ _ _
    have hf_fst : f_L ≫ pullback.fst π e = pullback.fst π e ≫ f := pullback.lift_fst _ _ _
    have hf_snd : f_L ≫ pullback.snd π e = pullback.snd π e := pullback.lift_snd _ _ _
    have hq_fst : q ≫ pullback.fst π e = pullback.fst π' e ≫ τ := pullback.lift_fst _ _ _
    have hq_snd : q ≫ pullback.snd π e = pullback.snd π' e := pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · calc (f'_L ≫ q) ≫ pullback.fst π e = (f'_L ≫ pullback.fst π' e) ≫ τ := by rw [Category.assoc, hq_fst, ← Category.assoc]
        _ = (pullback.fst π' e ≫ τ) ≫ f := by rw [hf'_fst, Category.assoc, hcomm, ← Category.assoc]
        _ = (q ≫ f_L) ≫ pullback.fst π e := by rw [← hq_fst, Category.assoc, ← hf_fst, ← Category.assoc]
    · calc (f'_L ≫ q) ≫ pullback.snd π e = f'_L ≫ pullback.snd π' e := by rw [Category.assoc, hq_snd]
        _ = (q ≫ f_L) ≫ pullback.snd π e := by rw [hf'_snd, ← hq_snd, Category.assoc, hf_snd]
  exact schemeDML_of_finite_surjective_cover q f'_L f_L hcomm_L
    (FieldDML.scheme_change (.of_hasPullback ..) (Extension.over π' f' hf' e)
      (Extension.square π' f' hf' e).w.symm hDML)

/-- `FieldDML` descends along any open immersion `j : U ⟶ S` carrying a commuting endomorphism
`fU ≫ j = j ≫ fS` (e.g., `𝔸² ⊂ ℙ²` or any open subvariety with regular ambient extension). -/
theorem fieldDML_of_open_immersion_restriction {K : Type} [Field K]
    {U S : Scheme.{0}} (πU : U ⟶ Sp K) (πS : S ⟶ Sp K)
    (j : U ⟶ S) [IsOpenImmersion j] (hj : j ≫ πS = πU)
    (fU : U ⟶ U) (fS : S ⟶ S) (hfU : fU ≫ πU = πU) (hfS : fS ≫ πS = πS)
    (hcomm : fU ≫ j = j ≫ fS)
    (hDML : FieldDML πS fS hfS) :
    FieldDML πU fU hfU := by
  intro L _ P z Y hY
  let P_S : Sp L ⟶ S := P ≫ j
  let e : Sp L ⟶ Sp K := P ≫ πU
  let eS : Sp L ⟶ Sp K := P_S ≫ πS
  have hPS_e : P_S ≫ πS = e := by dsimp [P_S, e]; rw [Category.assoc, hj]
  have hsq := isPullback_baseChange_lift πU πS j hj e
  let j₀ : (pullback πU e : Scheme.{0}) ⟶ (pullback πS e : Scheme.{0}) :=
    pullback.lift (pullback.fst πU e ≫ j) (pullback.snd πU e)
      (by rw [Category.assoc, hj, pullback.condition])
  have hj₀_open : IsOpenImmersion j₀ := MorphismProperty.of_isPullback hsq inferInstance
  let eIso : (pullback πS e : Scheme.{0}) ≅ (pullback πS eS : Scheme.{0}) :=
    { hom := pullback.lift (pullback.fst πS e) (pullback.snd πS e) (by rw [pullback.condition]; exact congrArg _ hPS_e.symm)
      inv := pullback.lift (pullback.fst πS eS) (pullback.snd πS eS) (by rw [pullback.condition]; exact congrArg (pullback.snd πS eS ≫ ·) hPS_e)
      hom_inv_id := by apply pullback.hom_ext <;> simp [pullback.lift_fst, pullback.lift_snd]
      inv_hom_id := by apply pullback.hom_ext <;> simp [pullback.lift_fst, pullback.lift_snd] }
  let j_L : (pullback πU e : Scheme.{0}) ⟶ (pullback πS eS : Scheme.{0}) := j₀ ≫ eIso.hom
  have : IsIso eIso.hom := Iso.isIso_hom eIso
  have : IsOpenImmersion eIso.hom := MorphismProperty.of_isIso (@IsOpenImmersion) eIso.hom
  have hjL_open : IsOpenImmersion j_L :=
    MorphismProperty.comp_mem (W := @IsOpenImmersion) j₀ eIso.hom hj₀_open this
  let Z : Set (pullback πS eS : Scheme.{0}) := closure ((⇑j_L) '' Y)
  have hZ_pre : (⇑j_L) ⁻¹' Z = Y := by
    have h1 := j_L.isOpenEmbedding.isEmbedding.isInducing.closure_eq_preimage_closure_image (s := Y)
    rw [hY.closure_eq] at h1; exact h1.symm
  have hjL_fst : j_L ≫ pullback.fst πS eS = pullback.fst πU e ≫ j := by
    dsimp [j_L, eIso]; rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
  have hjL_snd : j_L ≫ pullback.snd πS eS = pullback.snd πU e := by
    dsimp [j_L, eIso]; rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
  have hcomm_L : Extension.baseMap πU fU hfU e ≫ j_L = j_L ≫ Extension.baseMap πS fS hfS eS := by
    have hfU_fst : Extension.baseMap πU fU hfU e ≫ pullback.fst πU e = pullback.fst πU e ≫ fU :=
      pullback.lift_fst _ _ _
    have hfU_snd : Extension.baseMap πU fU hfU e ≫ pullback.snd πU e = pullback.snd πU e :=
      pullback.lift_snd _ _ _
    have hfS_fst : Extension.baseMap πS fS hfS eS ≫ pullback.fst πS eS = pullback.fst πS eS ≫ fS :=
      pullback.lift_fst _ _ _
    have hfS_snd : Extension.baseMap πS fS hfS eS ≫ pullback.snd πS eS = pullback.snd πS eS :=
      pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · calc (Extension.baseMap πU fU hfU e ≫ j_L) ≫ pullback.fst πS eS
          = (pullback.fst πU e ≫ fU) ≫ j := by rw [Category.assoc, hjL_fst, ← Category.assoc, hfU_fst]
        _ = (j_L ≫ pullback.fst πS eS) ≫ fS := by rw [Category.assoc, hcomm, ← Category.assoc, ← hjL_fst]
        _ = (j_L ≫ Extension.baseMap πS fS hfS eS) ≫ pullback.fst πS eS := by
            rw [Category.assoc, ← hfS_fst, ← Category.assoc]
    · calc (Extension.baseMap πU fU hfU e ≫ j_L) ≫ pullback.snd πS eS
          = j_L ≫ pullback.snd πS eS := by rw [Category.assoc, hjL_snd, hfU_snd]
        _ = (j_L ≫ Extension.baseMap πS fS hfS eS) ≫ pullback.snd πS eS := by
            rw [Category.assoc j_L, hfS_snd]
  have hiter : ∀ n : ℕ,
      Extension.iteratePoint πU fU hfU P n ≫ j_L = Extension.iteratePoint πS fS hfS P_S n := by
    intro n; induction n with
    | zero =>
      have h0U1 : Extension.iteratePoint πU fU hfU P 0 ≫ pullback.fst πU e = P :=
        (pullback.lift_fst _ _ _).trans (Category.comp_id P)
      have h0S1 : Extension.iteratePoint πS fS hfS P_S 0 ≫ pullback.fst πS eS = P ≫ j :=
        (pullback.lift_fst _ _ _).trans (Category.comp_id P_S)
      have h0U2 : Extension.iteratePoint πU fU hfU P 0 ≫ pullback.snd πU e = 𝟙 (Sp L) :=
        pullback.lift_snd _ _ _
      have h0S2 : Extension.iteratePoint πS fS hfS P_S 0 ≫ pullback.snd πS eS = 𝟙 (Sp L) :=
        pullback.lift_snd _ _ _
      apply pullback.hom_ext
      · rw [Category.assoc, hjL_fst, ← Category.assoc, h0U1, h0S1]
      · rw [Category.assoc, hjL_snd, h0U2, h0S2]
    | succ n ih =>
      rw [iteratePoint_succ πU fU hfU P n, iteratePoint_succ πS fS hfS P_S n,
        Category.assoc, hcomm_L, ← Category.assoc, ih]
  obtain ⟨p, hp, hper⟩ := hDML L P_S z Z isClosed_closure
  refine ⟨p, hp, ?_⟩
  filter_upwards [hper] with n hn
  have hpt : ∀ m, j_L (Extension.iteratePoint πU fU hfU P m z) = Extension.iteratePoint πS fS hfS P_S m z :=
    fun m => congrArg (fun φ : Sp L ⟶ (pullback πS eS : Scheme.{0}) => φ z) (hiter m)
  have hiff_m : ∀ m, Extension.iteratePoint πS fS hfS P_S m z ∈ Z ↔ Extension.iteratePoint πU fU hfU P m z ∈ Y := by
    intro m; rw [← hpt m, ← Set.mem_preimage, hZ_pre]
  exact (hiff_m (n + p)).symm.trans (hn.trans (hiff_m n))

/-- Restricting an ambient endomorphism `fS : S ⟶ S` that preserves an open subscheme `j : U ⟶ S`
(forward-invariant boundary `S \ U`) to an endomorphism `fU : U ⟶ U` satisfying `fU ≫ j = j ≫ fS`. -/
theorem exists_restriction_of_invariant_open {U S : Scheme.{0}}
    (j : U ⟶ S) [IsOpenImmersion j] (fS : S ⟶ S)
    (hinv : ∀ u : U, ∃ u' : U, fS (j u) = j u') :
    ∃ fU : U ⟶ U, fU ≫ j = j ≫ fS := by
  have hsub : range (j ≫ fS) ⊆ range j := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨u', hu'⟩ := hinv u
    exact ⟨u', by rw [Scheme.Hom.comp_apply, hu']⟩
  let fU : U ⟶ U := IsOpenImmersion.lift j (j ≫ fS) hsub
  exact ⟨fU, IsOpenImmersion.lift_fac j (j ≫ fS) hsub⟩

/-- `FieldDML` transfers from a dominant rational self-map `R` on a smooth projective surface `S`
to any endomorphism `fX : X ⟶ X` on a quasi-projective integral surface `X` whose `L`-orbits
and closed targets are realized by `R` (Section 11.2 model-change transfer). -/
theorem fieldDML_of_dominant_rational_model {K : Type} [Field K] [CharZero K]
    {X S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    (πX : X ⟶ Sp K) (ρS : S ⟶ Sp K) [IsProjective ρS] [Smooth ρS]
    (fX : X ⟶ X) (hfX : fX ≫ πX = πX) (R : EqualDegree.DominantRationalSurfaceMap ρS)
    (hrealize : ∀ (L : Type) [Field L] (P : Sp L ⟶ X) (z : Sp L)
      (Y : Set (pullback πX (P ≫ πX) : Scheme.{0})), IsClosed Y →
      ∃ (e : Sp L ⟶ Sp K) (x₀ : S) (pts : StepByStepOrbit R x₀)
        (PS : ℕ → (Sp L ⟶ S)) (hPS : ∀ n, PS n ≫ ρS = e)
        (_hPS_eq : ∀ n, PS n (Classical.ofNonempty : Sp L) = pts.pts n)
        (YS : Set (pullback ρS e : Scheme.{0})), IsClosed YS ∧
        (∀ n, EqualDegree.stepPoint ρS e (PS n) (hPS n) (Classical.ofNonempty : Sp L) ∈ YS ↔
          Extension.iteratePoint πX fX hfX P n z ∈ Y))
    (hRatDML : RationalFieldDML R) :
    FieldDML πX fX hfX := by
  intro L _ P z Y hY
  obtain ⟨e, x₀, pts, PS, hPS, hPS_eq, YS, hYS_cl, hiff⟩ := hrealize L P z Y hY
  obtain ⟨p, hp, hper⟩ := hRatDML L e x₀ pts PS hPS hPS_eq YS hYS_cl
  refine ⟨p, hp, ?_⟩
  filter_upwards [hper] with n hn
  exact (hiff (n + p)).symm.trans (hn.trans (hiff n))

/-- `DML.SurfaceTheorem` reduces unconditionally to finitely generated characteristic-zero fields
`K / ℚ` via `DML.qp_of_finitely_generated`. -/
theorem surfaceTheorem_of_fg
    (hfg : ∀ (K : Type) [Field K] [CharZero K], (⊤ : IntermediateField ℚ K).FG →
      DML.QuasiProjectiveDML K) :
    DML.SurfaceTheorem := by
  rw [surface_iff_all]
  intro K _ _
  exact qp_of_finitely_generated hfg K

end DegreeAndTransfer

/-! ## Part 2: Unconditional Subcases of Theorem 1.1 (Zero Bridge Hypotheses) -/

section UnconditionalSubcases

/-- **Unconditional (dimension `≤ 1`)**: every endomorphism of any quasi-projective scheme
of Krull dimension `≤ 1` over any characteristic-zero field satisfies `FieldDML` and `SchemeDML`. -/
theorem thm1_1_unconditional_dim_le_one {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsQuasiProjective π]
    (hd : topologicalKrullDim X ≤ 1) (f : X ⟶ X) (hf : f ≫ π = π) :
    FieldDML π f hf ∧ DML.SchemeDML f := by
  have : AlgebraicGeometry.IsNoetherian X := qp_noetherian π
  have hsch : DML.SchemeDML f := expanding_endomorphism_unconditional_curve_scheme_dml hd f
  have hbase : ∀ (L : Type) [Field L] (e : Sp L ⟶ Sp K),
      DML.SchemeDML (Extension.baseMap π f hf e) := by
    intro L _ e
    have := IsQuasiProjective.locallyOfFiniteType π
    have := IsQuasiProjective.of_isPullback (IsPullback.of_hasPullback π e)
    have : AlgebraicGeometry.IsNoetherian (pullback π e : Scheme.{0}) :=
      OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (pullback.snd π e)
    have hdimL : topologicalKrullDim (pullback π e : Scheme.{0}) ≤ 1 :=
      (Extension.dimension π e _ _ (.of_hasPullback ..)).le.trans hd
    exact expanding_endomorphism_unconditional_curve_scheme_dml hdimL (Extension.baseMap π f hf e)
  exact ⟨FieldDML.of_extension π f hf hbase, hsch⟩

/-- **Unconditional (non-dominant)**: every non-dominant endomorphism of an integral
quasi-projective surface (`dim ≤ 2`) satisfies `FieldDML` and `SchemeDML`. -/
theorem thm1_1_unconditional_nondominant {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π]
    (hd : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (hnd : ¬ IsDominant f) :
    FieldDML π f hf ∧ DML.SchemeDML f := by
  have : AlgebraicGeometry.IsNoetherian X := qp_noetherian π
  exact ⟨expanding_endomorphism_unconditional_nondominant_field_dml π hd f hf hnd,
   expanding_endomorphism_unconditional_nondominant_scheme_dml hd f hnd⟩

/-- **Unconditional (automorphisms)**: every automorphism `[IsIso f]` of any quasi-projective
surface (possibly singular, nonnormal, reducible, or non-reduced) over any characteristic-zero
field satisfies `FieldDML` and `SchemeDML`. -/
theorem thm1_1_unconditional_automorphism {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsQuasiProjective π]
    (hd : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π) [IsIso f] :
    FieldDML π f hf ∧ DML.SchemeDML f := by
  have hsch : DML.SchemeDML f := automorphism_surface_dml π hd f hf
  have hbase : ∀ (L : Type) [Field L] (e : Sp L ⟶ Sp K),
      DML.SchemeDML (Extension.baseMap π f hf e) := by
    intro L _ e
    have : CharZero L := charZero_of_injective_ringHom (Sp.pre e).injective
    have := IsQuasiProjective.locallyOfFiniteType π
    have hsq := IsPullback.of_hasPullback π e
    have := IsQuasiProjective.of_isPullback hsq
    have hdimL : topologicalKrullDim (pullback π e : Scheme.{0}) ≤ 2 :=
      (Extension.dimension π e _ _ hsq).le.trans hd
    have hsq_f := Extension.square π f hf e
    have : IsIso (Extension.baseMap π f hf e) := MorphismProperty.of_isPullback hsq_f inferInstance
    exact automorphism_surface_dml (pullback.snd π e) hdimL _ (Extension.over π f hf e)
  exact ⟨FieldDML.of_extension π f hf hbase, hsch⟩

/-- **Unconditional (projective birational)**: every birational endomorphism of any projective
surface (possibly singular, nonnormal, reducible, or non-reduced) over any characteristic-zero
field satisfies `FieldDML` and `SchemeDML`. -/
theorem thm1_1_unconditional_projective_birat {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π]
    (hd : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f) :
    FieldDML π f hf ∧ DML.SchemeDML f :=
  ⟨projective_birat_field_dml π hd f hf hb, projective_birat_dml π hd f hf hb⟩

/-- **Unconditional (quasi-finite birational)**: every locally quasi-finite birational
endomorphism of any quasi-projective surface (`dim ≤ 2`) satisfies `FieldDML` and `SchemeDML`. -/
theorem thm1_1_unconditional_quasiFinite_birat {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsQuasiProjective π]
    (hd : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f)
    [LocallyQuasiFinite f] :
    FieldDML π f hf ∧ DML.SchemeDML f :=
  ⟨quasi_finite_birat_field_dml π hd f hf hb, quasi_finite_birat_dml π hd f hf hb⟩

/-- **Unconditional (Theorem 1.3(4) bounded-growth birational case)**: if a positive iterate
`f^[k]` of a quasi-projective surface endomorphism `f` is conjugate via an isomorphism `e : X ≅ Y`
to an automorphism `g` of a quasi-projective surface `Y` (`dim Y ≤ 2`), then `f` satisfies
both `FieldDML` and `SchemeDML`. -/
theorem thm1_1_unconditional_bounded_growth_birat {K : Type} [Field K] [CharZero K]
    {X Y : Scheme.{0}} (π : X ⟶ Sp K) [IsQuasiProjective π] (q : Y ⟶ Sp K)
    [IsQuasiProjective q] (hdimY : topologicalKrullDim Y ≤ 2)
    (f : X ⟶ X) (hf : f ≫ π = π) (g : Y ⟶ Y) (hg : g ≫ q = q) [IsIso g]
    (e : X ≅ Y) (he : e.hom ≫ q = π) {k : ℕ} (hk : 0 < k)
    (hconj : e.hom ≫ g ≫ e.inv = morphismIterate f k) :
    FieldDML π f hf ∧ DML.SchemeDML f := by
  have hsch : DML.SchemeDML f :=
    bounded_growth_birat_scheme_dml π q hdimY f g hg e hk hconj
  have hinv_conj : e.inv ≫ morphismIterate f k ≫ e.hom = g := by
    rw [← hconj, Category.assoc, ← Category.assoc e.inv e.hom, Iso.inv_hom_id, Category.id_comp,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨?_, hsch⟩
  apply FieldDML.of_extension
  intro L _ u
  have : CharZero L := charZero_of_injective_ringHom (Sp.pre u).injective
  have := IsQuasiProjective.locallyOfFiniteType π
  have hsqX := IsPullback.of_hasPullback π u
  have hsqY := IsPullback.of_hasPullback q u
  have := IsQuasiProjective.of_isPullback hsqX
  have := IsQuasiProjective.of_isPullback hsqY
  have := IsQuasiProjective.locallyOfFiniteType q
  have hdimYL : topologicalKrullDim (pullback q u : Scheme.{0}) ≤ 2 :=
    (Extension.dimension q u _ _ hsqY).le.trans hdimY
  have hgL_iso : IsIso (Extension.baseMap q g hg u) :=
    MorphismProperty.of_isPullback (Extension.square q g hg u) inferInstance
  let eL : (pullback π u : Scheme.{0}) ≅ (pullback q u : Scheme.{0}) :=
    { hom := pullback.lift (pullback.fst π u ≫ e.hom) (pullback.snd π u) (by
        rw [Category.assoc, he, pullback.condition])
      inv := pullback.lift (pullback.fst q u ≫ e.inv) (pullback.snd q u) (by
        rw [Category.assoc, show e.inv ≫ π = q by rw [← he, Iso.inv_hom_id_assoc],
          pullback.condition])
      hom_inv_id := by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
        · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
        · simp only [Category.assoc, pullback.lift_snd, Category.id_comp] }
  have hbase_iter : ∀ (Z : Scheme.{0}) (p : Z ⟶ Sp K) (h : Z ⟶ Z) (hh : h ≫ p = p) (n : ℕ),
      Extension.baseMap p (morphismIterate h n) (iterate_over h p hh n) u =
        morphismIterate (Extension.baseMap p h hh u) n := fun Z p h hh n => by
    induction n with
    | zero =>
      apply pullback.hom_ext
      · simp [Extension.baseMap, morphismIterate]
      · simp [Extension.baseMap, morphismIterate]
    | succ n ih =>
      change Extension.baseMap p (morphismIterate h n ≫ h) _ u =
        morphismIterate (Extension.baseMap p h hh u) n ≫ Extension.baseMap p h hh u
      rw [← ih]
      apply pullback.hom_ext
      · simp only [Extension.baseMap, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      · simp only [Extension.baseMap, Category.assoc, pullback.lift_snd]
  have hconjL : eL.hom ≫ Extension.baseMap q g hg u ≫ eL.inv =
      morphismIterate (Extension.baseMap π f hf u) k := by
    rw [← hbase_iter X π f hf k]; apply pullback.hom_ext
    · have h1 : (eL.hom ≫ Extension.baseMap q g hg u ≫ eL.inv) ≫ pullback.fst π u =
          (eL.hom ≫ pullback.fst q u) ≫ (g ≫ e.inv) := by
        rw [Category.assoc, Category.assoc, pullback.lift_fst, ← Category.assoc]
        simp only [Extension.baseMap, pullback.lift_fst_assoc, Category.assoc]
      rw [h1, pullback.lift_fst, Category.assoc, hconj, Extension.baseMap, pullback.lift_fst]
    · calc (eL.hom ≫ Extension.baseMap q g hg u ≫ eL.inv) ≫ pullback.snd π u
          = eL.hom ≫ (Extension.baseMap q g hg u ≫ pullback.snd q u) := by
              rw [Category.assoc, Category.assoc, pullback.lift_snd]
        _ = pullback.snd π u := by rw [Extension.baseMap, pullback.lift_snd, pullback.lift_snd]
        _ = Extension.baseMap π (morphismIterate f k) (iterate_over f π hf k) u ≫ pullback.snd π u := by
              rw [Extension.baseMap, pullback.lift_snd]
  exact bounded_growth_birat_scheme_dml (pullback.snd π u) (pullback.snd q u) hdimYL
    (Extension.baseMap π f hf u) (Extension.baseMap q g hg u) (Extension.over q g hg u)
    eL hk hconjL

/-- **Unconditional (smooth projective degree `≤ 1`)**: every finite dominant endomorphism of a
smooth projective geometrically integral surface with `coverDegree f ≤ 1` satisfies `FieldDML`
and `SchemeDML`. -/
theorem thm1_1_unconditional_smooth_projective_degree_le_one {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π) (hdeg : coverDegree f ≤ 1) :
    FieldDML π f hf ∧ DML.SchemeDML f := by
  have hF := smooth_projective_surface_degree_le_one_fieldDML π f hf hdeg
  exact ⟨hF, FieldDML.to_scheme π f hf hF⟩

/-- **Unconditional (smooth projective PCF)**: every PCF or geometrically PCF endomorphism of a
smooth projective geometrically integral surface satisfies `FieldDML` and `SchemeDML`. -/
theorem thm1_1_unconditional_smooth_projective_pcf {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π) :
    (IsPCF f → FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (IsGeomPCF π f hf → FieldDML π f hf ∧ DML.SchemeDML f) :=
  ⟨fun h => pcf_all_surfaces_cor π dim f hf (Or.inl h),
   fun h => pcf_all_surfaces_cor π dim f hf (Or.inr h)⟩

/-- **Unconditional (smooth quasi-projective confined)**: every smooth integral quasi-projective
surface endomorphism with confined critical orbits satisfies `FieldDML`. -/
theorem thm1_1_unconditional_smooth_quasiProjective_confined {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [IrreducibleSpace X] (π : X ⟶ Sp K) [IsQuasiProjective π] [Smooth π]
    (hd : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (hc : Confined X f) :
    FieldDML π f hf :=
  confined_surface_fieldDML π hd f hf hc

/-- **Unconditional (`ℙ²` and invariant-boundary open subsets `U ⊂ ℙ²`)**: non-dominant,
isomorphism, degree `≤ 1`, PCF, geometrically PCF, no-exceptional, and degree-2-no-lines
endomorphisms of `ℙ²`, as well as their restrictions to any open `j : U ⟶ ℙ²` whose complement
is forward-invariant, satisfy `FieldDML` and `SchemeDML`. -/
theorem thm1_1_unconditional_plane_cases {K : Type} [Field K] [CharZero K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K) :
    (¬ IsDominant f → FieldDML (base K) f hf ∧ DML.SchemeDML f) ∧
    ((∀ [IsIso f], FieldDML (base K) f hf ∧ DML.SchemeDML f)) ∧
    (([IsFinite f] → [IsDominant f] → coverDegree f ≤ 1 → FieldDML (base K) f hf ∧ DML.SchemeDML f)) ∧
    (IsPCF f → FieldDML (base K) f hf ∧ DML.SchemeDML f) ∧
    (IsGeomPCF (base K) f hf → FieldDML (base K) f hf ∧ DML.SchemeDML f) := by
  refine ⟨fun h => plane_dml_nondominant f hf h,
          fun [IsIso f] => plane_dml_isIso f hf,
          fun [IsFinite f] [IsDominant f] hd => by
            have hF := surface_fieldDML_of_coverDegree_le_one (base K) f hf hd
            exact ⟨hF, FieldDML.to_scheme _ _ _ hF⟩,
          fun h => plane_dml_of_pcf f hf h,
          fun h => plane_dml_of_geomPCF f hf h⟩

/-- **Unconditional (`U ⊂ ℙ²` open restriction with forward-invariant boundary)**:
if `f : ℙ²_K ⟶ ℙ²_K` is any of the unconditional plane cases above (e.g., PCF, non-dominant,
isomorphism, degree `≤ 1`, no exceptional curve, or degree-2 no invariant lines) and preserves
an open subscheme `j : U ⟶ ℙ²_K` (such as `𝔸²_K = ℙ²_K \ L_∞` for a totally invariant line at
infinity), then the restricted endomorphism `fU : U ⟶ U` satisfies `FieldDML` and `SchemeDML`. -/
theorem thm1_1_unconditional_open_plane_restriction {K : Type} [Field K] [CharZero K]
    {U : Scheme.{0}} (πU : U ⟶ Sp K) (j : U ⟶ space K) [IsOpenImmersion j]
    (hj : j ≫ base K = πU) (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    (hinv : ∀ u : U, ∃ u' : U, f (j u) = j u')
    (hF : FieldDML (base K) f hf) :
    ∃ (fU : U ⟶ U) (hfU : fU ≫ πU = πU), fU ≫ j = j ≫ f ∧ FieldDML πU fU hfU := by
  obtain ⟨fU, hcomm⟩ := exists_restriction_of_invariant_open j f hinv
  have hfU : fU ≫ πU = πU := by rw [← hj, ← Category.assoc, hcomm, Category.assoc, hf]
  exact ⟨fU, hfU, hcomm, fieldDML_of_open_immersion_restriction πU (base K) j hj fU f hfU hf hcomm hF⟩

end UnconditionalSubcases

/-! ## Part 3: Reduction to Theorems 1.2, 1.3(1)–(4), 1.4, and 1.5 -/

section ReductionToClassifiedTheorems

/-- **Theorem 1.2 (`th:birmor`) connection**: given `SmoothPicardCompactificationProperty`,
every birational endomorphism of an integral quasi-projective surface (`dim = 2`, possibly
singular or nonnormal) over any characteristic-zero field satisfies `FieldDML` and `SchemeDML`. -/
theorem thm1_1_birat_of_smoothPicard
    (hpic : SmoothPicardCompactificationProperty)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X = 2)
    (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f) :
    FieldDML π f hf ∧ DML.SchemeDML f :=
  ⟨birat_morphism_field_dml_of_smoothPicard hpic π hdim f hf hb,
   birat_morphism_scheme_dml_of_smoothPicard hpic π hdim f hf hb⟩

/-- **Theorem 1.4 (`th:surface`) connection**: given `CastelnuovoContractibility`,
`EnriquesManinClassification`, and `MinimalSurfaceExpandingDML`, every endomorphism of a smooth
projective geometrically integral surface (and any open subscheme whose boundary is
forward-invariant under the lifted endomorphism) satisfies `FieldDML` and `SchemeDML`. -/
theorem thm1_1_smooth_projective_surface
    (hcast : CastelnuovoContractibility) (hEM : EnriquesManinClassification)
    (hmin : MinimalSurfaceExpandingDML)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π) :
    FieldDML π f hf ∧ DML.SchemeDML f :=
  smooth_projective_surface_dml hcast hEM hmin π dim f hf

/-- **Theorem 1.4 (open subsurface with forward-invariant smooth projective compactification)**:
if `j : U ⟶ S` is an open immersion into a smooth projective geometrically integral surface `S`
over `Sp K` whose boundary `S \ U` is forward-invariant under `fS : S ⟶ S`, then the restricted
endomorphism `fU : U ⟶ U` satisfies `FieldDML` and `SchemeDML`. -/
theorem thm1_1_open_in_smooth_projective
    (hcast : CastelnuovoContractibility) (hEM : EnriquesManinClassification)
    (hmin : MinimalSurfaceExpandingDML)
    {K : Type} [Field K] [CharZero K]
    {U S : Scheme.{0}} (πU : U ⟶ Sp K) (πS : S ⟶ Sp K)
    [IsProjective πS] [Smooth πS] [GeometricallyIntegral πS]
    (dimS : topologicalKrullDim S = 2) (j : U ⟶ S) [IsOpenImmersion j] (hj : j ≫ πS = πU)
    (fS : S ⟶ S) (hfS : fS ≫ πS = πS)
    (hinv : ∀ u : U, ∃ u' : U, fS (j u) = j u') :
    ∃ (fU : U ⟶ U) (hfU : fU ≫ πU = πU), fU ≫ j = j ≫ fS ∧
      FieldDML πU fU hfU ∧ DML.SchemeDML fU := by
  obtain ⟨fU, hcomm⟩ := exists_restriction_of_invariant_open j fS hinv
  have hfU : fU ≫ πU = πU := by rw [← hj, ← Category.assoc, hcomm, Category.assoc, hfS]
  have hS := (thm1_1_smooth_projective_surface hcast hEM hmin πS dimS fS hfS).1
  have hU : FieldDML πU fU hfU :=
    fieldDML_of_open_immersion_restriction πU πS j hj fU fS hfU hfS hcomm hS
  exact ⟨fU, hfU, hcomm, hU, FieldDML.to_scheme πU fU hfU hU⟩

/-- **Theorem 1.5 (`th:plane`) connection**: given `EigenValuationExistence` and `AffinePlaneDML`,
every endomorphism of `ℙ²_K` satisfies `FieldDML` and `SchemeDML`, uniformity `(U)` holds over
every finitely generated field `E / ℚ`, and every restriction to an open subscheme `j : U ⟶ ℙ²_K`
with forward-invariant boundary (such as `𝔸²_K = ℙ²_K \ L_∞`) satisfies `FieldDML` and `SchemeDML`. -/
theorem thm1_1_plane_of_eigen_and_affine
    (heigen : EigenValuationExistence) (haff : AffinePlaneDML)
    {K : Type} [Field K] [CharZero K] (f : space K ⟶ space K) (hf : f ≫ base K = base K) :
    FieldDML (base K) f hf ∧ DML.SchemeDML f :=
  plane_dml_of_eigen_and_affine heigen haff f hf

theorem thm1_1_plane_uniform_of_eigen
    (heigen : EigenValuationExistence)
    {E : Type} [Field E] [CharZero E] (fg : (⊤ : IntermediateField ℚ E).FG)
    (f : space E ⟶ space E) (hf : f ≫ base E = base E)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap (hyperplane E)).Isomorphic (hyperplane E ^ d))
    (hnp : ¬ DML.PCF.IsGeomPCF (base E) f hf) (hn : NoInvariantLines (geomPlane f hf)) :
    ∀ Y : Set (space E), IsClosed Y → Uniform f (rational (base E)) Y :=
  plane_uniform_dml_of_eigen heigen fg f hf hd hp hnp hn

theorem thm1_1_open_plane_of_eigen_and_affine
    (heigen : EigenValuationExistence) (haff : AffinePlaneDML)
    {K : Type} [Field K] [CharZero K]
    {U : Scheme.{0}} (πU : U ⟶ Sp K) (j : U ⟶ space K) [IsOpenImmersion j]
    (hj : j ≫ base K = πU) (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    (hinv : ∀ u : U, ∃ u' : U, f (j u) = j u') :
    ∃ (fU : U ⟶ U) (hfU : fU ≫ πU = πU), fU ≫ j = j ≫ f ∧
      FieldDML πU fU hfU ∧ DML.SchemeDML fU := by
  obtain ⟨fU, hfU, hcomm, hU⟩ := thm1_1_unconditional_open_plane_restriction πU j hj f hf hinv
    (plane_dml_of_eigen_and_affine heigen haff f hf).1
  exact ⟨fU, hfU, hcomm, hU, FieldDML.to_scheme πU fU hfU hU⟩

/-- **Theorem 1.3(2) (`λ < δ`) connection**: given `ExpandingRationalBridgeProperty`, every
dominant endomorphism of a smooth projective geometrically integral surface with first dynamical
degree `λ < coverDegree f` satisfies `FieldDML` and `SchemeDML`, and every dominant rational
self-map `R` satisfies `RationalFieldDML R` and `RationalSchemeDML R`. -/
theorem thm1_1_expanding_endomorphism
    (hbridge : ExpandingRationalBridgeProperty)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π) (hf_proj : IsProjective f)
    {H : X.Line} (hH : H.IsAmple) {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ =>
        (iterateDegree (geomπ π) ((geom_dim_eq' π).trans dim)
          (geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
      atTop (𝓝 lam))
    (hlt : lam < (coverDegree f : ℝ)) :
    FieldDML π f hf ∧ DML.SchemeDML f :=
  ⟨expanding_endomorphism_field_dml hbridge π dim f hf hf_proj hH hlam hlt,
   expanding_endomorphism_scheme_dml hbridge π dim f hf hf_proj hH hlam hlt⟩

/-- **Theorem 1.3(3) (`λ = δ > 1`) connection**: given `EqualDegreeBridgeProperty R`, every
dominant endomorphism of a smooth projective geometrically integral surface with first dynamical
degree `λ = coverDegree f > 1` satisfies `FieldDML` and `SchemeDML`, and `R` satisfies
`RationalFieldDML R` and `RationalSchemeDML R`. -/
theorem thm1_1_equal_degree_endomorphism
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
    (hf_proj : IsProjective f) {H : X.Line} (hH : H.IsAmple) {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ =>
        (iterateDegree (geomπ π) ((equal_degree_geom_dim_eq π).trans dim)
          (equal_degree_geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
      atTop (𝓝 lam))
    (heq : lam = (coverDegree f : ℝ)) (hdeg : 1 < coverDegree f)
    (hbridge : EqualDegreeBridgeProperty
      (DominantRationalSurfaceMap.ofEndomorphism π dim f hf hf_proj hH hlam heq hdeg)) :
    FieldDML π f hf ∧ DML.SchemeDML f :=
  ⟨equal_degree_endomorphism_field_dml π dim f hf hf_proj hH hlam heq hdeg hbridge,
   equal_degree_endomorphism_scheme_dml π dim f hf hf_proj hH hlam heq hdeg hbridge⟩

/-- **Theorem 1.3(1) (`λ > δ` exclusion & fast–slow dichotomies)**:
direct re-export connecting `Rapid.false_of_lam_gt_visits` and the `λ = δ` / `λ > δ`
fast–slow growth dichotomies into the Theorem 1.1 assembly. -/
theorem thm1_1_rapid_lam_gt_exclusion
    {u : ℕ → ℝ} {δ lam b c : ℝ} {s : ℕ}
    (hs : 0 < s) (hδ : 0 < δ) (hδlam : δ < lam) (hb : 1 < b) (hc : 0 < c)
    (hu : ∀ i, 0 < u i) (hfast : ∀ i, u (i + 1) ≤ u i / b) (L : ℕ → ℝ)
    (hM_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ L k - (δ ^ s) ^ k / b ^ k)
    (hL_tendsto : Tendsto (fun k : ℕ => (L k - (δ ^ s) ^ k / b ^ k) ^ (1 / (k : ℝ)))
      atTop (nhds (lam ^ s)))
    (hrec : ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ i ≥ N, L k * u i ≤ u (i - k) + (δ ^ s) ^ k * u (i + k))
    (hlower : ∀ i : ℕ, c * (δ ^ s)⁻¹ ^ i ≤ u i) : False :=
  false_of_lam_gt_visits hs hδ hδlam hb hc hu hfast L hM_nonneg hL_tendsto hrec hlower

/-- **Theorem 1.3(4) (`prop:zero` on all three skew-linear base normal forms)**:
direct re-export connecting `SkewLinearRecurrence.prop_zero_all_three_bases` (additive `𝔾ₐ`,
multiplicative `𝔾ₘ`, and elliptic `E`) into the Theorem 1.1 assembly. -/
theorem thm1_1_skew_linear_all_three_bases :
    (∀ (K : Type*) [Field K] [CharZero K],
      (additiveBase K).SectionDML ↔ (additiveBase K).SecondOrderDML) ∧
    (∀ (K : Type*) [Field K] (q : K) (hq : q ≠ 0) (hi : Injective (fun n : ℕ => q ^ n)),
      (multiplicativeBase q hq hi).SectionDML ↔ (multiplicativeBase q hq hi).SecondOrderDML) ∧
    (∀ (K : Type*) [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)
      (P : W.Point) (hp : ¬ IsOfFinAddOrder P),
      (Elliptic.ellipticBase hp).SectionDML ↔ (Elliptic.ellipticBase hp).SecondOrderDML) :=
  prop_zero_all_three_bases

/-- **Smooth projective resolution extraction (`exists_smooth_projective_resolution_of_fg`)**:
every geometrically integral quasi-projective surface `π : X ⟶ Sp K` (`dim X = 2`) over a
characteristic-zero field admits an open immersion `j₀ : X ⟶ Y` into a projective closure `Y`
and a smooth projective birational resolution `r : S ⟶ Y` with `dim S = 2`. -/
theorem thm1_1_exists_smooth_projective_resolution
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] [GeometricallyIntegral π]
    (hd : topologicalKrullDim X = 2) :
    ∃ (S Y : Scheme.{0}) (_ : AlgebraicGeometry.IsIntegral S)
      (_ : AlgebraicGeometry.IsIntegral Y)
      (ρS : S ⟶ Sp K) (_ : IsProjective ρS) (_ : Smooth ρS)
      (ρY : Y ⟶ Sp K) (_ : IsProjective ρY)
      (r : S ⟶ Y) (_ : IsProjective r) (_ : Birat r)
      (j₀ : X ⟶ Y) (_ : IsOpenImmersion j₀) (_ : IsDominant j₀),
      topologicalKrullDim S = 2 ∧ topologicalKrullDim Y = 2 ∧
      j₀ ≫ ρY = π ∧ r ≫ ρY = ρS :=
  exists_smooth_projective_resolution_of_fg π hd

/-- **Dispatch for higher-degree (`1 < coverDegree f`) normal quasi-projective surfaces**:
a normal integral quasi-projective surface endomorphism `(X, π, f)` with `dim X = 2` and
`1 < coverDegree f` satisfies `FieldDML π f hf` whenever any of the classified higher-degree
realizations holds (regular smooth projective model via Theorem 1.4, expanding rational model
`λ < δ` via Theorem 1.3(2), equal-degree rational model `λ = δ > 1` via Theorem 1.3(3),
bounded-growth birational model via Theorem 1.3(4), or plane model via Theorem 1.5). -/
theorem thm1_1_higher_degree_dispatch
    (hcast : CastelnuovoContractibility) (hEM : EnriquesManinClassification)
    (hmin : MinimalSurfaceExpandingDML) (hexp : ExpandingRationalBridgeProperty)
    (heqDeg : ∀ {K : Type} [Field K] [CharZero K] {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
      (ρS : S ⟶ Sp K) [IsProjective ρS] [Smooth ρS] (R : EqualDegree.DominantRationalSurfaceMap ρS),
      EqualDegreeBridgeProperty R)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π) :
    ((∃ (S : Scheme.{0}) (ρS : S ⟶ Sp K) (_ : IsProjective ρS) (_ : Smooth ρS)
        (_ : GeometricallyIntegral ρS) (_ : topologicalKrullDim S = 2)
        (j : X ⟶ S) (_ : IsOpenImmersion j) (_ : j ≫ ρS = π)
        (fS : S ⟶ S) (_ : fS ≫ ρS = ρS), f ≫ j = j ≫ fS) → FieldDML π f hf) ∧
    ((∃ (S : Scheme.{0}) (_ : AlgebraicGeometry.IsIntegral S) (ρS : S ⟶ Sp K)
        (_ : IsProjective ρS) (_ : Smooth ρS) (_dimS : topologicalKrullDim S = 2)
        (R : ExpandingRational.DominantRationalSurfaceMap ρS),
        (∀ (L : Type) [Field L] (P : Sp L ⟶ X) (z : Sp L)
          (Y : Set (pullback π (P ≫ π) : Scheme.{0})), IsClosed Y →
          ∃ (e : Sp L ⟶ Sp K) (x₀ : S) (pts : StepByStepOrbit R x₀)
            (PS : ℕ → (Sp L ⟶ S)) (hPS : ∀ n, PS n ≫ ρS = e)
            (_hPS_eq : ∀ n, PS n (Classical.ofNonempty : Sp L) = pts.pts n)
            (YS : Set (pullback ρS e : Scheme.{0})), IsClosed YS ∧
            (∀ n, ExpandingRational.stepPoint ρS e (PS n) (hPS n) (Classical.ofNonempty : Sp L) ∈ YS ↔
              Extension.iteratePoint π f hf P n z ∈ Y))) → FieldDML π f hf) ∧
    ((∃ (S : Scheme.{0}) (_ : AlgebraicGeometry.IsIntegral S) (ρS : S ⟶ Sp K)
        (_ : IsProjective ρS) (_ : Smooth ρS)
        (R : EqualDegree.DominantRationalSurfaceMap ρS),
        (∀ (L : Type) [Field L] (P : Sp L ⟶ X) (z : Sp L)
          (Y : Set (pullback π (P ≫ π) : Scheme.{0})), IsClosed Y →
          ∃ (e : Sp L ⟶ Sp K) (x₀ : S) (pts : StepByStepOrbit R x₀)
            (PS : ℕ → (Sp L ⟶ S)) (hPS : ∀ n, PS n ≫ ρS = e)
            (_hPS_eq : ∀ n, PS n (Classical.ofNonempty : Sp L) = pts.pts n)
            (YS : Set (pullback ρS e : Scheme.{0})), IsClosed YS ∧
            (∀ n, EqualDegree.stepPoint ρS e (PS n) (hPS n) (Classical.ofNonempty : Sp L) ∈ YS ↔
              Extension.iteratePoint π f hf P n z ∈ Y))) → FieldDML π f hf) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨S, ρS, _, _, _, dimS, j, _, hj, fS, hfS, hcomm⟩
    exact fieldDML_of_open_immersion_restriction π ρS j hj f fS hf hfS hcomm
      (smooth_projective_surface_fieldDML hcast hEM hmin ρS dimS fS hfS)
  · rintro ⟨S, _, ρS, _, _, dimS, R, hrealize⟩
    intro L _ P z Y hY
    obtain ⟨e, x₀, pts, PS, hPS, hPS_eq, YS, hYS_cl, hiff⟩ := hrealize L P z Y hY
    obtain ⟨p, hp, hper⟩ := expanding_rational_field_dml hexp ρS dimS R L e x₀ pts PS hPS hPS_eq YS hYS_cl
    refine ⟨p, hp, ?_⟩
    filter_upwards [hper] with n hn
    exact (hiff (n + p)).symm.trans (hn.trans (hiff n))
  · rintro ⟨S, _, ρS, _, _, R, hrealize⟩
    exact fieldDML_of_dominant_rational_model π ρS f hf R hrealize
      (equal_degree_rational_field_dml R (heqDeg ρS R))

end ReductionToClassifiedTheorems

/-! ## Part 4: Master Theorem 1.1 (`th:qp`) Assembly -/
section Theorem11Assembly

/-- Higher-degree (`1 < coverDegree f`) DML on normal integral quasi-projective surfaces over
finitely generated characteristic-zero fields `K / ℚ` (the exact branch left after fg descent,
integral reduction, normalization, `dim ≤ 1`, and birational `coverDegree f = 1` exclusion). -/
def HigherDegreeNormalSurfaceDML : Prop :=
  ∀ {K : Type} [Field K] [CharZero K], (⊤ : IntermediateField ℚ K).FG →
    ∀ {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsQuasiProjective π],
      topologicalKrullDim X = 2 →
      (∀ x : X, IsIntegrallyClosed (X.Os x)) →
      ∀ (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π),
        ¬ Birat f → FieldDML π f hf

/-- Unconditional specialization: any finite dominant endomorphism of a normal integral
quasi-projective surface (`dim = 2`) with `1 < coverDegree f` satisfies `¬ Birat f`, hence
falls directly under `HigherDegreeNormalSurfaceDML`. -/
theorem higherDegNormal_of_finite_coverDegree (hdeg : HigherDegreeNormalSurfaceDML)
    {K : Type} [Field K] [CharZero K] (hfg : (⊤ : IntermediateField ℚ K).FG)
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X = 2)
    (hnorm : ∀ x : X, IsIntegrallyClosed (X.Os x))
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π) (hcov : 1 < coverDegree f) :
    FieldDML π f hf := by
  have := IsQuasiProjective.locallyOfFiniteType π
  have := IsQuasiProjective.isSeparated π
  have : LocallyOfFiniteType (f ≫ π) := by rw [hf]; infer_instance
  have : IsSeparated (f ≫ π) := by rw [hf]; infer_instance
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f π
  have : IsSeparated f := IsSeparated.of_comp f π
  exact hdeg hfg π hdim hnorm f hf ((one_lt_coverDegree_iff_not_birat f).mp hcov)

/-- Minimal two-component bridge bundle for **Theorem 1.1 (`th:qp`)**:
1. `smoothPicard : SmoothPicardCompactificationProperty` (Theorem 1.2: generic degree 1);
2. `higherDegNormal : HigherDegreeNormalSurfaceDML` (non-birational / higher-degree branch on
   normal surfaces, supplied by Theorems 1.3(1)–(4), 1.4, 1.5, and `OpenSurfaceReduction`). -/
structure QuasiProjectiveSurfaceBridges : Prop where
  smoothPicard : SmoothPicardCompactificationProperty
  higherDegNormal : HigherDegreeNormalSurfaceDML

/-- **Theorem 1.1 (`th:qp`) — Normal integral surface reduction on finitely generated fields**:
given `QuasiProjectiveSurfaceBridges`, every dominant endomorphism of a normal integral
quasi-projective surface (`dim ≤ 2`) over a finitely generated characteristic-zero field
satisfies `FieldDML` and `SchemeDML`. -/
theorem thm1_1_normal_fg_of_bridges (B : QuasiProjectiveSurfaceBridges)
    {K : Type} [Field K] [CharZero K] (hfg : (⊤ : IntermediateField ℚ K).FG)
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hd : topologicalKrullDim X ≤ 2)
    (hnorm : ∀ x : X, IsIntegrallyClosed (X.Os x))
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π) :
    FieldDML π f hf ∧ DML.SchemeDML f := by
  have hF : FieldDML π f hf := by
    rcases lt_or_eq_of_le hd with hlt | heq2
    · have hd1 : topologicalKrullDim X ≤ 1 := Order.le_of_lt_succ hlt
      exact (thm1_1_unconditional_dim_le_one π hd1 f hf).1
    · by_cases hb : Birat f
      · exact birat_morphism_field_dml_of_smoothPicard B.smoothPicard π heq2 f hf hb
      · exact B.higherDegNormal hfg π heq2 hnorm f hf hb
  exact ⟨hF, FieldDML.to_scheme π f hf hF⟩

/-- **Theorem 1.1 (`th:qp`) — Arbitrary quasi-projective surfaces over finitely generated fields**:
reduces any (possibly singular, nonnormal, reducible, non-reduced) quasi-projective surface `X`
and any endomorphism `f : X ⟶ X` (not necessarily dominant) via `DML.reduce_to_integral` and
finite normalization `DML.normal_return` to `thm1_1_normal_fg_of_bridges`. -/
theorem thm1_1_qp_fg_of_bridges (B : QuasiProjectiveSurfaceBridges)
    (K : Type) [Field K] [CharZero K] (hfg : (⊤ : IntermediateField ℚ K).FG) :
    DML.QuasiProjectiveDML K := by
  rw [DML.qp_iff_normal K]
  intro X _ π _ hd hnorm f _ hf
  exact (thm1_1_normal_fg_of_bridges B hfg π hd hnorm f hf).2

/-- **Theorem 1.1 (`th:qp`, `DML.SurfaceTheorem` form)**:
given `QuasiProjectiveSurfaceBridges`, every endomorphism of every quasi-projective surface
(possibly singular, nonnormal, reducible, non-reduced, and not necessarily dominant) over any
characteristic-zero field `K` satisfies `DML.FieldDML`. -/
theorem thm1_1_surfaceTheorem_of_bridges (B : QuasiProjectiveSurfaceBridges) :
    DML.SurfaceTheorem :=
  surfaceTheorem_of_fg (fun K _ _ hfg => thm1_1_qp_fg_of_bridges B K hfg)

/-- **Theorem 1.1 (`th:qp`, `DML.AllQuasiProjectiveDML` form)**. -/
theorem thm1_1_allQuasiProjectiveDML_of_bridges (B : QuasiProjectiveSurfaceBridges) :
    DML.AllQuasiProjectiveDML :=
  surface_iff_all.mp (thm1_1_surfaceTheorem_of_bridges B)

/-- **Theorem 1.1 (`th:qp`, per-field `DML.QuasiProjectiveDML` form)**. -/
theorem thm1_1_quasiProjectiveDML_of_bridges (B : QuasiProjectiveSurfaceBridges)
    (K : Type) [Field K] [CharZero K] :
    DML.QuasiProjectiveDML K :=
  thm1_1_allQuasiProjectiveDML_of_bridges B K

/-- Complete explicit bridge bundle for **Theorems 1.1, 1.2, 1.3, 1.4, and 1.5**.
Collects every single external geometric input across the entire surface DML development:
- `smoothPicard` (Theorem 1.2: smooth compactification + Néron–Severi / Picard rank bound),
- `castelnuovo`, `enriquesManin`, `minimalExpanding` (Theorem 1.4: minimal surface classification
  and Castelnuovo contractions),
- `expanding` (Theorem 1.3(2): `λ < δ` dominant rational surface DML),
- `equalDeg` (Theorem 1.3(3): `λ = δ > 1` dominant rational surface DML),
- `eigenValuation`, `affinePlane` (Theorem 1.5: `ℙ²` eigenvaluations in degree `≥ 3` and
  regular degree `≥ 2` polynomial endomorphisms of `𝔸²`),
- `openHigherDeg` (open normal quasi-projective higher-degree model bridge). -/
structure AllSurfaceDMLBridges : Prop where
  smoothPicard : SmoothPicardCompactificationProperty
  castelnuovo : CastelnuovoContractibility
  enriquesManin : EnriquesManinClassification
  minimalExpanding : MinimalSurfaceExpandingDML
  expanding : ExpandingRationalBridgeProperty
  equalDeg : ∀ {K : Type} [Field K] [CharZero K] {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    (ρS : S ⟶ Sp K) [IsProjective ρS] [Smooth ρS] (R : EqualDegree.DominantRationalSurfaceMap ρS),
    EqualDegreeBridgeProperty R
  eigenValuation : EigenValuationExistence
  affinePlane : AffinePlaneDML
  openHigherDeg : HigherDegreeNormalSurfaceDML

/-- `AllSurfaceDMLBridges` induces `QuasiProjectiveSurfaceBridges`. -/
theorem AllSurfaceDMLBridges.toBridges (B : AllSurfaceDMLBridges) :
    QuasiProjectiveSurfaceBridges where
  smoothPicard := B.smoothPicard
  higherDegNormal := B.openHigherDeg

/-- **Master Theorem 1.1 (`th:qp`) Assembly**:
from `AllSurfaceDMLBridges`, yields simultaneously:
1. **Theorem 1.1 (`th:qp`)** (`DML.SurfaceTheorem ∧ DML.AllQuasiProjectiveDML`),
2. **Theorem 1.2 (`th:birmor`)** (birational self-morphisms of integral quasi-projective surfaces),
3. **Theorem 1.4 (`th:surface`)** (all endomorphisms of smooth projective surfaces),
4. **Theorem 1.5 (`th:plane`)** (all endomorphisms of `ℙ²` and uniformity `(U)` over finitely
   generated fields). -/
theorem thm1_1_master_assembly (B : AllSurfaceDMLBridges) :
    (DML.SurfaceTheorem ∧ DML.AllQuasiProjectiveDML) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsQuasiProjective π], topologicalKrullDim X = 2 →
      ∀ (f : X ⟶ X) (hf : f ≫ π = π), Birat f → FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π],
      topologicalKrullDim X = 2 → ∀ (f : X ⟶ X) (hf : f ≫ π = π),
      FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] (f : space K ⟶ space K) (hf : f ≫ base K = base K),
      FieldDML (base K) f hf ∧ DML.SchemeDML f) := by
  refine ⟨⟨thm1_1_surfaceTheorem_of_bridges B.toBridges,
    thm1_1_allQuasiProjectiveDML_of_bridges B.toBridges⟩, ?_, ?_, ?_⟩
  · intro K _ _ X _ π _ hdim f hf hb
    exact thm1_1_birat_of_smoothPicard B.smoothPicard π hdim f hf hb
  · intro K _ _ X π _ _ _ hdim f hf
    exact thm1_1_smooth_projective_surface B.castelnuovo B.enriquesManin B.minimalExpanding π hdim f hf
  · intro K _ _ f hf
    exact thm1_1_plane_of_eigen_and_affine B.eigenValuation B.affinePlane f hf

end Theorem11Assembly

end DML.QuasiProjectiveSurface
