import EqualProductNoChain
import ProductModelDynamics
import ProductGeometricIntegral
import P1GeometricIntegral
import AmpleGapDML
import AbsoluteDML
import ProductPCFCriterion

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification DML.ProjectivePlane
attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
theorem equal_etale_p1_product_scheme_dml {K : Type} [Field K] [CharZero K]
    (fg : (⊤ : IntermediateField ℚ K).FG) {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [GeometricallyIntegral π] (w : SmoothN π 1)
    (u : X ⟶ X) [IsFinite u] [IsDominant u] [Etale u]
    (v : source K ⟶ source K) [IsFinite v] [IsDominant v]
    (hu : u ≫ π = π) (hv : v ≫ lineBase K = lineBase K)
    (hdeg : coverDegree u = coverDegree v) :
    DML.SchemeDML (productMap π (lineBase K) u v hu hv) := by
  classical
  let ρ := lineBase K
  let p := pullback.fst π ρ
  let τ := p ≫ π
  let F := productMap π ρ u v hu hv
  have w' := Line.source_smooth K
  have := w.smooth
  have : Smooth ρ := w'.smooth
  have : IsProjective ρ := inferInstanceAs (IsProjective (lineBase K))
  have : GeometricallyIntegral ρ := p1_geometricallyIntegral K
  have := IsProjective.isProper π
  have := IsProjective.isProper ρ
  have := LocallyOfFiniteType.isLocallyNoetherian ρ
  have : AlgebraicGeometry.IsIntegral (pullback π ρ : Scheme) := inferInstance
  have : IsProjective p := IsProjective.of_isPullback (IsPullback.of_hasPullback π ρ).flip inferInstance
  have : Smooth p := MorphismProperty.of_isPullback (IsPullback.of_hasPullback π ρ).flip inferInstance
  have : IsProjective τ := inferInstance
  have : Smooth τ := inferInstance
  have : GeometricallyIntegral τ := product_geometric_integral π ρ
  have ht : SmoothN τ 2 := ⟨inferInstance,fun z => by
    dsimp [τ]
    rw [Scheme.Hom.rdim_comp,w.rdim,
      Scheme.Hom.rdim_baseChange (IsPullback.of_hasPullback π ρ).flip,w'.rdim]⟩
  have dim := dim_surface ht
  have hF : F ≫ τ = τ := by
    dsimp [F,τ,p,productMap]
    rw [Category.assoc, ← Category.assoc (rightMap π ρ v hv), right_fst,
      ← Category.assoc,left_fst,Category.assoc,hu]
  have : IsFinite (leftMap π ρ u hu) := MorphismProperty.of_isPullback (left_square ..).flip inferInstance
  have : IsFinite (rightMap π ρ v hv) := MorphismProperty.of_isPullback (right_square ..).flip inferInstance
  have : AlgebraicGeometry.Surjective u :=
    surjective_of_isDominant_of_isClosed_range u u.isClosedMap.isClosed_range
  have : AlgebraicGeometry.Surjective v :=
    surjective_of_isDominant_of_isClosed_range v v.isClosedMap.isClosed_range
  have : AlgebraicGeometry.Surjective (leftMap π ρ u hu) :=
    MorphismProperty.of_isPullback (left_square ..).flip inferInstance
  have : AlgebraicGeometry.Surjective (rightMap π ρ v hv) :=
    MorphismProperty.of_isPullback (right_square ..).flip inferInstance
  have : IsFinite F := inferInstanceAs (IsFinite (leftMap π ρ u hu ≫ rightMap π ρ v hv))
  have : AlgebraicGeometry.Surjective F :=
    inferInstanceAs (AlgebraicGeometry.Surjective (leftMap π ρ u hu ≫ rightMap π ρ v hv))
  have : IsDominant F := ⟨F.surjective.denseRange⟩
  let a := geomBase K
  let π' := geomπ π
  let j := geomProj π
  let ρ' := lineBase (AlgebraicClosure K)
  let z := p1Projection a
  let U := DML.Extension.baseMap π u hu a
  let V := p1BaseMap a v
  have hU : U ≫ π' = π' := DML.Extension.over ..
  have hV : V ≫ ρ' = ρ' := p1BaseMap_over a v
  have sx : IsPullback j π' π a := .of_hasPullback ..
  have sy : IsPullback z ρ' ρ a := p1_square a
  have : AlgebraicGeometry.IsIntegral (geom π) := GeometricallyIntegral.isIntegral_of_subsingleton π'
  have : IsProjective π' := IsProjective.of_isPullback sx inferInstance
  have : Smooth π' := MorphismProperty.of_isPullback sx inferInstance
  have : GeometricallyIntegral π' := inferInstanceAs (GeometricallyIntegral (geomπ π))
  have w₁ : SmoothN π' 1 := ⟨inferInstance,fun x => by rw [Scheme.Hom.rdim_baseChange sx,w.rdim]⟩
  have : IsFinite U := MorphismProperty.of_isPullback (DML.Extension.square π u hu a) inferInstance
  have : IsDominant U := curve_baseMap_dominant π u hu a
  have : Etale U := MorphismProperty.of_isPullback (DML.Extension.square π u hu a) inferInstance
  obtain ⟨_,_⟩ := p1BaseMap_finite_dominant a v hv
  have hdU : coverDegree U = coverDegree u := curve_degree_baseMap π w u hu a
  have hdV : coverDegree V = coverDegree v := p1BaseMap_degree a v hv
  let τ' := pullback.fst π' ρ' ≫ π'
  let G := productMap π' ρ' U V hU hV
  let J := pairModelMap π' ρ' π ρ a j z sx sy
  have sq : IsPullback J τ' τ a := pairModelSquare π' ρ' π ρ a j z sx sy
  have hJ : G ≫ J = J ≫ F := pairModelMap_comm π' ρ' π ρ a j z sx sy U V u v hU hV hu hv
    (DML.Extension.square π u hu a).w.symm (p1BaseMap_comm a v hv)
  have hG : G ≫ τ' = τ' := by
    dsimp [G,τ',productMap]
    rw [Category.assoc, ← Category.assoc (rightMap π' ρ' V hV), right_fst,
      ← Category.assoc,left_fst,Category.assoc,hU]
  have : IsProjective ρ' := inferInstanceAs (IsProjective (lineBase (AlgebraicClosure K)))
  have : GeometricallyIntegral ρ' := p1_geometricallyIntegral _
  by_cases hpcf : LinePCF V
  · have hpcfU : LinePCF U := by
      unfold LinePCF linePostcritical
      have he : {x : geom π | ¬ U.EtaleAt x} = ∅ := by ext x; simp [U.etaleAt x]
      rw [he]
      simp
    obtain ⟨_,hD⟩ := product_pcf_field_dml π' ρ' w₁ (Line.source_smooth _) U V hU hV hpcfU hpcf
    exact DML.FieldDML.to_scheme τ F hF (DML.FieldDML.descend hF sq hG hJ hD)
  · have hd : 1 < coverDegree V := by
      by_contra! hh
      have : IsIso V := degree_one_iso (normal_of_smooth ρ') V hh
      apply hpcf
      unfold LinePCF linePostcritical
      have he : {x : source (AlgebraicClosure K) | ¬ V.EtaleAt x} = ∅ := by ext x; simp [V.etaleAt x]
      rw [he]; simp
    have hd' : 1 < coverDegree u := by rw [← hdeg] at hdV; omega
    obtain ⟨A,ha⟩ := IsProjective.exists_isAmple π
    have hb := direction_ample K
    let H := p.lineMap A * (pullback.snd π ρ).lineMap (lineBundle K)
    have hH : H.IsAmple := product_ample π ρ ha hb
    have hgap : ((F.lineMap H)^2 / H^3).IsAmple :=
      product_ample_gap π ρ w w' u v hu hv ha hb 2 3 (by omega) (by omega)
    have hj : IsAffineHom j := MorphismProperty.of_isPullback sx.flip inferInstance
    have hH' : J.lineMap H =
        (pullback.fst π' ρ').lineMap (j.lineMap A) *
          (pullback.snd π' ρ').lineMap (lineBundle (AlgebraicClosure K)) := by
      have h₁ : J ≫ p = pullback.fst π' ρ' ≫ j := pairModelMap_fst ..
      have h₂ : J ≫ pullback.snd π ρ = pullback.snd π' ρ' ≫ z := pairModelMap_snd ..
      have he₁ : J.lineMap (p.lineMap A) = (pullback.fst π' ρ').lineMap (j.lineMap A) := by
        change (J.lineMap.comp p.lineMap) A = _
        rw [← Scheme.Hom.comp_lineMap,h₁,Scheme.Hom.comp_lineMap]
        rfl
      have he₂ : J.lineMap ((pullback.snd π ρ).lineMap (lineBundle K)) =
          (pullback.snd π' ρ').lineMap (lineBundle (AlgebraicClosure K)) := by
        change (J.lineMap.comp (pullback.snd π ρ).lineMap) (lineBundle K) = _
        rw [← Scheme.Hom.comp_lineMap,h₂,Scheme.Hom.comp_lineMap,MonoidHom.comp_apply]
        exact congrArg (pullback.snd π' ρ').lineMap (p1Projection_line a)
      dsimp only [H]
      rw [map_mul,he₁,he₂]
    have hn : ¬ GrowingPrimeChain τ' G (J.lineMap H) := by
      rw [hH']
      exact equal_product_nonpcf_no_chain π' w₁ U V hU hV hd
        (hdU.trans (hdeg.trans hdV.symm)) rfl hpcf (ha.pull_affine j)
    apply DML.ample_gap_scheme_dml fg (algebraic_trdeg K (AlgebraicClosure K)).symm τ dim F hF
    exact ⟨inferInstance,H,2,3,hH,by decide,hgap,τ',J,algebraMap K _,G,sq,hJ,hG,hn⟩

end DML.Product
