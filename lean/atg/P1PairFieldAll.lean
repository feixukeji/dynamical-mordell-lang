import P1PairFieldFG
import CurveP1EtaleModel
import LineTowerFinitelyGenerated
import UnequalDegreeProductSymmetric

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter Function
open OAI.NumberTheory.Transcendence.Spread OAI.NumberTheory.Vojta.Geometry
open DML.Ramification DML.ProjectivePlane
attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false in
theorem p1_eq_baseMap_of_comm {K L : Type} [Field K] [Field L]
    (a : Sp L ⟶ Sp K) (u : source L ⟶ source L) (U : source K ⟶ source K)
    (hu : u ≫ lineBase L = lineBase L)
    (hc : u ≫ p1Projection a = p1Projection a ≫ U) :
    u = p1BaseMap a U := by
  apply prod.hom_ext
  · rw [hu,p1BaseMap_over]
  · have hh := congrArg (fun (m : source L ⟶ source K) => m ≫ prod.snd) hc
    simp only [Category.assoc,p1Projection_snd] at hh
    have hp : p1BaseMap a U ≫ (prod.snd : source L ⟶ PSpace (Fin 2)) =
        p1Projection a ≫ U ≫ prod.snd := by
      unfold p1BaseMap
      exact prod.lift_snd ..
    rw [hp]
    exact hh

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 300000 in
theorem p1_pair_field_dml_eq {K : Type} [Field K] [CharZero K]
    (u v : source K ⟶ source K) [IsFinite u] [IsFinite v] [IsDominant u] [IsDominant v]
    (hu : u ≫ lineBase K = lineBase K) (hv : v ≫ lineBase K = lineBase K)
    (hd : coverDegree u = coverDegree v) :
    DML.FieldDML (pullback.fst (lineBase K) (lineBase K) ≫ lineBase K)
      (productMap (lineBase K) (lineBase K) u v hu hv) (by
        dsimp [productMap]
        rw [Category.assoc,← Category.assoc (rightMap (lineBase K) (lineBase K) v hv),
          right_fst,← Category.assoc,left_fst,Category.assoc,hu]) := by
  classical
  let S := (RingTower.alg ℚ K).spec
  have : IsLocallyNoetherian (S.obj ⊤) := inferInstanceAs (IsLocallyNoetherian (Sp K))
  let u' : (lineTower S).obj ⊤ ⟶ (lineTower S).obj ⊤ := u
  let v' : (lineTower S).obj ⊤ ⟶ (lineTower S).obj ⊤ := v
  have hu' : u' ≫ lineForget S ⊤ = lineForget S ⊤ := hu
  have hv' : v' ≫ lineForget S ⊤ = lineForget S ⊤ := hv
  obtain ⟨i,hi,⟨U,hU,hju⟩,⟨V,hV,hkv⟩⟩ :=
    ((line_descends S u' hu').and (line_descends S v' hv')).exists_stage
  lift i to Finset K using hi
  let E := IntermediateField.adjoin ℚ (i : Set K)
  let a := Sp.map (algebraMap E K)
  let U₀ : source E ⟶ source E := U
  let V₀ : source E ⟶ source E := V
  have hu₀ : U₀ ≫ lineBase E = lineBase E := hU
  have hv₀ : V₀ ≫ lineBase E = lineBase E := hV
  have hju₀ : p1Projection a ≫ U₀ = u ≫ p1Projection a := by
    rw [p1Projection_eq_map]
    exact hju
  have hkv₀ : p1Projection a ≫ V₀ = v ≫ p1Projection a := by
    rw [p1Projection_eq_map]
    exact hkv
  have eu : u = p1BaseMap a U₀ := p1_eq_baseMap_of_comm a u U₀ hu hju₀.symm
  have ev : v = p1BaseMap a V₀ := p1_eq_baseMap_of_comm a v V₀ hv hkv₀.symm
  have : IsIntegral (source E) := Line.integral_source E
  have : IsIntegral (source K) := Line.integral_source K
  have : Flat a := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : AlgebraicGeometry.Surjective a := ⟨Function.surjective_to_subsingleton _⟩
  have : QuasiCompact a := inferInstance
  let j := p1Projection a
  have : Flat j := MorphismProperty.of_isPullback (p1_square a).flip inferInstance
  have : AlgebraicGeometry.Surjective j := MorphismProperty.of_isPullback
    (p1_square a).flip inferInstance
  have : IsDominant j := ⟨(AlgebraicGeometry.Surjective.surj (f := j)).denseRange⟩
  have : IsDominant (j ≫ U₀) := by rw [hju₀]; infer_instance
  have : IsDominant (j ≫ V₀) := by rw [hkv₀]; infer_instance
  have : IsDominant U₀ := IsDominant.of_comp j U₀
  have : IsDominant V₀ := IsDominant.of_comp j V₀
  have : IsFinite U₀ := dominant_curve_finite (lineBase E) (Line.source_dim E)
    (lineBase E) (Line.source_dim E) U₀ hu₀
  have : IsFinite V₀ := dominant_curve_finite (lineBase E) (Line.source_dim E)
    (lineBase E) (Line.source_dim E) V₀ hv₀
  have hdU : coverDegree U₀ = coverDegree u := by
    simpa only [eu] using (p1BaseMap_degree a U₀ hu₀).symm
  have hdV : coverDegree V₀ = coverDegree v := by
    simpa only [ev] using (p1BaseMap_degree a V₀ hv₀).symm
  have hd₀ : coverDegree U₀ = coverDegree V₀ := hdU.trans (hd.trans hdV.symm)
  have hfg : (⊤ : IntermediateField ℚ E).FG :=
    IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr
      (IntermediateField.fg_adjoin_finset i))
  have hmodel := p1_pair_field_dml_fg hfg U₀ V₀ hu₀ hv₀ hd₀
  let τ := pullback.fst (lineBase K) (lineBase K) ≫ lineBase K
  let τ' := pullback.fst (lineBase E) (lineBase E) ≫ lineBase E
  let F := productMap (lineBase K) (lineBase K) u v hu hv
  let G := productMap (lineBase E) (lineBase E) U₀ V₀ hu₀ hv₀
  have hF : F ≫ τ = τ := by
    dsimp [F,τ,productMap]
    rw [Category.assoc,← Category.assoc (rightMap (lineBase K) (lineBase K) v hv),
      right_fst,← Category.assoc,left_fst,Category.assoc,hu]
  have hG : G ≫ τ' = τ' := by
    dsimp [G,τ',productMap]
    rw [Category.assoc,← Category.assoc (rightMap (lineBase E) (lineBase E) V₀ hv₀),
      right_fst,← Category.assoc,left_fst,Category.assoc,hu₀]
  have sq : IsPullback (p1PairProjection a) τ τ' a := p1Pair_square a
  have hc : F ≫ p1PairProjection a = p1PairProjection a ≫ G := by
    dsimp [F,G]
    simpa only [← eu, ← ev] using (p1Pair_comm a U₀ V₀ hu₀ hv₀)
  exact DML.FieldDML.ascend sq hF hc hmodel

set_option backward.isDefEq.respectTransparency false in
theorem p1_product_field_dml {K : Type} [Field K] [CharZero K]
    (u v : source K ⟶ source K) [IsFinite u] [IsFinite v] [IsDominant u] [IsDominant v]
    (hu : u ≫ lineBase K = lineBase K) (hv : v ≫ lineBase K = lineBase K) :
    DML.FieldDML (pullback.fst (lineBase K) (lineBase K) ≫ lineBase K)
      (productMap (lineBase K) (lineBase K) u v hu hv) (by
        dsimp [productMap]
        rw [Category.assoc,← Category.assoc (rightMap (lineBase K) (lineBase K) v hv),
          right_fst,← Category.assoc,left_fst,Category.assoc,hu]) := by
  have : AlgebraicGeometry.IsIntegral (source K) := Line.integral_source K
  have : GeometricallyIntegral (lineBase K) := p1_geometricallyIntegral K
  have : IsProjective (lineBase K) := inferInstance
  by_cases h : coverDegree u = coverDegree v
  · exact p1_pair_field_dml_eq u v hu hv h
  · exact unequal_degree_product_field_dml_ne (lineBase K) (lineBase K)
      (Line.source_smooth K) (Line.source_smooth K) u v hu hv h

end DML.Product
