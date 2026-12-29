import CurveP1JointStage
import GeomIntegralSquare
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence.Spread OAI.NumberTheory.Vojta.Geometry
open DML.Ramification DML.Product

structure CurveP1EtaleModel {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (u : X ⟶ X) (v : source K ⟶ source K)
    [AlgebraicGeometry.IsIntegral X] [IsDominant u] [IsDominant v] where
  E : IntermediateField ℚ K
  fg : (⊤ : IntermediateField ℚ E).FG
  Z : Scheme.{0}
  q : Z ⟶ Sp E
  j : X ⟶ Z
  U : Z ⟶ Z
  V : source E ⟶ source E
  projective : IsProjective q
  smooth : SmoothN q 1
  geom : GeometricallyIntegral q
  integral : AlgebraicGeometry.IsIntegral Z
  square : IsPullback j π q (Sp.map (algebraMap E K))
  overU : U ≫ q = q
  overV : V ≫ lineBase E = lineBase E
  commU : j ≫ U = u ≫ j
  commV : v ≫ p1Projection (Sp.map (algebraMap E K)) =
    p1Projection (Sp.map (algebraMap E K)) ≫ V
  finiteU : IsFinite U
  etaleU : Etale U
  dominantU : IsDominant U
  finiteV : IsFinite V
  dominantV : IsDominant V
  degreeU : letI := integral; letI := dominantU; coverDegree U = coverDegree u
  degreeV : letI := Line.integral_source E; letI := Line.integral_source K
            letI := dominantV; coverDegree V = coverDegree v

set_option backward.isDefEq.respectTransparency false in
theorem p1Projection_eq_map {K L : Type} [Field K] [Field L] (a : Sp L ⟶ Sp K) :
    p1Projection a = prod.map a (𝟙 (PSpace (Fin 2))) := by
  apply prod.hom_ext
  · rw [p1Projection_base,prod.map_fst]
  · rw [p1Projection_snd,prod.map_snd]
    simp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem degree_eq_of_self_square {X Z : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z]
    (j : X ⟶ Z) (u : X ⟶ X) (U : Z ⟶ Z) (sq : IsPullback j u U j)
    [IsFinite u] [IsFinite U] [IsDominant u] [IsDominant U]
    [Flat u] [Flat U] [LocallyOfFinitePresentation u] [LocallyOfFinitePresentation U] :
    coverDegree U = coverDegree u := by
  let x := genericPoint X
  rw [← rank_eq_degree u x, ← rank_eq_degree U (j x)]
  exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ sq x).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 300000 in
theorem curve_p1_etale_model {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (w : SmoothN π 1)
    (u : X ⟶ X) [IsFinite u] [Etale u] [IsDominant u]
    (v : source K ⟶ source K) [IsFinite v] [IsDominant v]
    (hu : u ≫ π = π) (hv : v ≫ lineBase K = lineBase K) :
    Nonempty (CurveP1EtaleModel π u v) := by
  classical
  have := IsProjective.isProper π
  let S := (RingTower.alg ℚ K).spec
  have : IsFP (show X ⟶ S.obj ⊤ from π) := (⟨⟩ : IsFP π)
  have : IsLocallyNoetherian (S.obj ⊤) := inferInstanceAs (IsLocallyNoetherian (Sp K))
  let v' : (lineTower S).obj ⊤ ⟶ (lineTower S).obj ⊤ := v
  have hv' : v' ≫ lineForget S ⊤ = lineForget S ⊤ := hv
  obtain ⟨i,hi,Z,q,j,U,V,hq,hs,hj,hU,hju,hV,hkv⟩ :=
    curve_p1_joint_stage S π u hu v' hv'
  lift i to Finset K using hi
  let E := IntermediateField.adjoin ℚ (i : Set K)
  let a := Sp.map (algebraMap E K)
  let q₀ : Z ⟶ Sp E := q
  let V₀ : source E ⟶ source E := V
  have : IsProjective q₀ := hq
  have : Smooth q₀ := hs
  have sq : IsPullback j π q₀ a := hj
  have hU₀ : U ≫ q₀ = q₀ := hU
  have hV₀ : V₀ ≫ lineBase E = lineBase E := hV
  have hju₀ : j ≫ U = u ≫ j := hju
  have hkv₀ : p1Projection a ≫ V₀ = v ≫ p1Projection a := by
    change prod.map a (𝟙 (PSpace (Fin 2))) ≫ V₀ =
      v ≫ prod.map a (𝟙 (PSpace (Fin 2))) at hkv
    rw [p1Projection_eq_map]
    exact hkv
  have hv₀ : v = p1BaseMap a V₀ := by
    apply prod.hom_ext
    · rw [hv,p1BaseMap_over]
    · have hh := congrArg (· ≫ (prod.snd : source E ⟶ PSpace (Fin 2))) hkv₀
      simp only [Category.assoc,p1Projection_snd] at hh
      change v ≫ prod.snd = p1BaseMap a V₀ ≫ prod.snd
      have hp : p1BaseMap a V₀ ≫ (prod.snd : source K ⟶ PSpace (Fin 2)) =
          p1Projection a ≫ V₀ ≫ prod.snd := by
        unfold p1BaseMap
        exact prod.lift_snd ..
      rw [hp]
      exact hh.symm
  have : GeometricallyIntegral q₀ := geometricallyIntegral_of_field_square π q₀ j sq
  have : AlgebraicGeometry.IsIntegral Z := GeometricallyIntegral.isIntegral_of_subsingleton q₀
  have : Flat a := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : AlgebraicGeometry.Surjective a := ⟨Function.surjective_to_subsingleton _⟩
  have : QuasiCompact a := inferInstance
  have : Flat j := MorphismProperty.of_isPullback sq.flip inferInstance
  have : AlgebraicGeometry.Surjective j := MorphismProperty.of_isPullback sq.flip inferInstance
  have : QuasiCompact j := MorphismProperty.of_isPullback sq.flip inferInstance
  have : IsDominant j := ⟨(AlgebraicGeometry.Surjective.surj (f := j)).denseRange⟩
  have : IsDominant (j ≫ U) := by rw [hju₀]; infer_instance
  have : IsDominant U := IsDominant.of_comp j U
  have dq (z : Z) : q₀.rdim z = 1 := by
    obtain ⟨x,rfl⟩ := (AlgebraicGeometry.Surjective.surj (f := j)) z
    exact (Scheme.Hom.rdim_baseChange sq x).symm.trans (w.rdim x)
  have wq : SmoothN q₀ 1 := ⟨inferInstance,dq⟩
  have dz : topologicalKrullDim Z = 1 := dim_curve wq
  have : IsFinite U := dominant_curve_finite q₀ dz q₀ dz U hU₀
  have sb : IsPullback j u U j := IsPullback.of_bot (by rw [hU₀,hu]; exact sq) hju₀ sq
  have : Etale U := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Etale) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sb.flip
    ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩ inferInstance
  let j' := p1Projection a
  have sp : IsPullback j' v V₀ j' := by
    dsimp [j']
    rw [hv₀]
    exact p1BaseMap_square a V₀ hV₀
  have : Flat a := inferInstance
  have : AlgebraicGeometry.Surjective a := inferInstance
  have : QuasiCompact a := inferInstance
  have : Flat j' := MorphismProperty.of_isPullback (p1_square a).flip inferInstance
  have : AlgebraicGeometry.Surjective j' := MorphismProperty.of_isPullback
    (p1_square a).flip inferInstance
  have : QuasiCompact j' := MorphismProperty.of_isPullback (p1_square a).flip inferInstance
  have : IsDominant j' := ⟨(AlgebraicGeometry.Surjective.surj (f := j')).denseRange⟩
  have hVdom : IsDominant (j' ≫ V₀) := by
    rw [sp.w]
    infer_instance
  have : IsDominant V₀ := IsDominant.of_comp j' V₀
  have : AlgebraicGeometry.IsIntegral (source E) := Line.integral_source E
  have : IsFinite V₀ := dominant_curve_finite (lineBase E) (Line.source_dim E)
    (lineBase E) (Line.source_dim E) V₀ hV₀
  have : Flat u := flat_curve_target w u
  have : Flat U := flat_curve_target wq U
  have : AlgebraicGeometry.IsIntegral (source K) := Line.integral_source K
  have : Flat v := flat_curve_target (Line.source_smooth K) v
  have : Flat V₀ := flat_curve_target (Line.source_smooth E) V₀
  have := IsProjective.isProper π
  have := IsProjective.isProper q₀
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian q₀
  have := LocallyOfFiniteType.isLocallyNoetherian (lineBase K)
  have := LocallyOfFiniteType.isLocallyNoetherian (lineBase E)
  have : LocallyOfFinitePresentation u := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation U := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation v := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation V₀ := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hdU : coverDegree U = coverDegree u := degree_eq_of_self_square j u U sb
  have hdV : coverDegree V₀ = coverDegree v := by
    exact degree_eq_of_self_square j' v V₀ sp
  have hfg : (⊤ : IntermediateField ℚ E).FG :=
    IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr
      (IntermediateField.fg_adjoin_finset i))
  exact ⟨⟨E,hfg,Z,q₀,j,U,V₀,inferInstance,wq,inferInstance,inferInstance,sq,hU₀,hV₀,
    hju₀,hkv₀.symm,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,hdU,hdV⟩⟩

end DML.ProjectivePlane
