import ProductSectionClass
import RelativeFactor
import FibreIntersectionDegree
import IntersectionProjectionFormula
import GeometricPrime

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification DML.ProjectivePlane DML.Numeric

attribute [local instance] Line.integral_source

private theorem finite_dominant_degree_pos {Y Z : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Z]
    (f : Y ⟶ Z) [IsFinite f] [IsDominant f] : 0 < coverDegree f := by
  let _ := f.mapFn.toAlgebra
  have hg : IsFinite (Sp.map f.mapFn) :=
    MorphismProperty.of_isPullback (DML.Ramification.generic_square f) inferInstance
  have : Module.Finite Z.Fn Y.Fn := (IsFinite.SpecMap_iff _).mp hg
  exact Module.finrank_pos

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
theorem product_map_split {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {D : Scheme.{0}} [AlgebraicGeometry.IsIntegral D] (δ : D ⟶ Sp K)
    [IsProjective δ] (hδ : SmoothN δ 1)
    (F : (pullback δ (lineBase K) : Scheme) ⟶ (pullback δ (lineBase K) : Scheme))
    [IsFinite F] [IsDominant F]
    (G : D ⟶ D) (hG : G ≫ δ = δ)
    (hF : F ≫ pullback.fst δ (lineBase K) = pullback.fst δ (lineBase K) ≫ G) :
    ∃ v : source K ⟶ source K, v ≫ lineBase K = lineBase K ∧
      F ≫ pullback.snd δ (lineBase K) = pullback.snd δ (lineBase K) ≫ v := by
  classical
  let X := (pullback δ (lineBase K) : Scheme)
  let p := pullback.fst δ (lineBase K)
  let t := pullback.snd δ (lineBase K)
  let π := p ≫ δ
  have : IsProjective (lineBase K) := inferInstance
  have : Smooth (lineBase K) := (Line.source_smooth K).smooth
  have : Smooth δ := hδ.smooth
  have : GeometricallyIntegral δ := geom_integral_of_closed δ
  have : GeometricallyIntegral (lineBase K) := geom_integral_of_closed (lineBase K)
  have := LocallyOfFiniteType.isLocallyNoetherian δ
  have : AlgebraicGeometry.IsIntegral (pullback δ (lineBase K) : Scheme) := inferInstance
  have : AlgebraicGeometry.IsIntegral X := inferInstance
  have sq : IsPullback p t δ (lineBase K) := .of_hasPullback ..
  have : IsProjective p := IsProjective.of_isPullback sq.flip inferInstance
  have : IsProjective t := IsProjective.of_isPullback sq inferInstance
  have : Smooth p := MorphismProperty.of_isPullback sq.flip inferInstance
  have : Smooth t := MorphismProperty.of_isPullback sq inferInstance
  have : GeometricallyIntegral p := MorphismProperty.of_isPullback sq.flip inferInstance
  have : GeometricallyIntegral t := MorphismProperty.of_isPullback sq inferInstance
  have : IsProjective π := inferInstance
  have : Smooth π := inferInstance
  have hp : p ≫ δ = π := rfl
  have hπ : SmoothN π 2 := ⟨inferInstance, fun z => by
    dsimp only [π]
    rw [Scheme.Hom.rdim_comp, Scheme.Hom.rdim_baseChange sq.flip,
      (Line.source_smooth K).rdim, hδ.rdim]⟩
  have dim : topologicalKrullDim X = 2 := dim_surface hπ
  have hfπ : F ≫ π = π := by dsimp [π]; rw [← Category.assoc, hF, Category.assoc, hG]
  let s := productSection δ
  have hs : s ≫ p = 𝟙 _ := productSection_fst δ
  have : IsClosedImmersion (s ≫ p) := by rw [hs]; infer_instance
  have : IsClosedImmersion s := IsClosedImmersion.of_comp s p
  have : IsDominant p := ⟨(show Function.Surjective (⇑p) from fun y => ⟨s y, by
    rw [← Scheme.Hom.comp_apply, hs]; rfl⟩).denseRange⟩
  let x := s (genericPoint D)
  obtain ⟨hx,hr⟩ := section_prime_data δ hδ s
  have hST : (t.lineMap (lineBundle K)).Isomorphic (primeLine x) :=
    product_section_class δ hδ π dim
  let S := primeLine x
  have htS : intersection π dim S S = 0 := by
    change intersection π dim (primeLine x) (primeLine x) = 0
    rw [← intersection_iso_left π dim hST,
      intersection_comm π dim (t.lineMap (lineBundle K)) (primeLine x)]
    rw [intersection_prime π dim hx]
    apply vertical_weight_zero π (lineBase K) t hx
      (ProjectiveLine.center (Sp K) 1 (IsLocalRing.closedPoint K))
    apply vertical_constant t (squareP1_center_closed K 1)
    dsimp [x]
    rw [← Scheme.Hom.comp_apply, productSection_snd]
    exact congrArg (ProjectiveLine.center (Sp K) 1) (Subsingleton.elim _ _)
  have hTT : intersection π dim (t.lineMap (lineBundle K)) (t.lineMap (lineBundle K)) = 0 := by
    rw [intersection_iso_left π dim hST, intersection_comm π dim S,
      intersection_iso_left π dim hST]
    exact htS
  let η := D.fromSpecStalk (genericPoint D)
  let d : (pullback p η : Scheme) ⟶ source D.Fn :=
    prod.lift (pullback.snd p η) (pullback.fst p η ≫ t ≫ prod.snd)
  have : IsIso d := product_fibre_projection_iso δ η
  let eη := asIso d
  have heη : eη.hom ≫ lineBase D.Fn = pullback.snd p η := prod.lift_fst ..
  have : AlgebraicGeometry.IsIntegral (pullback p η : Scheme) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (IsPullback.of_hasPullback p η)
  obtain ⟨N,m,hA⟩ := DML.Picard.relative_picard_of_p1 π dim δ hδ p hp
    s hs hx hr eη heη (F.lineMap (t.lineMap (lineBundle K)))
  let A := F.lineMap (t.lineMap (lineBundle K))
  have := IsProjective.isProper δ
  have := QuasiCompact.compactSpace_of_compactSpace δ
  obtain ⟨y,_,hy⟩ := isClosed_univ.exists_closed_singleton (univ_nonempty : (univ : Set D).Nonempty)
  let i := pointOfClosedPoint δ y hy
  have hi : i ≫ δ = 𝟙 _ := pointOfClosedPoint_comp ..
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  let U := p.lineMap (cartierLine (incl y).ker)
  have hSF : intersection π dim S U = 1 :=
    fibre_section_intersection π dim δ hδ (dim_curve hδ) p hp s hs hx hr y hy
  have hFF : intersection π dim U U = 0 := fibre_intersection_pull δ π dim hδ p hp hy i _
  have hAA : intersection π dim A A = 0 := by
    dsimp only [A]
    rw [intersection_projection_formula π dim F hfπ, hTT, mul_zero]
  have hAM (M : X.Line) : intersection π dim A M =
      m * intersection π dim S M + degree N * intersection π dim U M := by
    rw [← intersection_iso_left π dim hA, intersection_mul_left,
      intersection_zpow_left, intersection_pulled_degree π dim δ hδ p y hy]
  have hSH (H : D.Line) : intersection π dim S (p.lineMap H) = degree H := by
    rw [intersection_prime π dim hx]
    exact section_weight_pull π δ (dim_curve hδ) p hp s hs hx hr H
  have hUH (H : D.Line) : intersection π dim U (p.lineMap H) = 0 :=
    fibre_intersection_pull δ π dim hδ p hp hy i H
  have hAS : intersection π dim A S = degree N := by
    rw [hAM, htS, mul_zero, intersection_comm π dim U S, hSF, mul_one, zero_add]
  have hAU : intersection π dim A U = m := by
    rw [hAM, hSF, hFF, mul_one, mul_zero, add_zero]
  have hN0 : degree N = 0 := by
    have hh := hAM A
    rw [hAA, intersection_comm π dim S A, hAS, intersection_comm π dim U A, hAU] at hh
    have hm : 0 < m := by
      obtain ⟨H,hH⟩ := IsProjective.exists_isVeryAmple δ
      have hHpos := degree_pos δ (dim_curve hδ) hH
      have hGH : 0 ≤ degree (G.lineMap H) :=
        degree_nonneg_generated δ (dim_curve hδ) (hH.globallyGenerated.pull G)
      have hFpos : 0 < (coverDegree F : ℤ) := by
        exact_mod_cast finite_dominant_degree_pos F
      have he := intersection_projection_formula π dim F hfπ (t.lineMap (lineBundle K)) (p.lineMap H)
      have he' : F.lineMap (p.lineMap H) = p.lineMap (G.lineMap H) := by
        change ((F.lineMap).comp p.lineMap) H = (p.lineMap.comp G.lineMap) H
        rw [← Scheme.Hom.comp_lineMap, ← Scheme.Hom.comp_lineMap, hF]
      rw [he', hAM, hSH, hUH, mul_zero, add_zero] at he
      have htH : intersection π dim (t.lineMap (lineBundle K)) (p.lineMap H) = degree H :=
        (intersection_iso_left π dim hST _).trans (hSH H)
      rw [htH] at he
      have heA : A = F.lineMap (t.lineMap (lineBundle K)) := rfl
      change m * degree (G.lineMap H) = _ at he
      exact pos_of_mul_pos_left (he.symm ▸ mul_pos hFpos hHpos) hGH
    nlinarith
  have hAF0 : intersection π dim A S = 0 := hAS.trans hN0
  have hrbase : (F ≫ t) ≫ lineBase K = π := by
    rw [Category.assoc]
    rw [← sq.w]
    exact hfπ
  let d0 : Sp K ⟶ D := pointOfClosedPoint δ y hy
  have hd0 : d0 ≫ δ = 𝟙 _ := pointOfClosedPoint_comp ..
  let s' : source K ⟶ X := pullback.lift (lineBase K ≫ d0) (𝟙 _) (by
    rw [Category.assoc, hd0, Category.comp_id, Category.id_comp])
  have hs' : s' ≫ t = 𝟙 _ := pullback.lift_snd ..
  have ha : (lineBundle K).IsAmple := by
    have := QuasiCompact.compactSpace_of_compactSpace (lineBase K)
    exact (PSpace.isVeryAmple_relO1 (Fin 2) (Sp K)).isAmple
  have hz (j : Sp K ⟶ source K) (hj : j ≫ lineBase K = 𝟙 _) :
      degree ((pullback.fst t j).lineMap ((F ≫ t).lineMap (lineBundle K))) = 0 := by
    have : IsClosedImmersion j := isClosedImmersion_of_comp_eq_id _ _ hj
    have hO : (lineBundle K).Isomorphic
        (cartierLine (incl (ProjectiveLine.center (Sp K) 1 (IsLocalRing.closedPoint K))).ker) :=
      (standard_p1_cut K).toCuts.isomorphic
        (cuts_cartier (smooth_curve_point_cartier (lineBase K) (Line.source_smooth K)
          _ (squareP1_center_closed K 1)))
        (smooth_curve_point_cartier (lineBase K) (Line.source_smooth K) _
          (squareP1_center_closed K 1))
    rw [← fibre_intersection_degree (lineBase K) π dim
      (Line.source_smooth K) t (by rw [← sq.w])
      (squareP1_center_closed K 1) j]
    have heq := hO.pull t
    rw [Scheme.Hom.comp_lineMap]
    change intersection π dim (t.lineMap
      (cartierLine (incl (ProjectiveLine.center (Sp K) 1 (IsLocalRing.closedPoint K))).ker)) A = 0
    rw [← intersection_iso_left π dim heq, intersection_iso_left π dim hST,
      intersection_comm π dim S A]
    exact hAF0
  obtain ⟨v,hv,he⟩ := fibre_degree_zero_factor π dim (lineBase K)
    (Line.source_smooth K) (lineBase K) (Line.source_smooth K) t (by rw [← sq.w]) s' hs' (F ≫ t) hrbase
    (lineBundle K) ha hz
  exact ⟨v,hv,he⟩

end DML.Product
