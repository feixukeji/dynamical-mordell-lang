import RuledProductOfIsoCover
import FiniteCurveProjection

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.ProjectivePlane DML.Product

attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
theorem product_ruled_field_dml {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) (p : X ⟶ source K) (hp : p ≫ lineBase K = π)
    (e : X ≅ (pullback (lineBase K) (lineBase K) : Scheme))
    (he : e.hom ≫ pullback.fst (lineBase K) (lineBase K) = p)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : source K ⟶ source K) [IsFinite g] [IsDominant g]
    (hg : g ≫ lineBase K = lineBase K) (hc : f ≫ p = p ≫ g) :
    DML.FieldDML π f hf := by
  classical
  let δ := lineBase K
  let T := (pullback δ δ : Scheme)
  let b := pullback.fst δ δ
  let c := pullback.snd δ δ
  let τ := b ≫ δ
  let F : T ⟶ T := e.inv ≫ f ≫ e.hom
  have : IsFinite F := by dsimp [F]; infer_instance
  have : IsDominant F := by dsimp [F]; infer_instance
  have he' : e.inv ≫ p = b := by
    change e.inv ≫ p = pullback.fst (lineBase K) (lineBase K)
    rw [← he,← Category.assoc,Iso.inv_hom_id,Category.id_comp]
  have hF : F ≫ b = b ≫ g := by
    calc
      _ = e.inv ≫ f ≫ p := by dsimp only [F]; rw [Category.assoc,Category.assoc,he]
      _ = _ := by rw [hc,← Category.assoc,he']
  obtain ⟨v,hv,hFv⟩ := product_map_split δ (Line.source_smooth K) F g hg hF
  have : AlgebraicGeometry.Surjective δ := ⟨fun y =>
    ⟨Classical.ofNonempty,Subsingleton.elim _ _⟩⟩
  have : AlgebraicGeometry.Surjective c :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback δ δ) inferInstance
  have : AlgebraicGeometry.Surjective F :=
    surjective_of_isDominant_of_isClosed_range F F.isClosedMap.isClosed_range
  have hvS : AlgebraicGeometry.Surjective v := by
    refine ⟨fun y => ?_⟩
    obtain ⟨z,hz⟩ := (show Function.Surjective (⇑c) from c.surjective) y
    obtain ⟨w,hw⟩ := (show Function.Surjective (⇑F) from F.surjective) z
    refine ⟨c w,?_⟩
    have hh : c (F w) = v (c w) :=
      congrArg (fun h : T ⟶ source K => h w) hFv
    exact hh.symm.trans ((congrArg c hw).trans hz)
  have : IsDominant v := ⟨v.surjective.denseRange⟩
  have : IsProjective δ := inferInstance
  have : IsFinite v := dominant_curve_finite δ (Line.source_dim K) δ (Line.source_dim K) v hv
  change F ≫ c = c ≫ v at hFv
  have hFP : F = productMap δ δ g v hg hv := by
    apply pullback.hom_ext
    · simpa only [productMap,Category.assoc,right_fst,left_fst] using hF
    · calc
        _ = c ≫ v := hFv
        _ = _ := by
          dsimp only [productMap]
          rw [Category.assoc,right_snd,← Category.assoc,left_snd]
  have hFτ : F ≫ τ = τ := by dsimp only [τ]; rw [← Category.assoc,hF,Category.assoc,hg]
  have hmod : DML.FieldDML τ F hFτ := by
    have aux (G : T ⟶ T) (hG : G ≫ τ = τ) (h : G = productMap δ δ g v hg hv) :
        DML.FieldDML τ G hG := by
      subst G
      exact p1_product_field_dml g v hg hv
    exact aux F hFτ hFP
  have hj : e.inv ≫ π = τ := by dsimp only [τ]; rw [← hp,← Category.assoc,he']
  have sq : IsPullback e.inv τ π (𝟙 (Sp K)) :=
    .of_horiz_isIso ⟨by rw [hj,Category.comp_id]⟩
  have hcomm : F ≫ e.inv = e.inv ≫ f := by dsimp only [F]; simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]
  exact DML.FieldDML.descend hf sq hFτ hcomm hmod

end DML.Ramification
