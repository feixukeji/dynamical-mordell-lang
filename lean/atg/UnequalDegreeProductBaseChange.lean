import CurveDegreeBaseMap
import GeneratedClosure

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order Filter TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

section
variable {K L : Type} [Field K] [Field L] (a : Sp L ⟶ Sp K)
    {X Y : Scheme.{0}} (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K)

def degreeProductChange :
    (pullback (pullback.snd π a) (pullback.snd ρ a) : Scheme) ⟶
      (pullback π ρ : Scheme) :=
  pullback.lift
    (pullback.fst (pullback.snd π a) (pullback.snd ρ a) ≫ pullback.fst π a)
    (pullback.snd (pullback.snd π a) (pullback.snd ρ a) ≫ pullback.fst ρ a)
    (by
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc,
        pullback.condition, Category.assoc, ← pullback.condition])

@[simp] theorem degreeProductChange_fst :
    degreeProductChange a π ρ ≫ pullback.fst π ρ =
      pullback.fst (pullback.snd π a) (pullback.snd ρ a) ≫ pullback.fst π a :=
  pullback.lift_fst ..
@[simp] theorem degreeProductChange_snd :
    degreeProductChange a π ρ ≫ pullback.snd π ρ =
      pullback.snd (pullback.snd π a) (pullback.snd ρ a) ≫ pullback.fst ρ a :=
  pullback.lift_snd ..

end

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem unequal_degree_product_over {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    (a : Sp L ⟶ Sp K) [IsFinite a] (fg : (⊤ : IntermediateField ℚ L).FG)
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) [IsProjective π] [IsProjective ρ]
    [GeometricallyIntegral π] [GeometricallyIntegral ρ]
    (w : SmoothN π 1) (w' : SmoothN ρ 1)
    (u : X ⟶ X) [IsFinite u] [IsDominant u] (v : Y ⟶ Y) [IsFinite v] [IsDominant v]
    (hu : u ≫ π = π) (hv : v ≫ ρ = ρ)
    {A : X.Line} {B : Y.Line} (ha : A.IsAmple) (hb : B.IsAmple)
    (hab : coverDegree v < coverDegree u)
    (x : (pullback π ρ : Scheme).pt L) (hx : x.hom ≫ (pullback.fst π ρ ≫ π) = a)
    (W : Set (pullback π ρ : Scheme)) (hW : IsClosed W) :
    DML.Visits (productMap π ρ u v hu hv) x.support W := by
  classical
  have := w.smooth
  have := w'.smooth
  let π' := pullback.snd π a
  let ρ' := pullback.snd ρ a
  let j := pullback.fst π a
  let k := pullback.fst ρ a
  let J := degreeProductChange a π ρ
  let U := Extension.baseMap π u hu a
  let V := Extension.baseMap ρ v hv a
  have hπ' : Smooth π' := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback π a) (inferInstance : Smooth π)
  have hρ' : Smooth ρ' := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback ρ a) (inferInstance : Smooth ρ)
  have hπp : IsProjective π' := IsProjective.of_isPullback
    (IsPullback.of_hasPullback π a) inferInstance
  have hρp : IsProjective ρ' := IsProjective.of_isPullback
    (IsPullback.of_hasPullback ρ a) inferInstance
  have hπg : GeometricallyIntegral π' := inferInstanceAs (GeometricallyIntegral (pullback.snd π a))
  have hρg : GeometricallyIntegral ρ' := inferInstanceAs (GeometricallyIntegral (pullback.snd ρ a))
  have : AlgebraicGeometry.IsIntegral (pullback π a : Scheme) :=
    GeometricallyIntegral.isIntegral_of_subsingleton π'
  have : AlgebraicGeometry.IsIntegral (pullback ρ a : Scheme) :=
    GeometricallyIntegral.isIntegral_of_subsingleton ρ'
  have := IsProjective.isProper ρ'
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType ρ'
  have : AlgebraicGeometry.IsIntegral (pullback π' ρ' : Scheme) := inferInstance
  have hπdim : topologicalKrullDim (pullback π a : Scheme) = 1 :=
    (DML.Extension.dimension π a j π' (.of_hasPullback ..)).trans (dim_curve w)
  have hρdim : topologicalKrullDim (pullback ρ a : Scheme) = 1 :=
    (DML.Extension.dimension ρ a k ρ' (.of_hasPullback ..)).trans (dim_curve w')
  have hπn : SmoothN π' 1 := ⟨inferInstance, fun z => by
    rw [Scheme.Hom.rdim_baseChange (IsPullback.of_hasPullback π a), w.rdim]⟩
  have hρn : SmoothN ρ' 1 := ⟨inferInstance, fun z => by
    rw [Scheme.Hom.rdim_baseChange (IsPullback.of_hasPullback ρ a), w'.rdim]⟩
  have hpr : Smooth (pullback.fst π' ρ') := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback π' ρ').flip (inferInstance : Smooth ρ')
  let τ := pullback.fst π' ρ' ≫ π'
  have hτ : SmoothN τ 2 := ⟨inferInstance, fun z => by
    dsimp [τ]
    rw [Scheme.Hom.rdim_comp, hπn.rdim,
      Scheme.Hom.rdim_baseChange (IsPullback.of_hasPullback π' ρ').flip, hρn.rdim]⟩
  have hτd := (dim_surface hτ).le
  have hj : IsFinite j := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback π a).flip (inferInstance : IsFinite a)
  have hk : IsFinite k := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback ρ a).flip (inferInstance : IsFinite a)
  have hj' : IsAffineHom j := inferInstance
  have hk' : IsAffineHom k := inferInstance
  have hU : U ≫ π' = π' := Extension.over ..
  have hV : V ≫ ρ' = ρ' := Extension.over ..
  have hUj : U ≫ j = j ≫ u := (Extension.square π u hu a).w.symm
  have hVk : V ≫ k = k ≫ v := (Extension.square ρ v hv a).w.symm
  have : IsFinite U := MorphismProperty.of_isPullback (DML.Extension.square π u hu a) inferInstance
  have : IsFinite V := MorphismProperty.of_isPullback (DML.Extension.square ρ v hv a) inferInstance
  have : IsDominant U := curve_baseMap_dominant π u hu a
  have : IsDominant V := curve_baseMap_dominant ρ v hv a
  have hab' : coverDegree V < coverDegree U := by
    dsimp [U,V]
    rw [curve_degree_baseMap ρ w' v hv a, curve_degree_baseMap π w u hu a]
    exact hab
  let x₁ : Sp L ⟶ (pullback π a : Scheme) :=
    pullback.lift (x.hom ≫ pullback.fst π ρ) (𝟙 _) (by
      rw [Category.assoc, Category.id_comp]
      exact hx)
  let x₂ : Sp L ⟶ (pullback ρ a : Scheme) :=
    pullback.lift (x.hom ≫ pullback.snd π ρ) (𝟙 _) (by
      rw [Category.assoc, ← pullback.condition, Category.id_comp]
      exact hx)
  have hx₁ : x₁ ≫ π' = 𝟙 _ := pullback.lift_snd ..
  have hx₂ : x₂ ≫ ρ' = 𝟙 _ := pullback.lift_snd ..
  let x' : (pullback π' ρ' : Scheme).pt L :=
    ⟨pullback.lift x₁ x₂ (by rw [hx₁,hx₂])⟩
  have hx' : x'.hom ≫ (pullback.fst π' ρ' ≫ π') = 𝟙 _ := by
    dsimp [x']
    rw [← Category.assoc,pullback.lift_fst,hx₁]
  have hxJ : J.pt x' = x := by
    apply Scheme.pt.ext
    change x'.hom ≫ J = x.hom
    apply pullback.hom_ext
    · dsimp [J,x',x₁]
      rw [Category.assoc,degreeProductChange_fst,← Category.assoc,pullback.lift_fst,
        pullback.lift_fst]
    · dsimp [J,x',x₂]
      rw [Category.assoc,degreeProductChange_snd,← Category.assoc,pullback.lift_snd,
        pullback.lift_fst]
  let G := productMap π' ρ' U V hU hV
  let F := productMap π ρ u v hu hv
  have g₁ : G ≫ pullback.fst π' ρ' = pullback.fst π' ρ' ≫ U := by
    dsimp [G,productMap]
    rw [Category.assoc,right_fst,left_fst]
  have g₂ : G ≫ pullback.snd π' ρ' = pullback.snd π' ρ' ≫ V := by
    dsimp [G,productMap]
    rw [Category.assoc,right_snd,← Category.assoc,left_snd]
  have f₁ : F ≫ pullback.fst π ρ = pullback.fst π ρ ≫ u := by
    dsimp [F,productMap]
    rw [Category.assoc,right_fst,left_fst]
  have f₂ : F ≫ pullback.snd π ρ = pullback.snd π ρ ≫ v := by
    dsimp [F,productMap]
    rw [Category.assoc,right_snd,← Category.assoc,left_snd]
  have j₁ : J ≫ pullback.fst π ρ = pullback.fst π' ρ' ≫ j := degreeProductChange_fst ..
  have j₂ : J ≫ pullback.snd π ρ = pullback.snd π' ρ' ≫ k := degreeProductChange_snd ..
  have hJF : G ≫ J = J ≫ F := by
    apply pullback.hom_ext
    · calc
        (G ≫ J) ≫ pullback.fst π ρ = (G ≫ pullback.fst π' ρ') ≫ j := by
          rw [Category.assoc,j₁,← Category.assoc]
        _ = (pullback.fst π' ρ' ≫ j) ≫ u := by rw [g₁,Category.assoc,hUj,← Category.assoc]
        _ = (J ≫ F) ≫ pullback.fst π ρ := by rw [← j₁,Category.assoc,Category.assoc,← f₁]
    · calc
        (G ≫ J) ≫ pullback.snd π ρ = (G ≫ pullback.snd π' ρ') ≫ k := by
          rw [Category.assoc,j₂,← Category.assoc]
        _ = (pullback.snd π' ρ' ≫ k) ≫ v := by rw [g₂,Category.assoc,hVk,← Category.assoc]
        _ = (J ≫ F) ≫ pullback.snd π ρ := by rw [← j₂,Category.assoc,Category.assoc,← f₂]
  have hh := unequal_degree_product_rational fg π' ρ' hπn hρn hτd hπdim hρdim U V hU hV
    (ha.pull_affine j) (hb.pull_affine k) hab' x' hx'
    (⇑J ⁻¹' W) (hW.preimage J.continuous)
  have hh' := (DML.lift_visits J hJF x'.support W).mp hh
  rw [← Scheme.pt.support_pt, hxJ] at hh'
  exact hh'

end DML.Product
