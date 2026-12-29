import UnequalDegreeProductScheme
import AlgebraicDescent

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification

set_option backward.isDefEq.respectTransparency false in
theorem degreeProductChange_pullback {K L : Type} [Field K] [Field L]
    (a : Sp L ⟶ Sp K) {X Y : Scheme.{0}} (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) :
    IsPullback (degreeProductChange a π ρ)
      (pullback.fst (pullback.snd π a) (pullback.snd ρ a) ≫ pullback.snd π a)
      (pullback.fst π ρ ≫ π) a := by
  let π' := pullback.snd π a
  let ρ' := pullback.snd ρ a
  let J := degreeProductChange a π ρ
  have hj₁ : J ≫ pullback.fst π ρ =
      pullback.fst π' ρ' ≫ pullback.fst π a := degreeProductChange_fst ..
  have hj₂ : J ≫ pullback.snd π ρ =
      pullback.snd π' ρ' ≫ pullback.fst ρ a := degreeProductChange_snd ..
  have hw : J ≫ (pullback.fst π ρ ≫ π) = (pullback.fst π' ρ' ≫ π') ≫ a := by
    rw [← Category.assoc,hj₁,Category.assoc,pullback.condition,← Category.assoc]
  refine .mk' hw ?_ ?_
  · intro T b c hb hc
    have hjx (t : T ⟶ (pullback π' ρ' : Scheme)) :
        (t ≫ J) ≫ pullback.fst π ρ = (t ≫ pullback.fst π' ρ') ≫ pullback.fst π a := by
      rw [Category.assoc,hj₁,← Category.assoc]
    have hjy (t : T ⟶ (pullback π' ρ' : Scheme)) :
        (t ≫ J) ≫ pullback.snd π ρ = (t ≫ pullback.snd π' ρ') ≫ pullback.fst ρ a := by
      rw [Category.assoc,hj₂,← Category.assoc]
    have hx : b ≫ pullback.fst π' ρ' = c ≫ pullback.fst π' ρ' := by
      apply pullback.hom_ext
      · rw [← hjx b,← hjx c,hb]
      · exact hc
    have hy : b ≫ pullback.snd π' ρ' = c ≫ pullback.snd π' ρ' := by
      apply pullback.hom_ext
      · rw [← hjy b,← hjy c,hb]
      · calc
          (b ≫ pullback.snd π' ρ') ≫ ρ' = b ≫ (pullback.fst π' ρ' ≫ π') := by
            rw [Category.assoc,pullback.condition]
          _ = c ≫ (pullback.fst π' ρ' ≫ π') := by
            simpa only [Category.assoc] using congrArg (· ≫ π') hx
          _ = (c ≫ pullback.snd π' ρ') ≫ ρ' := by rw [Category.assoc,pullback.condition]
    apply pullback.hom_ext
    · exact hx
    · exact hy
  · intro T b c hbc
    let b₁ := pullback.lift (b ≫ pullback.fst π ρ) c
      (by rw [Category.assoc]; exact hbc)
    let b₂ := pullback.lift (b ≫ pullback.snd π ρ) c
      (by rw [Category.assoc,← pullback.condition]; exact hbc)
    have hb₁ : b₁ ≫ π' = c := pullback.lift_snd ..
    have hb₂ : b₂ ≫ ρ' = c := pullback.lift_snd ..
    let d := pullback.lift b₁ b₂ (hb₁.trans hb₂.symm)
    have hd₁ : d ≫ pullback.fst π' ρ' = b₁ := pullback.lift_fst ..
    have hd₂ : d ≫ pullback.snd π' ρ' = b₂ := pullback.lift_snd ..
    refine ⟨d,?_,?_⟩
    · apply pullback.hom_ext
      · change (d ≫ J) ≫ pullback.fst π ρ = b ≫ pullback.fst π ρ
        rw [Category.assoc,hj₁,← Category.assoc,hd₁]
        exact pullback.lift_fst ..
      · change (d ≫ J) ≫ pullback.snd π ρ = b ≫ pullback.snd π ρ
        rw [Category.assoc,hj₂,← Category.assoc,hd₂]
        exact pullback.lift_fst ..
    · rw [← Category.assoc,hd₁,hb₁]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem unequal_degree_product_baseMap {K L : Type} [Field K] [Field L]
    [CharZero L] (fg : (⊤ : IntermediateField ℚ L).FG) {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) [IsProjective π] [IsProjective ρ]
    [Smooth π] [Smooth ρ] [GeometricallyIntegral π] [GeometricallyIntegral ρ]
    (w : SmoothN π 1) (w' : SmoothN ρ 1)
    (u : X ⟶ X) [IsFinite u] [IsDominant u] (v : Y ⟶ Y) [IsFinite v] [IsDominant v]
    (hu : u ≫ π = π) (hv : v ≫ ρ = ρ) (hab : coverDegree v < coverDegree u)
    {A : X.Line} {B : Y.Line} (ha : A.IsAmple) (hb : B.IsAmple) (a : Sp L ⟶ Sp K) :
    DML.SchemeDML (DML.Extension.baseMap (pullback.fst π ρ ≫ π)
      (productMap π ρ u v hu hv) (by
        dsimp [productMap]
        rw [Category.assoc, ← Category.assoc (rightMap π ρ v hv), right_fst,
          ← Category.assoc, left_fst, Category.assoc, hu]) a) := by
  classical
  let π' := pullback.snd π a
  let ρ' := pullback.snd ρ a
  let j := pullback.fst π a
  let k := pullback.fst ρ a
  let J := degreeProductChange a π ρ
  let τ := pullback.fst π ρ ≫ π
  let τ' := pullback.fst π' ρ' ≫ π'
  let F := productMap π ρ u v hu hv
  let U := DML.Extension.baseMap π u hu a
  let V := DML.Extension.baseMap ρ v hv a
  have : IsIntegral (pullback π a : Scheme) := GeometricallyIntegral.isIntegral_of_subsingleton π'
  have : IsIntegral (pullback ρ a : Scheme) := GeometricallyIntegral.isIntegral_of_subsingleton ρ'
  have : IsProjective π' := IsProjective.of_isPullback (.of_hasPullback π a) inferInstance
  have : IsProjective ρ' := IsProjective.of_isPullback (.of_hasPullback ρ a) inferInstance
  have : Smooth π' := MorphismProperty.of_isPullback (.of_hasPullback π a) (inferInstance : Smooth π)
  have : Smooth ρ' := MorphismProperty.of_isPullback (.of_hasPullback ρ a) (inferInstance : Smooth ρ)
  have : GeometricallyIntegral π' := inferInstanceAs (GeometricallyIntegral (pullback.snd π a))
  have : GeometricallyIntegral ρ' := inferInstanceAs (GeometricallyIntegral (pullback.snd ρ a))
  have w₁ : SmoothN π' 1 := ⟨inferInstance, fun z => by
    rw [Scheme.Hom.rdim_baseChange (IsPullback.of_hasPullback π a), w.rdim]⟩
  have w₂ : SmoothN ρ' 1 := ⟨inferInstance, fun z => by
    rw [Scheme.Hom.rdim_baseChange (IsPullback.of_hasPullback ρ a), w'.rdim]⟩
  have hU : U ≫ π' = π' := DML.Extension.over ..
  have hV : V ≫ ρ' = ρ' := DML.Extension.over ..
  have : IsFinite U := MorphismProperty.of_isPullback (DML.Extension.square π u hu a) inferInstance
  have : IsFinite V := MorphismProperty.of_isPullback (DML.Extension.square ρ v hv a) inferInstance
  have : IsDominant U := curve_baseMap_dominant π u hu a
  have : IsDominant V := curve_baseMap_dominant ρ v hv a
  have hdeg : coverDegree V < coverDegree U := by
    dsimp [U,V]
    rw [curve_degree_baseMap ρ w' v hv a, curve_degree_baseMap π w u hu a]
    exact hab
  have hj : IsAffineHom j := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback π a).flip inferInstance
  have hk : IsAffineHom k := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback ρ a).flip inferInstance
  have := IsProjective.isProper ρ'
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType ρ'
  have : AlgebraicGeometry.IsIntegral (pullback π' ρ' : Scheme) := inferInstance
  have Gdml := unequal_degree_product_scheme_dml fg π' ρ' w₁ w₂ U V hU hV hdeg
    (ha.pull_affine j) (hb.pull_affine k)
  have hF : F ≫ τ = τ := by
    dsimp [F,τ,productMap]
    rw [Category.assoc, ← Category.assoc (rightMap π ρ v hv), right_fst,
      ← Category.assoc, left_fst, Category.assoc, hu]
  have sq : IsPullback J τ' τ a := degreeProductChange_pullback a π ρ
  let E : (pullback π' ρ' : Scheme) ≅ (pullback τ a : Scheme) := sq.isoPullback
  have hE : E.hom ≫ pullback.fst τ a = J := by
    dsimp [E]
    exact IsPullback.isoPullback_hom_fst ..
  have hE' : E.hom ≫ pullback.snd τ a = τ' := by
    dsimp [E]
    exact IsPullback.isoPullback_hom_snd ..
  let G := productMap π' ρ' U V hU hV
  let H := DML.Extension.baseMap τ F hF a
  have hJ : G ≫ J = J ≫ F := by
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
    have hUj : U ≫ j = j ≫ u := (DML.Extension.square π u hu a).w.symm
    have hVk : V ≫ k = k ≫ v := (DML.Extension.square ρ v hv a).w.symm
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
  have hEH : G ≫ E.hom = E.hom ≫ H := by
    have hH : H ≫ pullback.fst τ a = pullback.fst τ a ≫ F := pullback.lift_fst ..
    have hG : G ≫ τ' = τ' := by
      dsimp [G,τ',productMap]
      rw [Category.assoc, ← Category.assoc (rightMap π' ρ' V hV), right_fst,
        ← Category.assoc, left_fst, Category.assoc, hU]
    apply pullback.hom_ext
    · calc
        (G ≫ E.hom) ≫ pullback.fst τ a = G ≫ J := by rw [Category.assoc,hE]
        _ = J ≫ F := hJ
        _ = (E.hom ≫ H) ≫ pullback.fst τ a := by rw [Category.assoc,hH,← Category.assoc,hE]
    · calc
        (G ≫ E.hom) ≫ pullback.snd τ a = τ' := by rw [Category.assoc,hE',hG]
        _ = (E.hom ≫ H) ≫ pullback.snd τ a := by
          rw [Category.assoc]
          change τ' = E.hom ≫ (DML.Extension.baseMap τ F hF a ≫ pullback.snd τ a)
          rw [DML.Extension.over,hE']
  intro x W hW
  let z := E.inv x
  have hh := Gdml z _ (hW.preimage E.hom.continuous)
  have hh' := (DML.lift_visits E.hom hEH z W).mp hh
  have hz : E.hom z = x := by
    change (E.inv ≫ E.hom) x = x
    rw [E.inv_hom_id]
    rfl
  rwa [hz] at hh'

end DML.Product
