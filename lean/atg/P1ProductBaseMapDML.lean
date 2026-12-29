import EtaleP1ProductFG
import P1ProductFieldChange

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification DML.ProjectivePlane
attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem equal_etale_p1_product_baseMap {K L : Type} [Field K] [Field L]
    [CharZero L] (fg : (⊤ : IntermediateField ℚ L).FG) {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (w : SmoothN π 1)
    (u : X ⟶ X) [IsFinite u] [IsDominant u] [Etale u]
    (v : source K ⟶ source K) [IsFinite v] [IsDominant v]
    (hu : u ≫ π = π) (hv : v ≫ lineBase K = lineBase K)
    (hdeg : coverDegree u = coverDegree v) (a : Sp L ⟶ Sp K) :
    DML.SchemeDML (DML.Extension.baseMap (pullback.fst π (lineBase K) ≫ π)
      (productMap π (lineBase K) u v hu hv) (by
        dsimp [productMap]
        rw [Category.assoc, ← Category.assoc (rightMap π (lineBase K) v hv), right_fst,
          ← Category.assoc, left_fst, Category.assoc, hu]) a) := by
  let ρ := lineBase K
  let π' := pullback.snd π a
  let ρ' := lineBase L
  let J := p1ProductProjection π a
  let τ := pullback.fst π ρ ≫ π
  let τ' := pullback.fst π' ρ' ≫ π'
  let F := productMap π ρ u v hu hv
  let U := DML.Extension.baseMap π u hu a
  let V := p1BaseMap a v
  have hU : U ≫ π' = π' := DML.Extension.over ..
  have hV : V ≫ ρ' = ρ' := p1BaseMap_over a v
  have : AlgebraicGeometry.IsIntegral (pullback π a : Scheme) := GeometricallyIntegral.isIntegral_of_subsingleton π'
  have : IsProjective π' := IsProjective.of_isPullback (.of_hasPullback π a) inferInstance
  have : Smooth π' := MorphismProperty.of_isPullback (.of_hasPullback π a) (inferInstance : Smooth π)
  have : GeometricallyIntegral π' := inferInstanceAs (GeometricallyIntegral (pullback.snd π a))
  have w₁ : SmoothN π' 1 := ⟨inferInstance, fun z => by
    rw [Scheme.Hom.rdim_baseChange (IsPullback.of_hasPullback π a), w.rdim]⟩
  have : IsFinite U := MorphismProperty.of_isPullback (DML.Extension.square π u hu a) inferInstance
  have : IsDominant U := curve_baseMap_dominant π u hu a
  have : Etale U := MorphismProperty.of_isPullback (DML.Extension.square π u hu a) inferInstance
  obtain ⟨_,_⟩ := p1BaseMap_finite_dominant a v hv
  have hdU : coverDegree U = coverDegree u := curve_degree_baseMap π w u hu a
  have hdV : coverDegree V = coverDegree v := p1BaseMap_degree a v hv
  have Gdml := equal_etale_p1_product_scheme_dml fg π' w₁ U V hU hV
    (hdU.trans (hdeg.trans hdV.symm))
  have hF : F ≫ τ = τ := by
    dsimp [F,τ,productMap]
    rw [Category.assoc, ← Category.assoc (rightMap π ρ v hv), right_fst,
      ← Category.assoc,left_fst,Category.assoc,hu]
  have sq : IsPullback J τ' τ a := p1_product_base_change π a
  let E := sq.isoPullback
  have hE : E.hom ≫ pullback.fst τ a = J := sq.isoPullback_hom_fst
  have hE' : E.hom ≫ pullback.snd τ a = τ' := sq.isoPullback_hom_snd
  let G := productMap π' ρ' U V hU hV
  let H := DML.Extension.baseMap τ F hF a
  have hJ : G ≫ J = J ≫ F := p1_product_base_change_comm π a u v hu hv
  have hc : G ≫ E.hom = E.hom ≫ H := by
    have hH : H ≫ pullback.fst τ a = pullback.fst τ a ≫ F := pullback.lift_fst ..
    have hG : G ≫ τ' = τ' := by
      dsimp [G,τ',productMap]
      rw [Category.assoc, ← Category.assoc (rightMap π' ρ' V hV), right_fst,
        ← Category.assoc,left_fst,Category.assoc,hU]
    apply pullback.hom_ext
    · rw [Category.assoc,hE,hJ,Category.assoc,hH,← Category.assoc,hE]
    · rw [Category.assoc,hE',hG,Category.assoc,DML.Extension.over,hE']
  intro x Z hZ
  obtain ⟨y,rfl⟩ := E.hom.surjective x
  exact (DML.lift_visits E.hom hc y Z).mp (Gdml y _ (hZ.preimage E.hom.continuous))

end DML.Product
