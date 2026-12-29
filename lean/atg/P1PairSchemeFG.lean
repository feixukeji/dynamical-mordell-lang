import P1ProductNonPCF
import P1PairFieldChange
import ProductPCFCriterion
import SwapProductVisits
import SurjectiveFieldDML

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification DML.ProjectivePlane
attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false in
theorem product_scheme_dml_swap {K : Type} [Field K] {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) (u : X ⟶ X) (v : Y ⟶ Y)
    (hu : u ≫ π = π) (hv : v ≫ ρ = ρ)
    (h : DML.SchemeDML (productMap ρ π v u hv hu)) :
    DML.SchemeDML (productMap π ρ u v hu hv) := by
  let e := swapProduct π ρ
  let F := productMap π ρ u v hu hv
  let G := productMap ρ π v u hv hu
  have f₁ : F ≫ pullback.fst π ρ = pullback.fst π ρ ≫ u := by
    dsimp [F,productMap]; rw [Category.assoc,right_fst,left_fst]
  have f₂ : F ≫ pullback.snd π ρ = pullback.snd π ρ ≫ v := by
    dsimp [F,productMap]; rw [Category.assoc,right_snd,← Category.assoc,left_snd]
  have g₁ : G ≫ pullback.fst ρ π = pullback.fst ρ π ≫ v := by
    dsimp [G,productMap]; rw [Category.assoc,right_fst,left_fst]
  have g₂ : G ≫ pullback.snd ρ π = pullback.snd ρ π ≫ u := by
    dsimp [G,productMap]; rw [Category.assoc,right_snd,← Category.assoc,left_snd]
  have hc : G ≫ e.inv = e.inv ≫ F := by
    apply pullback.hom_ext
    · calc
        (G ≫ e.inv) ≫ pullback.fst π ρ = G ≫ pullback.snd ρ π := by
          dsimp [e]; rw [Category.assoc,swapProduct_inv_fst]
        _ = pullback.snd ρ π ≫ u := g₂
        _ = (e.inv ≫ F) ≫ pullback.fst π ρ := by
          dsimp [e]; rw [Category.assoc,f₁,← Category.assoc,swapProduct_inv_fst]
    · calc
        (G ≫ e.inv) ≫ pullback.snd π ρ = G ≫ pullback.fst ρ π := by
          dsimp [e]; rw [Category.assoc,swapProduct_inv_snd]
        _ = pullback.fst ρ π ≫ v := g₁
        _ = (e.inv ≫ F) ≫ pullback.snd π ρ := by
          dsimp [e]; rw [Category.assoc,f₂,← Category.assoc,swapProduct_inv_snd]
  intro x W hW
  have hh := (DML.lift_visits e.inv hc (e.hom x) W).mp
    (h (e.hom x) _ (hW.preimage e.inv.continuous))
  have hx : e.inv (e.hom x) = x := by rw [← Scheme.Hom.comp_apply,e.hom_inv_id]; rfl
  rwa [hx] at hh

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
theorem p1_product_scheme_dml_fg {K : Type} [Field K] [CharZero K]
    (fg : (⊤ : IntermediateField ℚ K).FG)
    (u v : source K ⟶ source K) [IsFinite u] [IsFinite v] [IsDominant u] [IsDominant v]
    (hu : u ≫ lineBase K = lineBase K) (hv : v ≫ lineBase K = lineBase K)
    (hd : coverDegree u = coverDegree v) :
    DML.SchemeDML (productMap (lineBase K) (lineBase K) u v hu hv) := by
  classical
  have : AlgebraicGeometry.IsIntegral (source K) := Line.integral_source K
  have : GeometricallyIntegral (lineBase K) := p1_geometricallyIntegral K
  have : IsProjective (lineBase K) := inferInstance
  have w := Line.source_smooth K
  let a := geomBase K
  let ρ := lineBase K
  let ρ' := lineBase (AlgebraicClosure K)
  let U := p1BaseMap a u
  let V := p1BaseMap a v
  have : AlgebraicGeometry.IsIntegral (source (AlgebraicClosure K)) :=
    Line.integral_source _
  have : GeometricallyIntegral ρ' := p1_geometricallyIntegral _
  have : GeometricallyIntegral ρ := p1_geometricallyIntegral _
  have : IsProjective ρ' := inferInstanceAs (IsProjective (lineBase (AlgebraicClosure K)))
  have : IsFinite U := (p1BaseMap_finite_dominant a u hu).1
  have : IsDominant U := (p1BaseMap_finite_dominant a u hu).2
  have : IsFinite V := (p1BaseMap_finite_dominant a v hv).1
  have : IsDominant V := (p1BaseMap_finite_dominant a v hv).2
  have hdeg : coverDegree U = coverDegree V := by
    rw [p1BaseMap_degree a u hu,p1BaseMap_degree a v hv,hd]
  by_cases hvp : LinePCF V
  · by_cases hup : LinePCF U
    · let τ := pullback.fst ρ ρ ≫ ρ
      let τ' := pullback.fst ρ' ρ' ≫ ρ'
      let F := productMap ρ ρ u v hu hv
      let G := productMap ρ' ρ' U V (p1BaseMap_over a u) (p1BaseMap_over a v)
      have hF : F ≫ τ = τ := by
        dsimp [F,τ,productMap]
        rw [Category.assoc,← Category.assoc (rightMap ρ ρ v hv),right_fst,
          ← Category.assoc,left_fst,Category.assoc,hu]
      have hG : G ≫ τ' = τ' := by
        dsimp [G,τ',productMap]
        rw [Category.assoc,← Category.assoc (rightMap ρ' ρ' V (p1BaseMap_over a v)),right_fst,
          ← Category.assoc,left_fst,Category.assoc,p1BaseMap_over]
      have sq : IsPullback (p1PairProjection a) τ' τ a := p1Pair_square a
      have hc : G ≫ p1PairProjection a = p1PairProjection a ≫ F := p1Pair_comm a u v hu hv
      obtain ⟨_,hD⟩ := product_pcf_field_dml ρ' ρ'
        (Line.source_smooth _) (Line.source_smooth _) U V
        (p1BaseMap_over a u) (p1BaseMap_over a v) hup hvp
      exact DML.FieldDML.to_scheme τ F hF (DML.FieldDML.descend hF sq hG hc hD)
    · exact product_scheme_dml_swap ρ ρ u v hu hv
        (equal_p1_product_nonpcf_scheme_fg fg ρ w v u hv hu hd.symm hup)
  · exact equal_p1_product_nonpcf_scheme_fg fg ρ w u v hu hv hd hvp

end DML.Product
