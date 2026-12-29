import UnequalDegreeProductAll
import SurjectiveFieldDML
import SwapProductVisits

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

set_option backward.isDefEq.respectTransparency false in
theorem unequal_degree_product_field_dml_ne {K : Type} [Field K] [CharZero K]
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) [IsProjective π] [IsProjective ρ]
    [Smooth π] [Smooth ρ] [GeometricallyIntegral π] [GeometricallyIntegral ρ]
    (w : SmoothN π 1) (w' : SmoothN ρ 1)
    (u : X ⟶ X) [IsFinite u] [IsDominant u] (v : Y ⟶ Y) [IsFinite v] [IsDominant v]
    (hu : u ≫ π = π) (hv : v ≫ ρ = ρ) (hne : coverDegree u ≠ coverDegree v) :
    DML.FieldDML (pullback.fst π ρ ≫ π) (productMap π ρ u v hu hv) (by
      dsimp [productMap]
      rw [Category.assoc, ← Category.assoc (rightMap π ρ v hv), right_fst,
        ← Category.assoc, left_fst, Category.assoc, hu]) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let e := swapProduct ρ π
    let F := productMap π ρ u v hu hv
    let G := productMap ρ π v u hv hu
    have hf₁ : F ≫ pullback.fst π ρ = pullback.fst π ρ ≫ u := by
      dsimp [F, productMap]; rw [Category.assoc,right_fst,left_fst]
    have hf₂ : F ≫ pullback.snd π ρ = pullback.snd π ρ ≫ v := by
      dsimp [F, productMap]; rw [Category.assoc,right_snd,← Category.assoc,left_snd]
    have hg₁ : G ≫ pullback.fst ρ π = pullback.fst ρ π ≫ v := by
      dsimp [G, productMap]; rw [Category.assoc,right_fst,left_fst]
    have hg₂ : G ≫ pullback.snd ρ π = pullback.snd ρ π ≫ u := by
      dsimp [G, productMap]; rw [Category.assoc,right_snd,← Category.assoc,left_snd]
    have hj : e.hom ≫ pullback.fst π ρ ≫ π = pullback.fst ρ π ≫ ρ := by
      rw [← Category.assoc,swapProduct_fst,← pullback.condition]
    have hc : G ≫ e.hom = e.hom ≫ F := by
      apply pullback.hom_ext
      · rw [Category.assoc,swapProduct_fst,hg₂,Category.assoc,hf₁,← Category.assoc,swapProduct_fst]
      · rw [Category.assoc,swapProduct_snd,hg₁,Category.assoc,hf₂,← Category.assoc,swapProduct_snd]
    have hg : G ≫ pullback.fst ρ π ≫ ρ = pullback.fst ρ π ≫ ρ := by
      rw [← Category.assoc,hg₁,Category.assoc,hv]
    exact DML.FieldDML.of_surjective_semiconj _ _ e.hom hj F G _ hg hc
      (unequal_degree_product_field_dml_all ρ π w' w v u hv hu hlt)
  · exact unequal_degree_product_field_dml_all π ρ w w' u v hu hv hgt

end DML.Product
