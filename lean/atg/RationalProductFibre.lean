import ProperFibreDescent

/-! In a product over a field, a rational first coordinate and the
second coordinate determine a point, including nonclosed points. -/
noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {Y Z : Scheme.{0}}
    (ρ : Y ⟶ Sp K) (τ : Z ⟶ Sp K)

theorem rational_product_fibre (i : Sp K ⟶ Y) [IsClosedImmersion i]
    (hi : i ≫ ρ = 𝟙 _) {x y : (pullback ρ τ : Scheme)}
    (hx : pullback.fst ρ τ x = i (IsLocalRing.closedPoint K))
    (hy : pullback.fst ρ τ y = i (IsLocalRing.closedPoint K))
    (h : pullback.snd ρ τ x = pullback.snd ρ τ y) : x = y := by
  let W : Scheme.{0} := pullback ρ τ
  let c : Z ⟶ W := pullback.lift (τ ≫ i) (𝟙 _) (by rw [Category.assoc,hi,Category.comp_id,Category.id_comp])
  have hc₁ : c ≫ pullback.fst ρ τ = τ ≫ i := pullback.lift_fst ..
  have hc₂ : c ≫ pullback.snd ρ τ = 𝟙 _ := pullback.lift_snd ..
  have eq (z : W) (hz : pullback.fst ρ τ z = i (IsLocalRing.closedPoint K)) :
      z = c (pullback.snd ρ τ z) := by
    let a := W.fromSpecResidueField z
    let r := a ≫ pullback.fst ρ τ
    have hr : range r ⊆ range i := by
      rintro _ ⟨w,rfl⟩
      refine ⟨IsLocalRing.closedPoint K,?_⟩
      change i (IsLocalRing.closedPoint K) = pullback.fst ρ τ (a w)
      rw [show a w = z from W.fromSpecResidueField_apply z w]
      exact hz.symm
    obtain ⟨k,hk⟩ := IsClosedImmersion.exists_lift_of_reduced r i hr
    have kk : k = a ≫ pullback.snd ρ τ ≫ τ := by
      calc
        k = k ≫ i ≫ ρ := by rw [hi,Category.comp_id]
        _ = r ≫ ρ := by rw [← Category.assoc,hk]
        _ = a ≫ pullback.snd ρ τ ≫ τ := by unfold r; rw [Category.assoc,pullback.condition]
    have hh : a = a ≫ pullback.snd ρ τ ≫ c := by
      apply pullback.hom_ext
      · rw [Category.assoc a,Category.assoc, hc₁]
        calc
          _ = k ≫ i := hk.symm
          _ = _ := by rw [kk]; simp only [Category.assoc]
      · rw [Category.assoc a,Category.assoc,hc₂,Category.comp_id]
    let w : Sp (W.residueField z) := Classical.ofNonempty
    have e := congrArg (fun (g : Sp (W.residueField z) ⟶ W) => g w) hh
    simpa only [Scheme.Hom.comp_apply,show a w = z from W.fromSpecResidueField_apply z w] using e
  exact (eq x hx).trans ((congrArg c h).trans (eq y hy).symm)

end DML
