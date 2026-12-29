module

public import PlaneTower

/-! Realize a base change again as the standard coordinate plane. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set

theorem plane_change_map {K F : Type} [Field K] [Field F]
    (e : Sp F ⟶ Sp K) (f : space K ⟶ space K) (hf : f ≫ base K = base K) :
    ∃ g : space F ⟶ space F, g ≫ base F = base F ∧
      g ≫ prod.map e (𝟙 (PSpace (Fin 3))) = prod.map e (𝟙 _) ≫ f ∧
      (DML.SchemeDML g → DML.SchemeDML (DML.Extension.baseMap (base K) f hf e)) := by
  let j : space F ⟶ space K := prod.map e (𝟙 _)
  let t := DML.Extension.baseMap (base K) f hf e
  have sq : IsPullback j (base F) (base K) e := plane_square e
  have pb : IsPullback (pullback.fst (base K) e) (pullback.snd (base K) e)
      (base K) e := .of_hasPullback ..
  let a : space F ≅ pullback (base K) e := sq.isoIsPullback _ _ pb
  have ha : a.hom ≫ pullback.fst (base K) e = j := sq.isoIsPullback_hom_fst _ _ pb
  have hb : a.hom ≫ pullback.snd (base K) e = base F := sq.isoIsPullback_hom_snd _ _ pb
  let g : space F ⟶ space F := a.hom ≫ t ≫ a.inv
  have he : g ≫ a.hom = a.hom ≫ t := by simp [g, Category.assoc]
  have hg : g ≫ base F = base F := by
    rw [← hb, ← Category.assoc, he, Category.assoc, DML.Extension.over]
  have hj : g ≫ j = j ≫ f := by
    rw [← ha, ← Category.assoc, he, Category.assoc,
      ← (DML.Extension.square (base K) f hf e).w, ← Category.assoc, ha]
  refine ⟨g,hg,hj,?_⟩
  intro h x Y hY
  have hx : a.hom (a.inv x) = x := by
    change (a.inv ≫ a.hom) x = x
    simp
  rw [← hx, ← DML.lift_visits a.hom he]
  exact h _ _ (hY.preimage a.hom.continuous)

theorem plane_change_height {K F : Type} [Field K] [Field F]
    (e : Sp F ⟶ Sp K) {Y : Scheme.{0}} (j : Y ⟶ space K) (q : Y ⟶ Sp F)
    (sq : IsPullback j q (base K) e) : ∃ y : Y, Order.height y = 1 := by
  let a : Y ≅ space F := sq.isoIsPullback _ _ (plane_square e)
  obtain ⟨x,hx,_⟩ := DML.Picard.planeChart_boundary F 0
  exact ⟨a.inv x, (a.inv.height_of_isClosedImmersion x).trans hx⟩

end DML.ProjectivePlane
