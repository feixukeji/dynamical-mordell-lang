import P1ProductFieldChange

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
theorem p1_product_base_change_line {K L : Type} [Field K] [Field L]
    {X : Scheme.{0}} (π : X ⟶ Sp K) (a : Sp L ⟶ Sp K) (A : X.Line) :
    (p1ProductProjection π a).lineMap
      ((pullback.fst π (lineBase K)).lineMap A *
        (pullback.snd π (lineBase K)).lineMap (lineBundle K)) =
      (pullback.fst (pullback.snd π a) (lineBase L)).lineMap
          ((pullback.fst π a).lineMap A) *
        (pullback.snd (pullback.snd π a) (lineBase L)).lineMap (lineBundle L) := by
  rw [map_mul]
  have h₁ : (p1ProductProjection π a).lineMap ((pullback.fst π (lineBase K)).lineMap A) =
      (pullback.fst (pullback.snd π a) (lineBase L)).lineMap ((pullback.fst π a).lineMap A) := by
    change (((p1ProductProjection π a).lineMap.comp (pullback.fst π (lineBase K)).lineMap) A) = _
    rw [← Scheme.Hom.comp_lineMap,p1ProductProjection_fst,Scheme.Hom.comp_lineMap]
    rfl
  have h₂ : (p1ProductProjection π a).lineMap
        ((pullback.snd π (lineBase K)).lineMap (lineBundle K)) =
      (pullback.snd (pullback.snd π a) (lineBase L)).lineMap (lineBundle L) := by
    change (((p1ProductProjection π a).lineMap.comp
      (pullback.snd π (lineBase K)).lineMap) (lineBundle K)) = _
    rw [← Scheme.Hom.comp_lineMap,p1ProductProjection_snd,Scheme.Hom.comp_lineMap]
    change (pullback.snd (pullback.snd π a) (lineBase L)).lineMap
      ((p1Projection a).lineMap (lineBundle K)) = _
    rw [p1Projection_line]
  rw [h₁,h₂]

end DML.ProjectivePlane
