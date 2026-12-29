import SectionP1Comparison
import GenericSectionGenerator

noncomputable section
namespace DML.Picard
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem relative_picard_of_pointed_p1 {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (hρ : SmoothN ρ 1)
    (p : X ⟶ B) [Smooth p] [IsProjective p] [IsDominant p] [GeometricallyIntegral p]
    (hp : p ≫ ρ = π)
    [AlgebraicGeometry.IsIntegral (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme)]
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 B)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅
      ProjectiveLine (Sp B.Fn))
    (he : (pullback.lift (B.fromSpecStalk (genericPoint B) ≫ s) (𝟙 _)
        (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]) :
          Sp B.Fn ⟶ (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme)) ≫ e.hom =
        ProjectiveLine.center (Sp B.Fn) 1)
    (hcyc : ∀ D : (ProjectiveLine (Sp B.Fn)).Line, ∃ m : ℤ,
      ((PSpace.relO1 (Sp B.Fn) (Fin 2))^m).Isomorphic D)
    (L : X.Line) : ∃ (N : B.Line) (m : ℤ),
      ((primeLine x)^m * p.lineMap N).Isomorphic L := by
  classical
  let j := pullback.fst p (B.fromSpecStalk (genericPoint B))
  obtain ⟨t,ht⟩ := generic_section_cut π dim p s hs hx hr
  have hs1 : (j.lineMap (primeLine x)).Isomorphic
      (e.hom.lineMap (PSpace.relO1 (Sp B.Fn) (Fin 2))) :=
    section_p1_comparison e _ he ht
  apply relative_picard_of_generic_generator π dim ρ hρ p hp x ?_ L
  intro D
  obtain ⟨m,hm⟩ := hcyc (e.inv.lineMap (j.lineMap D))
  have heq : e.hom.lineMap (e.inv.lineMap (j.lineMap D)) = j.lineMap D := by
    change (e.hom.lineMap.comp e.inv.lineMap) _ = _
    rw [← Scheme.Hom.comp_lineMap, e.hom_inv_id, Scheme.Hom.id_lineMap]
    rfl
  have hm' := hm.pull e.hom
  rw [heq, map_zpow] at hm'
  exact ⟨m, ((hs1.zpow m).trans hm').symm⟩

end DML.Picard
