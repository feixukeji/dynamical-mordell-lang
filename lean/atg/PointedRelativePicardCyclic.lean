import PointedRelativePicard
import P1CyclicChart

noncomputable section
namespace DML.Picard
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem relative_picard_of_pointed_p1_cyclic {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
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
    (L : X.Line) : ∃ (N : B.Line) (m : ℤ),
      ((primeLine x)^m * p.lineMap N).Isomorphic L := by
  exact relative_picard_of_pointed_p1 π dim ρ hρ p hp s hs hx hr e he
    (DML.ProjectivePlane.p1_cyclic B.Fn) L

end DML.Picard
