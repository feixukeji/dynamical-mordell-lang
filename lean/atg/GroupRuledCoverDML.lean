import GroupCoverRefinedLift
import EllipticRuledLiftDML

noncomputable section
namespace DML.Elliptic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification DML.ProjectivePlane

set_option backward.isDefEq.respectTransparency false in
theorem group_ruled_cover_dml {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {D B : AGp (Sp K)} (hD : D.Good) (hB : B.Good)
    [IsProper D.alg.π] [IsProjective B.alg.π]
    [AlgebraicGeometry.IsIntegral B.alg.X]
    (w : SmoothN B.alg.π 1) (hcan : degree (canonical B.alg.π) = 0)
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (p : X ⟶ B.alg.X) [IsProjective p] [Smooth p] [GeometricallyIntegral p]
    (hp : p ≫ B.alg.π = π)
    (a : D.alg.X ⟶ B.alg.X) [IsFinite a] [Etale a] [AlgebraicGeometry.Surjective a]
    (ha : a ≫ B.alg.π = D.alg.π)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : B.alg.X ⟶ B.alg.X) [IsFinite g] [IsDominant g]
    (hg : g ≫ B.alg.π = B.alg.π) (hc : f ≫ p = p ≫ g)
    (E : (pullback p a : Scheme) ≅ (pullback (a ≫ B.alg.π) (lineBase K) : Scheme))
    (hE : E.hom ≫ pullback.fst (a ≫ B.alg.π) (lineBase K) = pullback.snd p a) :
    DML.FieldDML π f hf := by
  have := IsProjective.isProper B.alg.π
  obtain ⟨a',_,_,_,ha',E',he',G,hG⟩ := group_cover_refined_lift hD hB p a ha g hg E hE
  have : IsProjective (a' ≫ B.alg.π) := ha'.symm ▸ inferInstance
  have : IsDominant a' := ⟨a'.surjective.denseRange⟩
  have wa' : SmoothN (a' ≫ B.alg.π) 1 := ha'.symm ▸ w
  exact elliptic_ruled_dml_of_lift π dim B.alg.π w hcan p hp a' wa' E' he' f hf g hg hc G hG

end DML.Elliptic
