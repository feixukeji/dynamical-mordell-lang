import P1CanonicalDegree

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.ProjectivePlane

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem relative_canonical_intersection_p1 {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (hρ : SmoothN ρ 1)
    (p : X ⟶ B) [Smooth p] [IsProjective p] [GeometricallyIntegral p]
    (hp : p ≫ ρ = π) (hr : ConstRdim p)
    (i : Sp K ⟶ B) [IsClosedImmersion i]
    (e : (pullback p i : Scheme) ≅ source K)
    (he : e.hom ≫ lineBase K = pullback.snd p i) :
    intersection π dim (p.lineMap (cartierLine i.ker)) (canonical p) = -2 := by
  have : AlgebraicGeometry.IsIntegral (pullback p i : Scheme) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (IsPullback.of_hasPullback p i)
  have : IsProjective (pullback.snd p i) :=
    IsProjective.of_isPullback (IsPullback.of_hasPullback p i) inferInstance
  have hd := dim_curve (fibre_smoothn π dim ρ hρ p hp i)
  have hc := canonical_baseChange (IsPullback.of_hasPullback p i) hr
  calc
    _ = degree ((pullback.fst p i).lineMap (canonical p)) :=
      (fibre_degree_intersection π dim ρ hρ p hp i (canonical p)).symm
    _ = degree (canonical (pullback.snd p i)) :=
      (degree_congr (pullback.snd p i) hd hc).symm
    _ = degree (canonical (lineBase K)) := relative_canonical_fibre_p1 p i e he
    _ = -2 := p1_canonical_degree K

end DML.Ramification
