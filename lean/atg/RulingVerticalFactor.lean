import RelativeFactor
import CurveGeneratedDegree

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

set_option backward.isDefEq.respectTransparency false in
theorem ruling_factor_of_vertical_pull {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [Smooth p] [IsProjective p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) (hs : s ≫ p = 𝟙 _)
    (f : X ⟶ X) (hf : f ≫ π = π)
    {y : B} (hy : IsClosed {y})
    (N : B.Line) (hN : (f.lineMap (p.lineMap (cartierLine (incl y).ker))).Isomorphic (p.lineMap N)) :
    ∃ b : B ⟶ B, b ≫ ρ = ρ ∧ f ≫ p = p ≫ b := by
  let r := f ≫ p
  let H := cartierLine (incl y).ker
  have ha : H.IsAmple := positive_curve_line_ample ρ w (by
    change 0 < degree (cartierLine (incl y).ker)
    rw [closed_point_degree ρ w (dim_curve w) y hy]
    decide)
  have hr : r ≫ ρ = π := by rw [Category.assoc,hp,hf]
  have h : (r.lineMap H).Isomorphic (p.lineMap N) := by
    rw [Scheme.Hom.comp_lineMap]
    exact hN
  apply fibre_degree_zero_factor π dim ρ w ρ w p hp s hs r hr H ha
  intro i hi
  have := IsProjective.isProper ρ
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  have : AlgebraicGeometry.IsIntegral (pullback p i : Scheme) := inferInstance
  have : IsProjective (pullback.snd p i) := IsProjective.of_isPullback (.of_hasPullback ..) inferInstance
  rw [degree_congr (pullback.snd p i) (dim_curve (fibre_smoothn π dim ρ w p hp i)) (h.pull _)]
  rw [← fibre_intersection_degree ρ π dim w p hp hy i (p.lineMap N)]
  exact fibre_intersection_pull ρ π dim w p hp hy i N

end DML.Ramification
