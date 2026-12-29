import FibreDegreeFactor
import RelativeNumericalSpan

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] {B Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral Y]
    (ρ : B ⟶ Sp K) [IsProjective ρ]
    (q : Y ⟶ Sp K) [IsProjective q] (dy : topologicalKrullDim Y = 1)
    (u : Y ⟶ B) (hc : ∀ x y : Y, u x = u y)

include ρ q dy hc

theorem degree_constant_pull (L : B.Line) : degree (u.lineMap L) = 0 := by
  have := IsProjective.isProper ρ
  obtain ⟨A,hA⟩ := IsProjective.exists_isAmple ρ
  obtain ⟨n,hn⟩ := (hA.eventually_isAmple_mul L).exists
  have h₀ := DML.Numeric.degree_zero_of_constant q dy u hA hc
  have h₁ := DML.Numeric.degree_zero_of_constant q dy u hn hc
  rw [map_mul,map_pow,degree_mul q dy,DML.Numeric.power_degree q dy,h₀,mul_zero,zero_add] at h₁
  exact h₁

omit q dy hc

variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (w : SmoothN ρ 1) (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p]
    (hp : p ≫ ρ = π)
    {y : B} (hy : IsClosed {y})

include dim w hp hy

omit [AlgebraicGeometry.IsIntegral Y] in
theorem fibre_intersection_degree (i : Sp K ⟶ B) [IsClosedImmersion i]
    (L : X.Line) :
    intersection π dim (p.lineMap (cartierLine (incl y).ker)) L =
      degree ((pullback.fst p i).lineMap L) := by
  rw [fibre_degree_intersection π dim ρ w p hp i L,
    intersection_comm π dim _ L,intersection_comm π dim _ L]
  apply intersection_numeric
  intro z hz
  apply pull_curve_degree_numeric π ρ w p _ hz
  rw [closed_point_degree ρ w (dim_curve w) y hy,closed_point_line_degree ρ w i]

omit [AlgebraicGeometry.IsIntegral Y] in
theorem fibre_intersection_pull (i : Sp K ⟶ B) [IsClosedImmersion i] (N : B.Line) :
    intersection π dim (p.lineMap (cartierLine (incl y).ker)) (p.lineMap N) = 0 := by
  rw [fibre_intersection_degree ρ π dim w p hp hy i (p.lineMap N)]
  let j := pullback.fst p i
  let r := pullback.snd p i
  have sq : IsPullback j r p i := .of_hasPullback ..
  have : IsProjective r := IsProjective.of_isPullback sq inferInstance
  have : AlgebraicGeometry.IsIntegral (pullback p i : Scheme) := inferInstance
  have hz : ∀ x y : (pullback p i : Scheme), (j ≫ p) x = (j ≫ p) y := by
    intro a b
    rw [sq.w,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,Subsingleton.elim (r a) (r b)]
  simpa only [j,Scheme.Hom.comp_lineMap,MonoidHom.comp_apply] using
    (degree_constant_pull ρ r (dim_curve (fibre_smoothn π dim ρ w p hp i)) (j ≫ p) hz N)

omit [AlgebraicGeometry.IsIntegral Y] [IsProjective p] [Smooth p] [GeometricallyIntegral p] hp in
theorem fibre_intersection_degree_multiple (N : B.Line) (L : X.Line) :
    intersection π dim L (p.lineMap N) =
      degree N * intersection π dim L (p.lineMap (cartierLine (incl y).ker)) := by
  rw [← intersection_zpow]
  apply intersection_numeric
  intro z hz
  rw [weight_zpow_prime π hz]
  exact pulled_degree_multiple π ρ w p hy N hz

end DML.Ramification
