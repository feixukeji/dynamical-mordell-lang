import RelativeCanonicalCoordinates
import FibrationActualDegree
import CanonicalCurveEtale

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Picard DML.ProjectivePlane

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})
    {y : B} (hy : IsClosed {y}) (i : Sp K ⟶ B) [IsClosedImmersion i]
    (e : (pullback p i : Scheme) ≅ source K) (he : e.hom ≫ lineBase K = pullback.snd p i)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : B ⟶ B) [IsFinite g] [IsDominant g] (hg : g ≫ ρ = ρ)
    (hc : f ≫ p = p ≫ g)

include dim w hp hs hx hr hy he hf hg hc

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem relative_canonical_action
    (hrel : ∀ L : X.Line, ∃ (m : ℤ) (N : B.Line),
      ((primeLine x)^m * p.lineMap N).Isomorphic L) :
    ∃ b : ℤ, 0 < b ∧ ∀ z : X, Order.height z = 1 →
      weight (f.lineMap (canonical p)) z = b * weight (canonical p) z := by
  classical
  have := IsProjective.isProper ρ
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian ρ
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := w.smooth
  have : Flat g := g.flat_of_smooth_lqf ρ ρ (fun z => by rw [w.rdim,w.rdim])
  let S := primeLine x
  let F := p.lineMap (cartierLine (incl y).ker)
  let L := canonical p
  let a := coverDegree g
  have ha : 0 < a := finite_cover_degree_pos g
  have : AlgebraicGeometry.IsIntegral (pullback p g : Scheme) := inferInstance
  have := fibration_lift_surjective π dim ρ w p hp f g hc
  have := fibrationLift_finite p f g hc
  let b := coverDegree (fibrationLift p f g hc)
  have hb : 0 < b := finite_cover_degree_pos (fibrationLift p f g hc)
  have hδ : coverDegree f = b*a := actual_degree_product π dim ρ w p hp f g hc
  obtain ⟨⟨N,hNdeg,hL⟩,hLL,hLF⟩ :=
    relative_canonical_coordinates π dim ρ w p hp s hs hx hr hy i e he hrel
  have hFn (z : X) (hz : Order.height z = 1) :
      weight (f.lineMap F) z = (a:ℤ)*weight F z := by
    have hcomp : f.lineMap (p.lineMap (cartierLine (incl y).ker)) =
        p.lineMap (g.lineMap (cartierLine (incl y).ker)) := by
      change (f.lineMap.comp p.lineMap) _ = (p.lineMap.comp g.lineMap) _
      rw [← Scheme.Hom.comp_lineMap,← Scheme.Hom.comp_lineMap,hc]
    have hdg : degree (g.lineMap (cartierLine (incl y).ker)) = (a:ℤ) := by
      rw [flat_projection ρ (dim_curve w) ρ (dim_curve w) g hg,
        closed_point_degree ρ w (dim_curve w) y hy,mul_one]
    dsimp [F]
    rw [hcomp,pulled_degree_multiple π ρ w p hy _ hz,hdg]
  obtain ⟨m,M,hM⟩ := hrel (f.lineMap L)
  obtain ⟨hCC,hCF,hCS⟩ := relative_coordinates_actual π dim ρ w p hp s hs hx hr m M hM hy
  have hh : intersection π dim (f.lineMap L) (f.lineMap F) =
      (a:ℤ)*intersection π dim (f.lineMap L) F := by
    rw [← intersection_zpow]
    apply intersection_numeric
    intro z hz
    rw [weight_zpow_prime π hz]
    exact hFn z hz
  have hproj := intersection_projection_formula π dim f hf L F
  change intersection π dim L F = -2 at hLF
  rw [hh,hCF,hLF,hδ,Nat.cast_mul] at hproj
  have hm : m = -2*(b:ℤ) := by
    apply mul_left_cancel₀ (show (a:ℤ) ≠ 0 by exact_mod_cast ha.ne')
    rw [hproj]
    ring
  have hproj' := intersection_projection_formula π dim f hf L L
  rw [hLL,mul_zero,hCC,hm] at hproj'
  have hMdeg : degree M = (b:ℤ)*intersection π dim S S := by
    have hh' : (4*(b:ℤ))*((b:ℤ)*intersection π dim S S-degree M) = 0 := by
      calc
        _ = (-2*(b:ℤ))^2*intersection π dim S S+2*(-2*(b:ℤ))*degree M := by ring
        _ = 0 := hproj'
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hh').resolve_left (by positivity))).symm
  refine ⟨(b:ℤ),by exact_mod_cast hb,fun z hz => ?_⟩
  have he₁ := relative_numerical_span π ρ w p hy m M hM hz
  have he₂ := relative_numerical_span π ρ w p hy (-2) N hL hz
  rw [he₁,he₂,hm,hMdeg,hNdeg]
  ring

end DML.Ramification
