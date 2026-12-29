import RelativeNumericalBasis
import RelativeCanonicalIntersection

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical DML.Numeric

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem relative_canonical_of_adjoint_intersections {K : Type} [Field K] [IsAlgClosed K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (hρ : SmoothN ρ 1) (p : X ⟶ B) [IsDominant p]
    (hp : p ≫ ρ = π) (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 B)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})
    (y : B) (hy : IsClosed {y})
    [AlgebraicGeometry.IsIntegral (Limits.pullback p (incl y) : Scheme)]
    (dy : topologicalKrullDim (Limits.pullback p (incl y) : Scheme) = 1)
    {z : X} (hz : Order.height z = 1) (hz' : p z = y)
    {m : ℤ} {N : B.Line} (hK : ((primeLine x)^m * p.lineMap N).Isomorphic (canonical p))
    (hKF : intersection π dim (canonical p) (p.lineMap (cartierLine (incl y).ker)) = -2)
    (hKS : intersection π dim (canonical p) (primeLine x) =
      - intersection π dim (primeLine x) (primeLine x)) :
    let S := primeLine x
    let F := p.lineMap (cartierLine (incl y).ker)
    m = -2 ∧ degree N = intersection π dim S S ∧
      intersection π dim (canonical p) (canonical p) = 0 ∧
      (- (1/2 : ℝ)) • primeDegree (canonical p) =
        primeDegree S - (((intersection π dim S S : ℤ) : ℝ) / 2) • primeDegree F := by
  classical
  dsimp only
  let S := primeLine x
  let F := p.lineMap (cartierLine (incl y).ker)
  have hh := relative_intersection_coordinates π dim ρ hρ p hp s hs hx hr y hy dy hz hz' m N hK
  have hm : m = -2 := hh.2.1.symm.trans hKF
  have hn : degree N = intersection π dim S S := by
    rw [hm] at hh
    linarith [hh.2.2]
  refine ⟨hm, hn, ?_, ?_⟩
  · rw [hh.1, hm, hn]
    ring
  · funext t
    have ht := relative_weight_coordinates π ρ hρ p y hy (canonical p) hK t.val t.property
    rw [hm, hn] at ht
    change -(1/2 : ℝ) * (weight (canonical p) t.val : ℝ) =
      (weight S t.val : ℝ) - ((intersection π dim S S : ℤ) : ℝ) / 2 * (weight F t.val : ℝ)
    have ht' : (weight (canonical p) t.val : ℝ) =
        -2 * (weight S t.val : ℝ) + (intersection π dim S S : ℝ) * (weight F t.val : ℝ) := by
      exact_mod_cast ht
    linarith

end DML.Ramification
