import PrimeIntersectionSign
import ContractionMargin

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) [IsProjective π] (j : Y ⟶ X) [IsClosedImmersion j]
    (dy : topologicalKrullDim Y = 1) {A L M : X.Line} (ha : A.IsVeryAmple π)
    {s : X.Raw} (hj : Cut j L s)

include π dy ha hj

omit [AlgebraicGeometry.IsIntegral X] in
theorem cut_intersection_difference :
    ∀ᶠ n : ℤ in atTop,
      hd π (A^n * L * M) - hd π (A^n * M) -
        (hd π (A^n * L) - hd π (A^n)) =
      degree (j.lineMap M) := by
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.comp j π
  have haj := ha.pull_immersion j
  filter_upwards [hj.eventually ha (L*M),hj.eventually ha L,
    eventually_degree (j ≫ π) dy haj (j.lineMap L) (j.lineMap M)] with n hn h0 hdeg
  have he : A^n * (L*M) / L = A^n * M := by
    rw [mul_div_assoc,mul_comm L M,mul_div_cancel_right]
  rw [he,← mul_assoc,map_mul,map_mul,map_zpow] at hn
  rw [mul_div_cancel_right,map_mul,map_zpow] at h0
  omega

variable [Smooth π] (dim : topologicalKrullDim X = 2)

omit ha hj dy in
include π dim in
omit [IsAlgClosed K] [IsProjective π] in
theorem prime_curve_cut (x : X) (hx : Order.height x = 1) :
    Cut (incl x) (primeLine x) (primeEquation x) := by
  have h := rank_two π dim
  exact ⟨cuts_cartier (prime_cartier h x hx),fun z => IsRegular.of_ne_zero (prime_equation_ne h hx z)⟩

omit ha hj dy in
include π dim in
theorem prime_intersection_symm {x y : X} (hx : Order.height x = 1) (hy : Order.height y = 1) :
    weight (primeLine x) y = weight (primeLine y) x := by
  have := IsProjective.isProper π
  obtain ⟨A,hA⟩ := IsProjective.exists_isVeryAmple π
  obtain ⟨n,h₁,h₂⟩ := ((cut_intersection_difference π (incl x) (locus_dim x hx)
    (M := primeLine y) hA (prime_curve_cut π dim x hx)).and
    (cut_intersection_difference π (incl y) (locus_dim y hy)
      (M := primeLine x) hA (prime_curve_cut π dim y hy))).exists
  rw [mul_right_comm (A^n) (primeLine x) (primeLine y)] at h₁
  change _ = weight (primeLine y) x at h₁
  change _ = weight (primeLine x) y at h₂
  omega

end DML.Ramification
