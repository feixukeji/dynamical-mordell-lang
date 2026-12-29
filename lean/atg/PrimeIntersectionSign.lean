import GeometricResidueArithmetic

/-! Distinct integral curves on a regular surface have nonnegative
intersection, obtained by restricting the Cartier equation. -/
noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)

include π dim in
omit [CharZero K] in
theorem distinct_prime_nonnegative {x y : X} (hx : Order.height x = 1)
    (hy : Order.height y = 1) (hne : x ≠ y) :
    0 ≤ weight (primeLine x) y := by
  have := IsProjective.isProper π
  have h := rank_two π dim
  have hr : (primeLine x).Reg (primeEquation x) :=
    (cuts_cartier (prime_cartier h x hx)).reg
  have hunit : IsUnit ((incl y).rawMap (primeEquation x) (genericPoint (locus y))) := by
    apply ((incl y).isUnit_rawMap _ _).mpr
    rw [locus_generic,prime_equation_unit h hx]
    exact fun he => hne ((prime_eq_of_mem hx hy he).symm)
  have hn : (incl y).rawMap (primeEquation x) ≠ 0 :=
    fun e => hunit.ne_zero (congrFun e _)
  have := IsProjective.of_isClosedImmersion (incl y)
  have := IsProjective.comp (incl y) π
  change 0 ≤ degree ((incl y).lineMap (primeLine x))
  rw [degree_eq_zeros (incl y ≫ π) (locus_dim y hy) (hr.pull (incl y)) hn]
  exact Int.natCast_nonneg _

end DML.Ramification
