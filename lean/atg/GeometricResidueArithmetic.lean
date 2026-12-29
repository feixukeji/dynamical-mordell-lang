import SystemCriterion
import QuadraticResidueTest

/-! The original geometric map satisfies DML when the arithmetic
tests exclude each possible zero cycle on a specified invariant line. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [CharZero K]
open DML.Extension
variable {f : space K ⟶ space K} (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    (g : space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K)) [IsFinite g] [IsDominant g]
    (hg : g ≫ base _ = base _) (he : g ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f)
    (L : Line (AlgebraicClosure K)) (hi : (⇑g) ⁻¹' L.carrier = L.carrier)
    (S : BoundarySystem g L 2 hi)

include hf hp hg he in
theorem geometric_quadratic_residue_test (h : QuadraticResidueTest S) :
    FieldDML (base K) f hf :=
  geometric_system_field hf (by decide) hp g hg he L hi S
    (quadratic_arithmetic_excludes hg (change_weight f hp _ g he) S h)

end DML.ProjectivePlane
