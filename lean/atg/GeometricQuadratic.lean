import WeightedOrder
import QuadraticBoundary

/-! The obstruction is on the geometric realization of the input map
itself. No iteration or change of polarizing degree is required. -/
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
    (g : space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K))
    (hg : g ≫ base (AlgebraicClosure K) = base (AlgebraicClosure K))
    (he : g ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f)

include hf hp hg he

theorem geometric_quadratic_alternatives (bad : ¬ FieldDML (base K) f hf) :
    ((¬ InvariantCurve g) ∧ ∃ p ∈ maximalCycles g 2, g p ≠ p ∧ StrictReturns g p 2) ∨
    (∃ l : Line (AlgebraicClosure K), (⇑g) ⁻¹' l.carrier = l.carrier ∧
      (∀ x, ReturningPrime g x ↔ Order.height x = 1 ∧ closure {x} = l.carrier) ∧
      ∃ p, QuadraticVertex g l p) :=
  quadratic_alternatives hg (change_weight f hp _ g he)
    (fun h => bad ((field_change_iff hf (plane_square (geomBase K)) hg he).mp h))

theorem geometric_quadratic_lines (l m : Line (AlgebraicClosure K))
    (hne : l.carrier ≠ m.carrier) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hl : (⇑(morphismIterate g a)) ⁻¹' l.carrier = l.carrier)
    (hm : (⇑(morphismIterate g b)) ⁻¹' m.carrier = m.carrier) :
    FieldDML (base K) f hf := by
  by_contra bad
  have hbad : ¬ FieldDML (base _) g hg :=
    fun h => bad ((field_change_iff hf (plane_square (geomBase K)) hg he).mp h)
  obtain ⟨_,_,_⟩ := failure_expands g hg hbad
  obtain ⟨x,hx,hxl⟩ := line_returning_prime l a ha hl
  obtain ⟨y,hy,hym⟩ := line_returning_prime m b hb hm
  exact bad (geometric_quadratic_two_returns hf hp g hg he hx hy (fun h =>
    hne (by rw [← hxl,← hym,h])))

theorem geometric_quadratic_moving_line (l : Line (AlgebraicClosure K)) {a : ℕ} (ha : 0 < a)
    (hl : (⇑(morphismIterate g a)) ⁻¹' l.carrier = l.carrier)
    (hne : (⇑g) ⁻¹' l.carrier ≠ l.carrier) :
    FieldDML (base K) f hf := by
  by_contra bad
  have hbad : ¬ FieldDML (base _) g hg :=
    fun h => bad ((field_change_iff hf (plane_square (geomBase K)) hg he).mp h)
  obtain ⟨_,_,_⟩ := failure_expands g hg hbad
  obtain ⟨x,hx,hxl⟩ := line_returning_prime l a ha hl
  obtain ⟨_,m,hxm,hm⟩ := quadratic_prime_fixed hg (change_weight f hp _ g he) hbad hx
  exact hne (by rw [← hxl,hxm,hm])

end DML.ProjectivePlane
