import QuadraticAlignment

/-! A quadratic field failure forces a line invariant under the
original map. This removes the moving-cycle alternative. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
variable {f : space K ⟶ space K} {d : ℕ} {l : Line K} {p : space K}
open DML.Extension

variable (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
include hf hp

theorem quadratic_original (bad : ¬ FieldDML (base K) f hf) :
    ∃ l : Line K, (⇑f) ⁻¹' l.carrier = l.carrier ∧
      (∀ x, ReturningPrime f x ↔ Order.height x = 1 ∧ closure {x} = l.carrier) ∧
      (∀ m : Line K, ∀ n : ℕ, 0 < n →
        (⇑(morphismIterate f n)) ⁻¹' m.carrier = m.carrier → m.carrier = l.carrier) ∧
      ∃ p, QuadraticVertex f l p := by
  have hinv : InvariantCurve f := of_not_not fun hn => bad (quadratic_no_curve hf hp hn)
  obtain ⟨l,hi,hu,hm,_⟩ := quadratic_returning_line hf hp bad hinv
  exact ⟨l,hi,hu,hm,quadratic_vertex hf hp bad hi⟩

theorem quadratic_without_line (hn : ∀ l : Line K, (⇑f) ⁻¹' l.carrier ≠ l.carrier) :
    FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨l,hl,_⟩ := quadratic_original hf hp bad
  exact hn l hl

variable (g : space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K))
    (hg : g ≫ base (AlgebraicClosure K) = base (AlgebraicClosure K))
    (he : g ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f)
include hg he

omit [IsAlgClosed K] in
theorem geometric_quadratic_without_line
    (hn : ∀ l : Line (AlgebraicClosure K), (⇑g) ⁻¹' l.carrier ≠ l.carrier) :
    FieldDML (base K) f hf :=
  (field_change_iff hf (plane_square (geomBase K)) hg he).mp
    (quadratic_without_line hg (change_weight f hp _ g he) hn)

omit [IsAlgClosed K] in
theorem geometric_quadratic_original (bad : ¬ FieldDML (base K) f hf) :
    ∃ l : Line (AlgebraicClosure K), (⇑g) ⁻¹' l.carrier = l.carrier ∧
      (∀ x, ReturningPrime g x ↔ Order.height x = 1 ∧ closure {x} = l.carrier) ∧
      (∀ m : Line (AlgebraicClosure K), ∀ n : ℕ, 0 < n →
        (⇑(morphismIterate g n)) ⁻¹' m.carrier = m.carrier → m.carrier = l.carrier) ∧
      ∃ p, QuadraticVertex g l p :=
  quadratic_original hg (change_weight f hp _ g he)
    (fun h => bad ((field_change_iff hf (plane_square (geomBase K)) hg he).mp h))

end DML.ProjectivePlane
