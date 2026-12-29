import UniqueReturningPrime

/-! There cannot even be two distinct prime curves with possibly
different return times in a quadratic counterexample. -/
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

theorem quadratic_two_returns {x y : space K} (hx : ReturningPrime f x)
    (hy : ReturningPrime f y) (hne : x ≠ y) : FieldDML (base K) f hf := by
  by_contra bad
  exact hne (quadratic_prime_unique hf hp bad hx hy)

theorem quadratic_returning_line (bad : ¬ FieldDML (base K) f hf)
    (hl : InvariantCurve f) :
    ∃ l : Line K, (⇑f) ⁻¹' l.carrier = l.carrier ∧
      (∀ x, ReturningPrime f x ↔ Order.height x = 1 ∧ closure {x} = l.carrier) ∧
      (∀ m : Line K, ∀ n : ℕ, 0 < n →
        (⇑(morphismIterate f n)) ⁻¹' m.carrier = m.carrier → m.carrier = l.carrier) ∧
      BoundaryObstruction f l 2 := by
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
  obtain ⟨x,n,hx,hn,hs⟩ := prime_return_of_invariant f hl
  have hret : ReturningPrime f x := ⟨hx,n,hn,hs⟩
  obtain ⟨_,l,hcl,hi⟩ := quadratic_prime_fixed hf hp bad hret
  refine ⟨l,hi,?_,?_,field_boundary_obstruction hf (by decide) hp l hi bad⟩
  · intro y
    constructor
    · intro hy
      rw [quadratic_prime_unique hf hp bad hy hret]
      exact ⟨hx,hcl⟩
    rintro ⟨_,h⟩
    have he : y = x := (show IsGenericPoint y (closure {x}) from h.trans hcl.symm).eq
      (show IsGenericPoint x (closure {x}) from rfl)
    exact he.symm ▸ hret
  intro m a ha hm
  obtain ⟨y,hy,hym⟩ := line_returning_prime m a ha hm
  rw [← hym,quadratic_prime_unique hf hp bad hy hret,hcl]

omit [IsAlgClosed K] in
theorem geometric_quadratic_two_returns
    (g : space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K))
    (hg : g ≫ base (AlgebraicClosure K) = base (AlgebraicClosure K))
    (he : g ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f)
    {x y : space (AlgebraicClosure K)} (hx : ReturningPrime g x)
    (hy : ReturningPrime g y) (hne : x ≠ y) : FieldDML (base K) f hf :=
  (field_change_iff hf (plane_square (geomBase K)) hg he).mp
    (quadratic_two_returns hg (change_weight f hp _ g he) hx hy hne)

end DML.ProjectivePlane
