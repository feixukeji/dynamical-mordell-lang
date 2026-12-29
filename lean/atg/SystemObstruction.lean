import SystemIndependence

/-! The moving-centre residue obstruction for the original map,
over arbitrary algebraically closed extensions. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function
open scoped ENat
variable {f : space K ⟶ space K} [IsFinite f] [IsDominant f] {d : ℕ}
    (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
open DML.Extension OAI.NumberTheory.Transcendence.MixedTate

def SystemObstruction (S : BoundarySystem f l d hl) : Prop :=
  ∃ p : BoundaryLabel f l, StrictReturns f p.val d ∧
    ∃ n : ℕ, 0 < n ∧ S.step^[n] (0,p) = (0,p)

include hf hd in
theorem SystemObstruction.change {S T : BoundarySystem f l d hl}
    (h : SystemObstruction l hl S) : SystemObstruction l hl T := by
  obtain ⟨p,hp,n,hn,he⟩ := h
  exact ⟨p,hp,n,hn,(system_periodic_iff hf hd l hl S T n p).mp he⟩

include hf hd hp in
theorem algebraic_system_obstruction (E : IntermediateField ℚ K) (hE : E.FG)
    [Algebra.IsAlgebraic E K] (S : BoundarySystem f l d hl)
    (bad : ¬ SchemeDML f) : SystemObstruction l hl S := by
  obtain ⟨w⟩ := original_marked hf hd hp l hl E hE bad
  obtain ⟨T,hT⟩ := system_obstruction (hl := hl) hf hd hp w
  exact SystemObstruction.change hf hd l hl (S := T) hT

end DML.ProjectivePlane
