import StableCentres
import DirectMarked
import FrameTransport

/-! For a failure on the original map, a strict boundary point
either moves around a cycle or satisfies the residue condition for
the specified degree, before taking any power. -/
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

def BoundaryObstruction (f : space K ⟶ space K) (l : Line K) (d : ℕ) : Prop :=
  ∃ p ∈ l.carrier, p ∈ maximalCycles f d ∧ StrictReturns f p d ∧
    (f p = p → PeriodicBoundary f l p d)

include hf hd hp hl

theorem marked_original (E : IntermediateField ℚ K) (hE : E.FG) [Algebra.IsAlgebraic E K]
    (hb : ¬ SchemeDML f) :
    (∃ p ∈ l.carrier, p ∈ maximalCycles f d ∧ StrictReturns f p d ∧ f p ≠ p) ∨
    Nonempty (MarkedWitness f l d) := by
  obtain ⟨c,ho,hm,hg⟩ := (direct_marked_failure E hE f hf l.closed l.proper hl hb).normalize l.closed
  by_cases hfix : ∀ p ∈ c.centres l.carrier 0, f p = p
  · obtain ⟨w,_⟩ := (stable_centres hf hd hp l hl c ho hm hg hfix).2.2
    exact Or.inr ⟨w⟩
  push Not at hfix
  obtain ⟨p,hp',hne⟩ := hfix
  obtain ⟨he,hs⟩ := centre_strict hf hd hp l hl c ho hm hg hp'
  have hlp : p ∈ l.carrier := by obtain ⟨a,h,rfl⟩ := hp'; exact h
  exact Or.inl ⟨p,hlp,(exceptional_on_line hf hd hp l hl hlp).mp he,hs,hne⟩

theorem algebraic_boundary_obstruction (E : IntermediateField ℚ K) (hE : E.FG)
    [Algebra.IsAlgebraic E K] (hb : ¬ SchemeDML f) : BoundaryObstruction f l d := by
  rcases marked_original hf hd hp l hl E hE hb with ⟨p,hlp,hm,hs,hne⟩|⟨w⟩
  · exact ⟨p,hlp,hm,hs,fun h => (hne h).elim⟩
  obtain ⟨w⟩ := w
  obtain ⟨p,hz⟩ := w.nonempty
  obtain ⟨he,hs⟩ := centre_strict hf hd hp l hl w.c w.off w.low w.grows hz
  have hlp : p ∈ l.carrier := by obtain ⟨a,h,rfl⟩ := hz; exact h
  exact ⟨p,hlp,(exceptional_on_line hf hd hp l hl hlp).mp he,hs,
    fun _ => w.periodic_boundary hf hd hp hl hz⟩

end DML.ProjectivePlane
