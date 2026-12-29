import FibrationExceptions
import WanderingMultiplicity
import WanderingDML
import PolarizedDML

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Filter Asymptotics
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d))
    (p : X ⟶ B) [IsProper p] (g : B ⟶ B) [IsFinite g]
    (hc : f ≫ p = p ≫ g)
    (hirr : ∀ y : B, IsClosed {y} → IrreducibleSpace (p.fiber y))
    (hdim : ∀ y : B, IsClosed {y} → topologicalKrullDim (p.fiber y) = 1)
    (hn : exceptionalPoints g = ∅)

include hc hirr hdim hn

omit [AlgebraicGeometry.IsIntegral X] in
theorem fibration_no_exceptional : exceptionalPoints f = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact Set.notMem_empty (p x) (hn ▸ fibration_exceptional p f g hc hirr hdim x hx)

include dim hf ha hd hp

theorem fibration_wandering_multiplicity {x : X} (hx : Order.height x = 1)
    (hi : Function.Injective (fun k : ℕ => (⇑f)^[k] x)) :
    ∃ M : ℕ → ℕ, (∀ k, MultiplicityBound x f k (M k)) ∧
      (fun k => (M k : ℝ)) =o[atTop] (fun k => (d : ℝ)^k) := by
  apply wandering_multiplicity π dim f hf ha hd hp hx hi
  rw [fibration_no_exceptional f p g hc hirr hdim hn]
  exact disjoint_empty _

theorem fibration_positive_branch (bad : ¬ FieldDML π f hf)
    (hpos : ∀ x ∈ primes f, hull f (f x) = univ → 0 < weight (primeLine x) x) :
    SmallBranch f d := by
  have hnum : numClass (f.lineMap H) = (d : ℤ) • numClass H := by
    rw [numClass_congr π hp, numClass_pow π, natCast_zsmul]
  obtain ⟨x,hx,hdense,hi,_⟩ := late_from_failure π dim f hf ha hnum bad
  exact ⟨x,hx,hi,hpos x hx hdense,
    fibration_wandering_multiplicity π dim f hf ha hd hp p g hc hirr hdim hn hx.1 hi⟩

end DML.Ramification
