import WanderingMultiplicityNumeric
import PrimeChainExclusionNumeric
import FibrationSmallBranch
import NumericPullbackScaling
import SurfaceChainModel

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Filter Asymptotics
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : numClass (f.lineMap H) = (d:ℝ) • numClass H)
    (hr : coverDegree f ≤ d^2)
    (p : X ⟶ B) [IsProper p] (g : B ⟶ B) [IsFinite g]
    (hc : f ≫ p = p ≫ g)
    (hirr : ∀ y : B, IsClosed {y} → IrreducibleSpace (p.fiber y))
    (hdim : ∀ y : B, IsClosed {y} → topologicalKrullDim (p.fiber y) = 1)
    (hn : exceptionalPoints g = ∅)

include dim hf ha hd hp hr hc hirr hdim hn

theorem fibration_positive_branch_numeric (bad : ¬ FieldDML π f hf)
    (hpos : ∀ x ∈ primes f, hull f (f x) = univ → 0 < weight (primeLine x) x) :
    SmallBranch f d := by
  have hnum : numClass (f.lineMap H) = (d : ℤ) • numClass H := by
    simpa only [← Int.cast_smul_eq_zsmul ℝ,Int.cast_natCast] using hp
  obtain ⟨x,hx,hdense,hi,_⟩ := late_from_failure π dim f hf ha hnum bad
  have hno : exceptionalPoints f = ∅ := fibration_no_exceptional f p g hc hirr hdim hn
  exact ⟨x,hx,hi,hpos x hx hdense,
    wandering_multiplicity_numeric π dim f hf ha hd hp hx.1 hi
      (by rw [hno]; exact disjoint_empty _) hr⟩

omit hc hirr hdim hn hr in
theorem small_branch_no_chain_numeric (hb : SmallBranch f d) :
    ¬ GrowingPrimeChain π f H := by
  obtain ⟨x,hx,hi,hself,M,hm,hsmall⟩ := hb
  rintro ⟨y,hy,hinj,hstep,hlow,hgrow⟩
  exact exclude_prime_chain_numeric dim f hf ha hd hp hx hi hself hm hsmall y hy hinj hstep hlow hgrow

end DML.Ramification
