import CriticalInteger
import CriticalNormalization
import FrameOrder
import BoundaryCriterion

/-! When the first derivative is nonzero, the boundary obstruction
forces an algebraic unit. Rational coefficients leave one value. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
variable {f : space K ⟶ space K} {d : ℕ} {l : Line K} {p : space K}

theorem BoundaryFrame.arithmetic (B : BoundaryFrame f l p d)
    (hd : 1 < d) (hc : IsClosed {p}) (hfix : f p = p)
    (ho : ¬ localIdeal f p 1 ≤ maximalIdeal ((space K).Os p)^2)
    (hb : B.periodic) :
    criticalOrbit d B.coefficient ∧ IsIntegral ℤ B.coefficient ∧ IsIntegral ℤ B.coefficient⁻¹ ∧
      ∀ r : ℚ, B.coefficient = algebraMap ℚ K r → B.coefficient = -1 := by
  have h := ((B.cycle_iff hd).mp hb).resolve_left (mt (B.residue_order_iff hd hc hfix).mp ho)
  obtain ⟨hi,hi'⟩ := critical_integer _ _ hd h
  refine ⟨h,hi,hi',fun r he => ?_⟩
  rw [he] at h ⊢
  exact critical_rational r d hd h

theorem BoundaryFrame.rational_iff (B : BoundaryFrame f l p d)
    (hd : 1 < d) (hc : IsClosed {p}) (hfix : f p = p)
    (ho : ¬ localIdeal f p 1 ≤ maximalIdeal ((space K).Os p)^2)
    (r : ℚ) (hr : B.coefficient = algebraMap ℚ K r) :
    B.periodic ↔ B.coefficient = -1 := by
  refine ⟨fun h => (B.arithmetic hd hc hfix ho h).2.2.2 r hr,fun he => ?_⟩
  apply (B.cycle_iff hd).mpr
  right
  rw [he]
  exact ⟨2,by decide,by simp [Function.iterate_succ_apply',zero_pow (by omega : d ≠ 0)]⟩

def ArithmeticTest (f : space K ⟶ space K) (l : Line K) (d : ℕ) : Prop :=
  ∀ p ∈ l.carrier, p ∈ exceptionalPoints f → StrictReturns f p d →
    f p = p ∧ (¬ localIdeal f p 1 ≤ maximalIdeal ((space K).Os p)^2) ∧
    ∃ B : BoundaryFrame f l p d, (¬ IsIntegral ℤ B.coefficient) ∨
      (¬ IsIntegral ℤ B.coefficient⁻¹) ∨
      ∃ r : ℚ, B.coefficient = algebraMap ℚ K r ∧ B.coefficient ≠ -1

theorem ArithmeticTest.boundary (hd : 1 < d) (test : ArithmeticTest f l d) :
    BoundaryTest f l d := by
  intro z hz he hs
  obtain ⟨hfix,ho,B,hB⟩ := test z hz he hs
  refine ⟨hfix,B,fun h => ?_⟩
  obtain ⟨_,hi,hi',hr⟩ := B.arithmetic hd he.1 hfix ho h
  rcases hB with hn|hn|⟨r,he',hn⟩
  · exact hn hi
  · exact hn hi'
  exact hn (hr r he')

theorem arithmetic_boundary_field (hf : f ≫ base K = base K)
    (hd : 1 < d) (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (hl : (⇑f) ⁻¹' l.carrier = l.carrier) (test : ArithmeticTest f l d) :
    FieldDML (base K) f hf :=
  boundary_field hf hd hp l hl (test.boundary hd)

end DML.ProjectivePlane
