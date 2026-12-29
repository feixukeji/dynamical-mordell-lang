import QuadraticSystemArithmetic

/-! The arithmetic conditions eliminate further quadratic
boundary cases. -/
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
    {l : Line K} {hl : (⇑f) ⁻¹' l.carrier = l.carrier}
open DML.Extension OAI.NumberTheory.Transcendence.MixedTate

def QuadraticResidueTest (S : BoundarySystem f l 2 hl) : Prop :=
  ∀ p : BoundaryLabel f l, StrictReturns f p.val 2 →
    (labelStep hl p = p → S.σ p (S.b p) ≠ 0 →
      ¬ ScalarIntegral (S.σ p (S.a p) * S.σ p (S.b p) / S.σ p (S.u.val p.val))) ∧
    let q := labelStep hl p
    p ≠ q →
      (S.σ p (S.b p) = 0 → S.σ q (S.b q) ≠ 0 → ¬ ScalarIntegral (S.cycleCoeff p)) ∧
      (S.σ q (S.b q) = 0 → S.σ p (S.b p) ≠ 0 → ¬ ScalarIntegral (S.cycleCoeff q)) ∧
      (S.σ p (S.b p) ≠ 0 → S.σ q (S.b q) ≠ 0 →
        ¬ pairCoefficient (S.pairCoeff₁ p) (S.pairCoeff₂ p))

include hf in
theorem quadratic_arithmetic_excludes
    (hp₂ : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    (S : BoundarySystem f l 2 hl) (htest : QuadraticResidueTest S) :
    ¬ SystemObstruction l hl S := by
  intro h
  obtain ⟨p,hstrict,hp⟩ := quadratic_system_arithmetic hf hp₂ S h
  obtain ⟨hfix,hmoving⟩ := htest p hstrict
  rcases hp with ⟨he,hb,hc⟩ | ⟨q,rfl,hneq,hq⟩
  · exact hfix he hb (by simpa using hc)
  obtain ⟨h1,h2,h3⟩ := hmoving hneq
  rcases hq with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
  · exact h1 ha hb hc
  · exact h2 ha hb hc
  · exact h3 ha hb hc

end DML.ProjectivePlane
