import QuadraticReturning
import BoundaryArithmetic
import WeightedContact

/-! The quadratic alternatives are on the original geometric map.
A non-moving strict point forces the unique returning line and
an integral critical parameter with integral inverse. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
variable {f : space K ⟶ space K} {d : ℕ} {l : Line K} {p : space K}
open DML.Extension

def QuadraticVertex (f : space K ⟶ space K) (l : Line K) (p : space K) : Prop :=
  p ∈ l.carrier ∧ p ∈ maximalCycles f 2 ∧ StrictReturns f p 2 ∧ f (f p) = p ∧
    (f p = p → Nonempty (BoundaryFrame f l p 2) ∧
      ∀ B : BoundaryFrame f l p 2, criticalOrbit 2 B.coefficient ∧
        IsIntegral ℤ B.coefficient ∧ IsIntegral ℤ B.coefficient⁻¹ ∧
        ∀ r : ℚ, B.coefficient = algebraMap ℚ K r → B.coefficient = -1)

variable (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
include hf hp

theorem quadratic_vertex (bad : ¬ FieldDML (base K) f hf)
    (hi : (⇑f) ⁻¹' l.carrier = l.carrier) : ∃ p, QuadraticVertex f l p := by
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
  have hd := (by decide : 1 < (2 : ℕ))
  obtain ⟨p,hlp,hm,hs,hper⟩ := field_boundary_obstruction hf hd hp l hi bad
  have he := maximal_subset _ _ hm
  refine ⟨p,hlp,hm,hs,line_exceptional_square hf hd hp l hi hlp he,fun hfix => ?_⟩
  have h := hper hfix
  have ho : ¬ localIdeal f p 1 ≤ maximalIdeal ((space K).Os p)^2 := by
    simpa using hs 1 Nat.one_pos hfix
  refine ⟨⟨h.choose⟩,fun B => ?_⟩
  exact B.arithmetic hd hm.1 hfix ho ((B.test hf hd hm.1 hfix).mp h)

theorem quadratic_alternatives (bad : ¬ FieldDML (base K) f hf) :
    ((¬ InvariantCurve f) ∧ ∃ p ∈ maximalCycles f 2, f p ≠ p ∧ StrictReturns f p 2) ∨
    (∃ l : Line K, (⇑f) ⁻¹' l.carrier = l.carrier ∧
      (∀ x, ReturningPrime f x ↔ Order.height x = 1 ∧ closure {x} = l.carrier) ∧
      ∃ p, QuadraticVertex f l p) := by
  by_cases h : InvariantCurve f
  · obtain ⟨m,hi,hu,_⟩ := quadratic_returning_line hf hp bad h
    exact Or.inr ⟨m,hi,hu,quadratic_vertex hf hp bad hi⟩
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
  obtain ⟨g,hg,he,_⟩ := plane_change_map (geomBase K) f hf
  obtain ⟨z,hz,hs⟩ := geometric_strict_cycle f hf (by decide) hp bad g hg he
  obtain ⟨y,hy,_⟩ := Picard.planeChart_boundary K 0
  have hm := maximal_down (base K) (base _) _ _ (plane_square (geomBase K)) f g he
    (surface K) hf hg (ample K) (by decide : 1 < 2) hp y hy hz
  have hr := (strict_returns_change (geomBase K) f g he hm.1 2).mp hs
  refine Or.inl ⟨h,_,hm,fun hfix => ?_,hr⟩
  have ho : ¬ localIdeal f (dropPlane (geomBase K) z) 1 ≤
      maximalIdeal ((space K).Os (dropPlane (geomBase K) z))^2 := by
    simpa using hr 1 Nat.one_pos hfix
  obtain ⟨m,_,hi⟩ := quadratic_defect f hf hp hm hfix ho
  exact h (invariantCurve_of_iterate_line f 1 Nat.one_pos m (by simpa [morphismIterate] using hi))

omit [IsAlgClosed K] in
theorem quadratic_arithmetic_field (g : space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K))
    (hg : g ≫ base (AlgebraicClosure K) = base (AlgebraicClosure K))
    (he : g ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f)
    (L : Line (AlgebraicClosure K)) (hi : (⇑g) ⁻¹' L.carrier = L.carrier)
    (test : ∀ p ∈ L.carrier, p ∈ exceptionalPoints g → g p = p ∧
      ∃ B : BoundaryFrame g L p 2, (¬ IsIntegral ℤ B.coefficient) ∨
        (¬ IsIntegral ℤ B.coefficient⁻¹) ∨
        ∃ r : ℚ, B.coefficient = algebraMap ℚ _ r ∧ B.coefficient ≠ -1) :
    FieldDML (base K) f hf := by
  apply geometric_boundary_field hf (by decide) hp g hg he L hi
  apply ArithmeticTest.boundary (by decide)
  intro z hz hez hs
  obtain ⟨hfix,hc⟩ := test z hz hez
  exact ⟨hfix,by simpa using hs 1 Nat.one_pos hfix,hc⟩

end DML.ProjectivePlane
