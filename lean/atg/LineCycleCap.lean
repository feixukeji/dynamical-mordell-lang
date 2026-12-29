import CurveRamificationOrder
import BoundaryCriterion

/-! The exceptional points on an invariant line form at most
a pair. A fixed exceptional point rules out a moving pair. -/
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

include hf hd hp hl

omit [IsDominant f] in
theorem line_exceptional_cap {p q r : space K}
    (hpl : p ∈ l.carrier) (hql : q ∈ l.carrier) (hrl : r ∈ l.carrier)
    (hp' : p ∈ exceptionalPoints f) (hq' : q ∈ exceptionalPoints f)
    (hr' : r ∈ exceptionalPoints f) : p = q ∨ p = r ∨ q = r := by
  have := Line.integral_source K
  have := l.closed_immersion
  have hsub : range (l.incl ≫ f) ⊆ range l.incl := by
    rintro _ ⟨z,rfl⟩
    exact hl.ge (mem_range_self z)
  obtain ⟨u,_,_,hu,hdeg⟩ := line_restriction_degree f hf hp l.incl l.incl
    l.over l.over l.pull l.pull hsub
  have hub : u ≫ lineBase K = lineBase K := by
    calc
      _ = u ≫ l.incl ≫ base K := by rw [l.over]
      _ = _ := by rw [← Category.assoc,hu,Category.assoc,hf,l.over]
  have h (z : source K) (hz : l.incl z ∈ exceptionalPoints f) :
      z ∈ exceptionalPoints u :=
    exceptional_lift f u l.incl 1 (by simpa [morphismIterate] using hu) hz
  obtain ⟨a,rfl⟩ := hpl
  obtain ⟨b,rfl⟩ := hql
  obtain ⟨c,rfl⟩ := hrl
  rcases curve_exceptional_few_degree (lineBase K) (Line.source_smooth K) u hub hd hdeg
    (h a hp') (h b hq') (h c hr') with h|h|h
  · exact Or.inl (congrArg l.incl h)
  · exact Or.inr (Or.inl (congrArg l.incl h))
  · exact Or.inr (Or.inr (congrArg l.incl h))

theorem line_exceptional_square {p : space K} (hpl : p ∈ l.carrier)
    (he : p ∈ exceptionalPoints f) : f (f p) = p := by
  have hfe : f p ∈ exceptionalPoints f := exceptional_stable f he 1
  have hfl : f p ∈ l.carrier := hl.ge hpl
  rcases line_exceptional_cap hf hd hp l hl hpl hfl (hl.ge hfl) he hfe
    (exceptional_stable f hfe 1) with h|h|h
  · rw [← h,h.symm]
  · exact h.symm
  · exact h.symm.trans (unique_before f hfe h.symm rfl)

theorem line_exceptional_fixed {q : space K} (hql : q ∈ l.carrier)
    (he : q ∈ exceptionalPoints f) (hfix : f q = q) {p : space K}
    (hpl : p ∈ l.carrier) (hp' : p ∈ exceptionalPoints f) : f p = p := by
  have hfl : f p ∈ l.carrier := hl.ge hpl
  rcases line_exceptional_cap hf hd hp l hl hql hpl hfl he hp'
    (exceptional_stable f hp' 1) with h|h|h
  · rwa [← h]
  · exact h.symm.trans (unique_before f he hfix h.symm)
  · exact h.symm

theorem intersection_exceptional {m : Line K} (hne : l.carrier ≠ m.carrier)
    (hm : (⇑f) ⁻¹' m.carrier = m.carrier) {p : space K}
    (hpl : p ∈ l.carrier) (hp' : p ∈ exceptionalPoints f) : f p = p := by
  obtain ⟨q,⟨hc,hql,hqm⟩,_⟩ := lines_intersect l m hne
  have hq (r) (hrl : r ∈ l.carrier) (hrm : r ∈ m.carrier) : r = q := by
    by_contra h
    exact hne (Line.pair_unique l m hc (Ne.symm h) hql hrl hqm hrm)
  have hfq : f q = q := hq _ (hl.ge hql) (hm.ge hqm)
  apply line_exceptional_fixed hf hd hp l hl hql _ hfq hpl hp'
  exact ⟨hc,1,Nat.one_pos,hfq,fun z hz => hq z
    (hl.le (show f z ∈ l.carrier from (show f z = q from hz).symm ▸ hql))
    (hm.le (show f z ∈ m.carrier from (show f z = q from hz).symm ▸ hqm))⟩

end DML.ProjectivePlane
