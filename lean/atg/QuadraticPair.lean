import SwapExclusion
import TwoLineExclusion
import PermutationChange

/-! A quadratic plane map preserving or interchanging a specified
pair of distinct lines satisfies DML over all field extensions. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function
open scoped ENat
variable {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    (l m : Line K) (hne : l.carrier ≠ m.carrier) (hi : PermutesPair f l m)
open DML.Extension

include hf hp hne hi

theorem quadratic_pair_chain : ¬ GrowingMarked f (l.carrier ∪ m.carrier) := by
  rcases hi with ⟨hl,hm⟩|⟨hl,hm⟩
  · exact quadratic_two_chain hf hp l hl m hne hm
  exact quadratic_swap_chain hf hp l m hl hm hne

omit [IsFinite f] [IsDominant f] in
theorem quadratic_pair_scheme : SchemeDML f := by
  classical
  by_contra bad
  let lines : Bool → Line K := fun b => if b then l else m
  obtain ⟨L,hL,b,v,_,_,hv,hpv,hb,he,h⟩ := descend_lines hf hp bad lines
  obtain ⟨s,hs⟩ := h true
  obtain ⟨t,ht⟩ := h false
  have hst := (lines_distinct_change b hs ht).mp hne
  have hinv := (pair_change b he hs ht).mp hi
  obtain ⟨E,hE,hAlg⟩ := fg_subfield (F := AlgebraicClosure L)
    (IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr hL))
  have proper : s.carrier ∪ t.carrier ≠ univ := by
    have avoid (a : Line (AlgebraicClosure L)) : genericPoint (space (AlgebraicClosure L)) ∉ a.carrier := by
      intro ha
      exact a.proper (eq_univ_of_univ_subset fun z _ =>
        (genericPoint_specializes z).mem_closed a.closed ha)
    intro hh
    exact (show genericPoint _ ∈ s.carrier ∪ t.carrier from hh.ge
      (mem_univ _)).elim (avoid s) (avoid t)
  exact quadratic_pair_chain hv hpv s t hst hinv (direct_marked_failure E hE v hv
    (s.closed.union t.closed) proper (pair_union hinv) hb)

omit [IsFinite f] [IsDominant f] [IsAlgClosed K] hi hne in
theorem geometric_quadratic_pair_field
    (g : space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K))
    (hg : g ≫ base (AlgebraicClosure K) = base (AlgebraicClosure K))
    (he : g ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f)
    (s t : Line (AlgebraicClosure K)) (hst : s.carrier ≠ t.carrier)
    (hinv : PermutesPair g s t) : FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨_,_,_,F,_,_,_,b,w,_,_,hw,hm,hpw,hbad⟩ := failing_plane_extension f hf hp bad g hg he
  obtain ⟨S,hS⟩ := line_change b s
  obtain ⟨T,hT⟩ := line_change b t
  exact hbad (quadratic_pair_scheme hw hpw S T ((lines_distinct_change b hS hT).mpr hst)
    ((pair_change b hm hS hT).mpr hinv))

omit [IsFinite f] [IsDominant f] in
theorem quadratic_pair_field : FieldDML (base K) f hf := by
  obtain ⟨g,hg,he,_⟩ := plane_change_map (geomBase K) f hf
  obtain ⟨s,hs⟩ := line_change (geomBase K) l
  obtain ⟨t,ht⟩ := line_change (geomBase K) m
  have hst := (lines_distinct_change _ hs ht).mpr hne
  have hinv := (pair_change _ he hs ht).mpr hi
  exact geometric_quadratic_pair_field hf hp g hg he s t hst hinv

end DML.ProjectivePlane
