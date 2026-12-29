import OrbitPairGeometry
import TransverseTwo
import AsymmetricExclusion
import FullCycleOrder

/-! The rank-one points of a maximal quadratic cycle cannot move
in the absence of an invariant curve. This applies to the original
quadratic map, even when the cycle would require taking a high power. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
variable {f : space K ⟶ space K} {d : ℕ} {l : Line K} {p : space K}
open DML.Extension Function
variable [IsFinite f] [IsDominant f] (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))

include hf hp

theorem quadratic_nonfull_pair {q : space K} (hp0 : p ∈ maximalCycles f 2)
    (hfp : f p = q) (hfq : f q = p) (np : ¬ FullAt f p) (nq : ¬ FullAt f q)
    (l m L M : Line K) (hlp : p ∈ l.carrier) (hmq : q ∈ m.carrier)
    (hL : (⇑f) ⁻¹' L.carrier = l.carrier) (hM : (⇑f) ⁻¹' M.carrier = m.carrier) :
    L.carrier = m.carrier ∧ M.carrier = l.carrier := by
  have hq : q ∈ maximalCycles f 2 := hfp ▸
    (show f p ∈ maximalCycles f 2 from (maximal_set f hf (by decide : 1 < 2) hp).2.1.ge hp0)
  have sp := sole_of_exceptional (maximal_subset _ _ hp0)
  have sq := sole_of_exceptional (maximal_subset _ _ hq)
  by_cases hl : L.carrier = m.carrier
  · refine ⟨hl,?_⟩
    by_contra h
    rw [hl] at hL
    exact asymmetric_excluded hf hp hfp hfq hp0 sq np nq l m M hlp hmq (Ne.symm h) hL hM
  by_cases hm : M.carrier = l.carrier
  · rw [hm] at hM
    exact (asymmetric_excluded hf hp hfq hfp hq sp nq np m l L hmq hlp (Ne.symm hl) hM hL).elim
  exact (transverse_two hf hp hp0 hfp hfq np nq l m L M hlp hmq hL hM hl hm).elim

theorem maximal_quadratic_full (hnc : ¬ InvariantCurve f)
    (hp0 : p ∈ maximalCycles f 2) : FullAt f p := by
  by_contra hn
  apply hnc
  by_cases hfp : f p = p
  · obtain ⟨m,_,hm⟩ := quadratic_defect f hf hp hp0 hfp hn
    exact invariantCurve_of_iterate_line f 1 Nat.one_pos m (by simpa [morphismIterate] using hm)
  obtain ⟨h2,hq,l,m,⟨L,hL⟩,hlp,⟨M,hM⟩,hmq,_⟩ := orbit_pair_geometry hf hp hnc hp0 hn hfp
  obtain ⟨hl,hm⟩ := quadratic_nonfull_pair hf hp hp0 rfl h2 hn hq l m L M hlp hmq hL hM
  rw [hl] at hL
  rw [hm] at hM
  apply invariantCurve_of_iterate_line f 2 (by decide) l
  change (⇑f) ⁻¹' ((⇑f) ⁻¹' l.carrier) = l.carrier
  rw [hM,hL]

omit [IsFinite f] [IsDominant f] in
theorem quadratic_no_curve (hnc : ¬ InvariantCurve f) : FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
  exact bad (full_cycle_field f hf (by decide) hp fun _ h => maximal_quadratic_full hf hp hnc h)

omit [IsFinite f] [IsDominant f] [IsAlgClosed K] in
theorem geometric_quadratic_no_curve
    (g : space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K))
    (hg : g ≫ base (AlgebraicClosure K) = base (AlgebraicClosure K))
    (he : g ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f)
    (hnc : ¬ InvariantCurve g) : FieldDML (base K) f hf :=
  (field_change_iff hf (plane_square (geomBase K)) hg he).mp
    (quadratic_no_curve hg (change_weight f hp _ g he) hnc)

end DML.ProjectivePlane
