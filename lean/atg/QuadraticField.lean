import FullPlaneCriterion
import QuadraticPencil

/-! A quadratic failure either has a moving maximal cycle or admits
a totally invariant line. No restriction on the transcendence degree
of the base field or on the field of the orbit is required. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function

open DML.Extension IsLocalRing

variable (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))

include hf hp

theorem quadratic_defect [IsFinite f] [IsDominant f] {p : space K}
    (hm : p ∈ maximalCycles f 2) (hfix : f p = p)
    (hbad : ¬ localIdeal f p 1 ≤ maximalIdeal ((space K).Os p)^2) :
    ∃ m : Line K, p ∈ m.carrier ∧ (⇑f) ⁻¹' m.carrier = m.carrier := by
  have := integral K
  have w := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun y => by rw [w.rdim,w.rdim])
  have hd := (by decide : 1 < (2:ℕ))
  have hr := polarized_rank (base K) (surface K) f hf (ample K) hd hp
  have hs : (⇑f) ⁻¹' {p} = {p} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr hfix)
    exact fun _ he => unique_before f (maximal_subset f 2 hm) he hfix
  have hnil := (fixed_maximal (base K) (surface K) f hm.1 hfix hd hr hm hf).2
  rw [← iterate_germ_mem_iff f p hfix 1 2] at hbad
  push Not at hbad
  obtain ⟨u,hu,hn⟩ := hbad
  exact quadratic_invariant f hf hm.1 hs hp hnil hfix hu hn

theorem quadratic_field (hfix : ∀ p ∈ maximalCycles f 2, f p = p)
    (hn : ∀ l : Line K, (⇑f) ⁻¹' l.carrier ≠ l.carrier) : FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
  obtain ⟨p,hm,hne⟩ := closed_order_defect f hf (by decide) hp bad
  obtain ⟨m,_,he⟩ := quadratic_defect f hf hp hm (hfix p hm) hne
  exact hn m he

omit [IsAlgClosed K] in
theorem geometric_quadratic_field
    (g : space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K))
    (hg : g ≫ base (AlgebraicClosure K) = base (AlgebraicClosure K))
    (he : g ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f)
    (hfix : ∀ p ∈ maximalCycles g 2, g p = p)
    (hn : ∀ l : Line (AlgebraicClosure K), (⇑g) ⁻¹' l.carrier ≠ l.carrier) :
    FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
  obtain ⟨p,hm,hne⟩ := geometric_order_defect f hf (by decide) hp bad g hg he
  have sq := dynamic_square (base K) _ _ _ (plane_square (geomBase K)) f hf g hg he
  have : IsFinite g := MorphismProperty.of_isPullback sq (inferInstance : IsFinite f)
  have : AlgebraicGeometry.Surjective g :=
    MorphismProperty.of_isPullback sq (inferInstance : AlgebraicGeometry.Surjective f)
  have : IsDominant g := ⟨g.surjective.denseRange⟩
  obtain ⟨m,_,h⟩ := quadratic_defect g hg (change_weight f hp _ g he) hm (hfix p hm) hne
  exact hn m h

end DML.ProjectivePlane
