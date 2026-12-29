module

public import CurveNormalization
public import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
public import OAI.NumberTheory.Transcendence.Geo.Scheme.RankComp

/-! The degree of a finite flat morphism over the generic point is
the degree of the extension of function fields. We use the two
generic stalks directly, so there is no choice of residue-field
identifications in the splitting argument. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Vojta.Geometry

variable {A B : Scheme.{0}} [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B]

theorem generic_square (f : A ⟶ B) [IsFinite f] [IsDominant f] :
    IsPullback A.ptFn.hom (Sp.map f.mapFn) f B.ptFn.hom := by
  have : Mono A.ptFn.hom := inferInstanceAs (Mono (A.fromSpecStalk (genericPoint A)))
  have : Mono B.ptFn.hom := inferInstanceAs (Mono (B.fromSpecStalk (genericPoint B)))
  have : Flat A.ptFn.hom := inferInstanceAs (Flat (A.fromSpecStalk (genericPoint A)))
  refine .mk' f.ptFn_comp (fun _ _ _ h _ => (cancel_mono _).mp h) ?_
  intro T a b e
  have sub : range a ⊆ range A.ptFn.hom := by
    rw [(IsGenericInclusion.of_isDominant A.ptFn.hom).range_eq]
    rintro _ ⟨z,rfl⟩
    have h : f (a z) ∈ range B.ptFn.hom := by
      rw [← Scheme.Hom.comp_apply,e,Scheme.Hom.comp_apply]
      exact mem_range_self _
    rw [(IsGenericInclusion.of_isDominant B.ptFn.hom).range_eq] at h
    exact (IntegralFibers.incomparable f (genericPoint_specializes _)
      (f.genericPoint_map.trans (show f (a z) = genericPoint B from h).symm)).symm
  obtain ⟨l,hl⟩ := exists_lift_flat_mono A.ptFn.hom a sub
  exact ⟨l,hl,(cancel_mono B.ptFn.hom).mp (by
    rw [Category.assoc,← f.ptFn_comp,← Category.assoc,hl,e])⟩

theorem rank_eq_degree (f : A ⟶ B) [IsFinite f] [Flat f] [IsDominant f]
    [LocallyOfFinitePresentation f] (z : B) : f.finrank z = coverDegree f := by
  let k := B.Fn
  let L := A.Fn
  let _ := f.mapFn.toAlgebra
  have sq := generic_square f
  have hf : IsFinite (Sp.map f.mapFn) :=
    MorphismProperty.of_isPullback sq (inferInstance : IsFinite f)
  have : Module.Finite k L := (IsFinite.SpecMap_iff _).mp hf
  let y : Sp k := Classical.ofNonempty
  rw [f.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace z (B.ptFn.hom y),
    ← Scheme.Hom.finrank_of_isPullback _ _ _ _ sq]
  refine (Scheme.Hom.finrank_SpecMap_algebraMap k L y).trans ?_
  rw [Module.rankAtStalk_eq_finrank_of_free]
  rfl

end DML.Ramification
