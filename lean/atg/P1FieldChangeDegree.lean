import P1FieldChange

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification

set_option backward.isDefEq.respectTransparency false in
theorem p1BaseMap_finite_dominant {K L : Type} [Field K] [Field L]
    (a : Sp L ⟶ Sp K) (v : source K ⟶ source K) [IsFinite v] [IsDominant v]
    (hv : v ≫ lineBase K = lineBase K) :
    IsFinite (p1BaseMap a v) ∧ IsDominant (p1BaseMap a v) := by
  have : IsFinite (p1BaseMap a v) := MorphismProperty.of_isPullback
    (p1BaseMap_square a v hv) inferInstance
  have hs : AlgebraicGeometry.Surjective v :=
    surjective_of_isDominant_of_isClosed_range v v.isClosedMap.isClosed_range
  have hs' : AlgebraicGeometry.Surjective (p1BaseMap a v) := MorphismProperty.of_isPullback
    (p1BaseMap_square a v hv) hs
  exact ⟨inferInstance,⟨hs'.surj.denseRange⟩⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem p1BaseMap_degree {K L : Type} [Field K] [Field L]
    (a : Sp L ⟶ Sp K) (v : source K ⟶ source K) [IsFinite v] [IsDominant v]
    (hv : v ≫ lineBase K = lineBase K) :
    letI := Line.integral_source K
    letI := Line.integral_source L
    letI := (p1BaseMap_finite_dominant a v hv).2
    coverDegree (p1BaseMap a v) = coverDegree v := by
  classical
  have : AlgebraicGeometry.IsIntegral (source K) := Line.integral_source K
  have : AlgebraicGeometry.IsIntegral (source L) := Line.integral_source L
  have : IsFinite (p1BaseMap a v) := (p1BaseMap_finite_dominant a v hv).1
  have : IsDominant (p1BaseMap a v) := (p1BaseMap_finite_dominant a v hv).2
  have : Flat v := flat_curve_target (Line.source_smooth K) v
  have : Flat (p1BaseMap a v) := MorphismProperty.of_isPullback
    (p1BaseMap_square a v hv) inferInstance
  have : IsProjective (lineBase K) := inferInstance
  have : IsProjective (lineBase L) := inferInstance
  have := IsProjective.isProper (lineBase K)
  have := IsProjective.isProper (lineBase L)
  have := LocallyOfFiniteType.isLocallyNoetherian (lineBase K)
  have := LocallyOfFiniteType.isLocallyNoetherian (lineBase L)
  have : LocallyOfFinitePresentation v :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation (p1BaseMap a v) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let z := genericPoint (source L)
  rw [← rank_eq_degree (p1BaseMap a v) z, ← rank_eq_degree v (p1Projection a z)]
  exact Scheme.Hom.finrank_of_isPullback _ _ _ _ (p1BaseMap_square a v hv) z

end DML.ProjectivePlane
