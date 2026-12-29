import P1FieldChangeDegree

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem p1_geometricallyIntegral (K : Type) [Field K] :
    GeometricallyIntegral (lineBase K) := by
  constructor
  intro L _ a X j q sq
  have : AlgebraicGeometry.IsIntegral (source L) := Line.integral_source L
  have : AlgebraicGeometry.IsIntegral (pullback (lineBase K) a : Scheme) :=
    AlgebraicGeometry.IsIntegral.of_isIso (p1_square a).isoPullback.hom
  exact AlgebraicGeometry.IsIntegral.of_isIso sq.isoPullback.inv

end DML.ProjectivePlane
