import CurveBirationalRecognition
import CurveNormalization

noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta.Geometry

namespace DML.CurveRecognition

/-- Smooth projective curves are determined by their function fields over the base. -/
theorem smooth_iso_of_function_field_iso {K : Type} [Field K]
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (a : X ⟶ Sp K) (b : Y ⟶ Sp K) [IsProjective a] [IsProjective b]
    (ha : SmoothN a 1) (hb : SmoothN b 1)
    (e : Y.functionField ≅ X.functionField)
    (he : (Spec.map e.hom ≫ Y.fromSpecStalk (genericPoint Y)) ≫ b =
      X.fromSpecStalk (genericPoint X) ≫ a) :
    ∃ i : X ≅ Y, i.hom ≫ b = a ∧
      X.fromSpecStalk (genericPoint X) ≫ i.hom =
        Spec.map e.hom ≫ Y.fromSpecStalk (genericPoint Y) := by
  have : IsProper a := IsProjective.isProper _
  have : IsProper b := IsProjective.isProper _
  exact iso_of_function_field_iso a b
    (DML.Ramification.curve_valuation ha) (DML.Ramification.curve_valuation hb) e he

end DML.CurveRecognition
