import CubicChartField
import SmoothCurveRecognition

noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.Modularity OAI.NumberTheory.Vojta.Geometry

namespace DML.CubicField

theorem cubic_smoothN {k : Type} [Field k] (E : EC k) :
    SmoothN E.scheme.π 1 :=
  ⟨inferInstance, E.rdim⟩

theorem cubic_integral {k : Type} [Field k] (E : EC k) :
    IsIntegral E.scheme.X :=
  GeometricallyIntegral.isIntegral_of_subsingleton E.scheme.π

end DML.CubicField
