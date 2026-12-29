import GeneratedNegativeRulingDML

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.ProjectivePlane

variable {K : Type} [Field K] [CharZero K]
    (fg : (⊤ : IntermediateField ℚ K).FG) {X B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (hdeg : 1 < coverDegree f)
    (ρ : B ⟶ Sp (AlgebraicClosure K)) [IsProjective ρ] (w : SmoothN ρ 1)
    (hcan : 0 ≤ degree (canonical ρ))
    (p : geom π ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (ho : p ≫ ρ = geomπ π)
    (s : B ⟶ geom π) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅ ProjectiveLine (Sp B.Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    (hneg : weight (primeLine (s (genericPoint B))) (s (genericPoint B)) < 0)

include fg dim hdeg w hcan ho hs he hneg in
theorem generated_negative_ruling_numeric_algebraic_dml {L : Type} [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] :
    SchemeDML (Extension.baseMap π f hf (Sp.map (algebraMap K L))) :=
  Extension.from_closure π f hf (generated_negative_ruling_geometric_dml fg π dim f hf hdeg
    ρ w hcan p ho s hs e he hneg)

include fg dim hf hdeg w hcan ho hs he hneg in
theorem generated_negative_ruling_numeric_scheme_dml : SchemeDML f :=
  Extension.scheme_down π f hf _ (generated_negative_ruling_geometric_dml fg π dim f hf hdeg
    ρ w hcan p ho s hs e he hneg)

end DML.Ramification
