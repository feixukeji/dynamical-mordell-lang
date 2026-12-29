import EqualP1ProductModelDML
import CurveP1EtaleModel
import UnequalDegreeProductSymmetric

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification DML.ProjectivePlane

attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false in
theorem etale_p1_product_field_dml {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [GeometricallyIntegral π] (w : SmoothN π 1)
    (u : X ⟶ X) [IsFinite u] [IsDominant u] [Etale u]
    (v : source K ⟶ source K) [IsFinite v] [IsDominant v]
    (hu : u ≫ π = π) (hv : v ≫ lineBase K = lineBase K) :
    DML.FieldDML (pullback.fst π (lineBase K) ≫ π) (productMap π (lineBase K) u v hu hv) (by
      dsimp [productMap]
      rw [Category.assoc, ← Category.assoc (rightMap π (lineBase K) v hv), right_fst,
        ← Category.assoc, left_fst, Category.assoc, hu]) := by
  have := w.smooth
  have := (Line.source_smooth K).smooth
  have : IsProjective (lineBase K) := inferInstance
  have : GeometricallyIntegral (lineBase K) := p1_geometricallyIntegral K
  by_cases h : coverDegree u = coverDegree v
  · obtain ⟨m⟩ := curve_p1_etale_model π w u v hu hv
    have := m.projective
    have := m.smooth.smooth
    have := m.geom
    have := m.integral
    have := m.finiteU
    have := m.etaleU
    have := m.dominantU
    have := m.finiteV
    have := m.dominantV
    exact equal_etale_p1_product_field_dml_of_model m.fg π m.q m.smooth _ m.j m.square
      u v m.U m.V hu hv m.overU m.overV m.commU.symm m.commV (m.degreeU.trans (h.trans m.degreeV.symm))
  · exact unequal_degree_product_field_dml_ne π (lineBase K) w (Line.source_smooth K) u v hu hv h

end DML.Product
