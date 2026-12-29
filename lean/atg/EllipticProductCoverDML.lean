import UnequalDegreeProductSymmetric
import CanonicalCurveEtale
import ProductPCFCriterion

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.ProjectivePlane DML.Product

attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false in
theorem elliptic_product_cover_dml {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X D : Scheme.{0}} [AlgebraicGeometry.IsIntegral D]
    (π : X ⟶ Sp K) (δ : D ⟶ Sp K) [IsProjective δ]
    (w : SmoothN δ 1) (hcan : degree (canonical δ) = 0)
    (u : D ⟶ D) [IsFinite u] [IsDominant u] (v : source K ⟶ source K)
    [IsFinite v] [IsDominant v] (hu : u ≫ δ = δ) (hv : v ≫ lineBase K = lineBase K)
    (j : (pullback δ (lineBase K) : Scheme) ⟶ X) [AlgebraicGeometry.Surjective j]
    (hj : j ≫ π = pullback.fst δ (lineBase K) ≫ δ)
    (f : X ⟶ X) (hf : f ≫ π = π)
    (hc : productMap δ (lineBase K) u v hu hv ≫ j = j ≫ f)
    (hdeg : coverDegree u ≠ coverDegree v ∨ LinePCF v) :
    DML.FieldDML π f hf := by
  have := w.smooth
  have := (Line.source_smooth K).smooth
  have : IsProjective (lineBase K) := inferInstance
  have := IsProjective.isProper δ
  have := IsProjective.isProper (lineBase K)
  have : GeometricallyIntegral δ := geom_integral_of_closed δ
  have : GeometricallyIntegral (lineBase K) := geom_integral_of_closed (lineBase K)
  have ht : productMap δ (lineBase K) u v hu hv ≫ pullback.fst δ (lineBase K) ≫ δ =
      pullback.fst δ (lineBase K) ≫ δ := by
    dsimp [productMap]
    rw [Category.assoc, ← Category.assoc (rightMap δ (lineBase K) v hv), right_fst,
      ← Category.assoc, left_fst, Category.assoc, hu]
  apply DML.FieldDML.of_surjective_semiconj π (pullback.fst δ (lineBase K) ≫ δ) j hj f _ hf ht hc
  rcases hdeg with hne | hpcf
  · exact unequal_degree_product_field_dml_ne δ (lineBase K) w (Line.source_smooth K) u v hu hv hne
  · have hpcfu : LinePCF u := nonnegative_canonical_curve_pcf δ w u hu hcan.ge
    exact (product_pcf_field_dml δ (lineBase K) w (Line.source_smooth K) u v hu hv hpcfu hpcf).choose_spec

end DML.Ramification
