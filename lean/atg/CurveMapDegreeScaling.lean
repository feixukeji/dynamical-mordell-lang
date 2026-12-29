import FibreIntersectionDegree
import CurveMapCanonical

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

set_option backward.isDefEq.respectTransparency false in
theorem curve_map_degree_scaling {K : Type} [Field K] [IsAlgClosed K]
    {X C : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral C]
    (π : X ⟶ Sp K) [IsProjective π] (w : SmoothN π 1)
    (ρ : C ⟶ Sp K) [IsProjective ρ] (wc : SmoothN ρ 1)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (v : C ⟶ X) (hv : v ≫ π = ρ) (L : X.Line) :
    degree (v.lineMap (f.lineMap L)) = (coverDegree f : ℤ) * degree (v.lineMap L) := by
  classical
  by_cases hnc : ∃ a b : C, v a ≠ v b
  · obtain ⟨_,_⟩ := curve_map_nonconstant π w ρ wc v hv hnc
    have := w.smooth
    have := wc.smooth
    have : Flat v := v.flat_of_smooth_lqf ρ π (fun _ => by rw [w.rdim,wc.rdim])
    have : Flat f := f.flat_of_smooth_lqf π π (fun _ => by rw [w.rdim,w.rdim])
    rw [flat_projection π (dim_curve w) ρ (dim_curve wc) v hv,
      flat_projection π (dim_curve w) π (dim_curve w) f hf,
      flat_projection π (dim_curve w) ρ (dim_curve wc) v hv]
    ring
  · push Not at hnc
    rw [degree_constant_pull π ρ (dim_curve wc) v hnc (f.lineMap L),
      degree_constant_pull π ρ (dim_curve wc) v hnc L,mul_zero]

end DML.Ramification
