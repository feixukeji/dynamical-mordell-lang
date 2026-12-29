import RelativeNumericalSpan
import CurveMapCanonical

noncomputable section
namespace DML.Picard
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

set_option backward.isDefEq.respectTransparency false in
theorem relative_scaling_twist {K : Type} [Field K] [IsAlgClosed K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral B]
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) (f : X ⟶ X) (g : B ⟶ B)
    [IsFinite g] [IsDominant g] (hc : f ≫ p = p ≫ g) (hg : g ≫ ρ = ρ)
    {d : ℕ} (hd : coverDegree g = d) {S L : X.Line}
    (hS : (f.lineMap S).Isomorphic (S^d)) (m : ℤ) (N : B.Line)
    (hL : (S^m * p.lineMap N).Isomorphic L) :
    ∃ T : B.Line, degree T = 0 ∧ (f.lineMap L).Isomorphic (L^d * p.lineMap T) := by
  let T := g.lineMap N / N^d
  have := w.smooth
  have : Flat g := g.flat_of_smooth_lqf ρ ρ (fun _ => by rw [w.rdim,w.rdim])
  have hT : degree T = 0 := by
    dsimp [T]
    rw [degree_div ρ (dim_curve w),flat_projection ρ (dim_curve w) ρ (dim_curve w) g hg,
      Numeric.power_degree ρ (dim_curve w),hd,sub_self]
  have hP : f.lineMap (p.lineMap N) = p.lineMap (g.lineMap N) := by
    change ((f.lineMap).comp p.lineMap) N = _
    rw [← Scheme.Hom.comp_lineMap,hc,Scheme.Hom.comp_lineMap]
    rfl
  have hfL := hL.pull f
  rw [map_mul,map_zpow,hP] at hfL
  have he := (hS.zpow m).mul (LineBundle.Isomorphic.refl (p.lineMap (g.lineMap N)))
  have hh := (hL.pow d).mul (LineBundle.Isomorphic.refl (p.lineMap T))
  rw [mul_pow,← map_pow,← zpow_natCast (S^m) d,← zpow_mul] at hh
  rw [← zpow_natCast S d,← zpow_mul,mul_comm (d:ℤ) m] at he
  rw [mul_assoc,← map_mul,show N^d * T = g.lineMap N from by dsimp [T]; rw [mul_comm,div_mul_cancel]] at hh
  exact ⟨T,hT,hfL.symm.trans (he.trans hh)⟩

end DML.Picard
