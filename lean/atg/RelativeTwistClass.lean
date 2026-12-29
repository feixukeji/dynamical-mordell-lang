import RelativeAmpleGap
import NegativeSectionNumeric

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Numeric

set_option backward.isDefEq.respectTransparency false in
theorem relative_twist_numClass {K : Type} [Field K] [IsAlgClosed K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) (f : X ⟶ X) {d : ℕ}
    (htwist : ∀ A : X.Line, ∃ T : B.Line,
      degree T = 0 ∧ (f.lineMap A).Isomorphic (A^d * p.lineMap T))
    {H : X.Line} (ha : H.IsAmple) :
    numClass (f.lineMap H) = (d:ℝ) • numClass H := by
  have := IsProjective.isProper ρ
  have := QuasiCompact.compactSpace_of_compactSpace ρ
  obtain ⟨b,_,hb⟩ := isClosed_univ.exists_closed_singleton
    (Set.univ_nonempty : (Set.univ : Set B).Nonempty)
  obtain ⟨T,hT,hL⟩ := htwist H
  have hn : ∀ z : X, Order.height z = 1 → weight (f.lineMap H) z = (d:ℤ)*weight H z := by
    intro z hz
    rw [weight_congr_prime π hz hL,weight_mul_prime π hz,← zpow_natCast,
      weight_zpow_prime π hz,pulled_degree_multiple π ρ w p hb T hz,hT,zero_mul,add_zero]
  have hh := numClass_of_weight_scaling π ha hn
  simpa only [Int.cast_natCast] using hh

theorem ample_of_geom {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] {L : X.Line}
    (hL : ((geomProj π).lineMap L).IsAmple) : L.IsAmple := by
  have := IsProjective.isProper π
  obtain ⟨A,hA⟩ := IsProjective.exists_isAmple π
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop 0).and
    (hL.eventually_globallyGenerated_mul (((geomProj π).lineMap A)⁻¹))).exists
  have hgg : (L^n / A).GloballyGenerated := by
    apply globallyGenerated_of_geom π
    simpa only [map_div,map_pow,div_eq_mul_inv,map_inv,map_mul] using h
  have hh := hA.mul_globallyGenerated hgg
  rw [mul_comm,div_mul_cancel] at hh
  exact (OAI.NumberTheory.Transcendence.LineBundle.isAmple_pow_iff hn).mp hh

end DML.Ramification
