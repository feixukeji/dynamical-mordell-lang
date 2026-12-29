import EffectivePrimePresentation

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2)

theorem very_ample_intersection_pos {A : X.Line} (ha : A.IsVeryAmple π) :
    0 < intersection π dim A A := by
  classical
  have : Nontrivial X := nontrivial_of_dim (by rw [dim]; decide)
  obtain ⟨s,hs,z,hz⟩ := ha.globallyGenerated.eff
  have hn : s ≠ 0 := fun he => hz.ne_zero (congrFun he z)
  obtain ⟨x,hx⟩ := exists_zero ha hs
  have := π.isRegularLocalRing x
  have := normal_of_smooth π x
  obtain ⟨y,hy,_,hnu⟩ := divisor_through hs (gen_unit_of_ne hs hn).ne_zero x hx
  have hy' := height_dvr π dim y
  obtain ⟨P,hP⟩ := effective_prime_presentation π dim hs hn
  have hm := (hP y hy').1.mpr hnu
  have hpos := (hP y hy').2 hm
  have hA := ample_of_very ha
  have hall : ∀ y ∈ P.F, 0 ≤ P.a y * weight A y :=
    fun y hy => mul_nonneg ((hP y (P.prime y hy)).2 hy).le (weight_pos y π (P.prime y hy) hA).le
  have hle := Finset.single_le_sum (f := fun y => P.a y * weight A y) hall hm
  rw [intersection_eq_of_presentation π dim P A]
  exact (mul_pos hpos (weight_pos y π hy' hA)).trans_le hle

theorem ample_intersection_pos {H : X.Line} (ha : H.IsAmple) :
    0 < intersection π dim H H := by
  have := IsProjective.isProper π
  obtain ⟨n,hn,hA⟩ := ha.exists_isVeryAmple π
  have h := very_ample_intersection_pos π dim hA
  rw [← zpow_natCast,intersection_zpow,intersection_comm π dim (H^(n:ℤ)) H,
    intersection_zpow] at h
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h (Int.natCast_nonneg _))
    (Int.natCast_nonneg _)

end DML.Ramification
