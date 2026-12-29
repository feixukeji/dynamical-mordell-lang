module

public import PointDerivative

/-! The needed lower bound for the canonical degree is intrinsic.
For large n the spaces of functions with poles bounded by nP and of
differentials with poles bounded by (n+1)P have dimensions differing
by deg K + 1. Differentiation loses at most one dimension. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K]
    {C : Scheme.{0}} [AlgebraicGeometry.IsIntegral C] {π : C ⟶ Sp K} [IsProjective π]

theorem canonical_floor [CharZero K] (h : SmoothN π 1) : -2 ≤ degree (canonical π) := by
  obtain ⟨P,s,hs,hn,hp⟩ := degree_one_point h
  obtain ⟨b,c,hc⟩ := section_difference π (dim_curve h)
  let n := b.natAbs + (degree (canonical π)).natAbs + 1
  have e : degree (P^n) = (n:ℤ) := by rw [Numeric.power_degree π (dim_curve h),hp,mul_one]
  have e' : degree (canonical π * P * P^n) = degree (canonical π) + 1 + n := by
    rw [degree_mul π (dim_curve h),degree_mul π (dim_curve h),hp,e]
  have hd := section_derivative h hs hn n
  rw [hc _ (by rw [e]; unfold n; omega),hc _ (by rw [e']; unfold n; omega),e,e'] at hd
  omega

theorem big_positive (π : C ⟶ Sp K) [IsProjective π] (dim : topologicalKrullDim C = 1)
    {L : C.Line} (hl : 0 < degree L) : Big L := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  obtain ⟨A,ha⟩ := IsProjective.exists_isVeryAmple π
  obtain ⟨b,hb⟩ := Marked.large_effective π dim
  let n := (b + degree A).natAbs + 1
  have h : Eff (L^n / A) := by
    apply hb
    rw [degree_div π dim,Numeric.power_degree π dim]
    have := (show b + degree A < (n:ℤ) from by unfold n; omega).trans_le
      (le_mul_of_one_le_right (Int.natCast_nonneg _) (by omega : 1 ≤ degree L))
    omega
  have he : Big (L^n) := by simpa using (ample_of_very ha).big.mul_eff h
  exact he.of_pow (Nat.succ_pos _)

theorem low_of_not_general (h : SmoothN π 1) [Smooth π] (hg : ¬ LogGeneral π ∅) :
    degree (canonical π) ≤ 0 := by
  by_contra! hn
  exact hg (general_of_big π (big_positive π (dim_curve h) hn))

end DML.Ramification
