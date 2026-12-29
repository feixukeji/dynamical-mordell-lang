module

public import ExceptionalPrime
public import ExceptionalRing
public import IrrationalEigen
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Identify the nonnegative elements with the local ring of the
prime (Y) on the last affine blowup chart K[X/Y,Y]. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Filter Function Set
open scoped Topology

variable {K F : Type} [Field K] [Field F] [Algebra K F]

attribute [local instance] exceptionalPrime_isPrime

abbrev ExceptionalLocal (K : Type) [Field K] :=
  Localization.AtPrime (exceptionalPrime K)

namespace PrimitiveModel

variable {z : Fin 2 → F} {φ : F →ₐ[K] F} {d : ℕ} (M : PrimitiveModel K z φ d)

abbrev chart : Polynomial (Polynomial K) →+* F := evaluateChart (M.x/M.y) M.y

theorem chart_inj : Injective M.chart :=
  evaluateChart_injective M.W M.y _ M.hy M.direction

theorem order_chart (Q : Polynomial (Polynomial K)) (hne : Q ≠ 0) :
    M.W (M.chart Q) = ↑(Q.natTrailingDegree : ℤ) :=
  value_evaluateChart M.W M.y _ M.hy M.direction Q hne

theorem positive_iff (Q : Polynomial (Polynomial K)) :
    0 < M.W (M.chart Q) ↔ Q ∈ exceptionalPrime K :=
  evaluateChart_pos_iff M.W M.y _ M.hy M.direction Q

theorem chart_unit (q : (exceptionalPrime K).primeCompl) : IsUnit (M.chart q) := by
  apply isUnit_iff_ne_zero.mpr
  intro e
  exact q.property ((M.positive_iff _).mp (by rw [e,M.W.map_zero]; exact WithTop.coe_lt_top _))

def localMap : ExceptionalLocal K →+* F := IsLocalization.lift M.chart_unit

theorem localMap_apply (P : Polynomial (Polynomial K)) :
    M.localMap (algebraMap _ (ExceptionalLocal K) P) = M.chart P :=
  IsLocalization.lift_eq M.chart_unit P

theorem localMap_inj : Injective M.localMap := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨⟨p,q⟩,he⟩ := IsLocalization.surj (exceptionalPrime K).primeCompl a
  have hm := congrArg M.localMap he
  simp only [map_mul,ha,zero_mul,M.localMap_apply] at hm
  have hp := M.chart_inj ((map_zero _).trans hm)
  apply (IsLocalization.map_units (ExceptionalLocal K) q).mul_right_cancel
  rw [zero_mul]
  exact he.trans ((congrArg (algebraMap _ (ExceptionalLocal K)) hp.symm).trans (map_zero _))

theorem nonnegative_iff (a : F) : 0 ≤ M.W a ↔ a ∈ range M.localMap := by
  rw [exceptional_ring M.W M.x M.y M.gen M.hy M.direction]
  constructor
  · rintro ⟨p,q,hq,rfl⟩
    let t : (exceptionalPrime K).primeCompl := ⟨q,fun h => hq (Ideal.mem_span_singleton.mp h)⟩
    let j := algebraMap (Polynomial (Polynomial K)) (ExceptionalLocal K)
    refine ⟨j p * ↑(IsLocalization.map_units (ExceptionalLocal K) t).unit⁻¹,?_⟩
    apply (eq_div_iff (M.chart_unit t).ne_zero).mpr
    change _ * M.chart q = M.chart p
    rw [← M.localMap_apply q,← map_mul,mul_assoc]
    have h : ↑(IsLocalization.map_units (ExceptionalLocal K) t).unit⁻¹ * algebraMap _ (ExceptionalLocal K) q = 1 :=
      Units.inv_mul _
    rw [h,mul_one]
    exact M.localMap_apply _
  · rintro ⟨b,rfl⟩
    obtain ⟨⟨p,q⟩,he⟩ := IsLocalization.surj (exceptionalPrime K).primeCompl b
    have hm := congrArg M.localMap he
    simp only [map_mul,M.localMap_apply] at hm
    exact ⟨p,q,fun h => q.property (Ideal.mem_span_singleton.mpr h),
      (eq_div_iff (M.chart_unit q).ne_zero).mpr hm⟩

end PrimitiveModel

end DML.Eigen
