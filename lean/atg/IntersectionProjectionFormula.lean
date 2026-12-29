import IntersectionProjection

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2)

theorem intersection_twist (A B : X.Line) (n : ℕ) :
    intersection π dim (A^n*B) (A^n*B) =
      (n:ℤ)^2 * intersection π dim A A +
      2*(n:ℤ)*intersection π dim A B + intersection π dim B B := by
  rw [intersection_mul,intersection_comm π dim (A^n*B) (A^n),
    intersection_comm π dim (A^n*B) B,intersection_mul,intersection_mul,
    ← zpow_natCast A n, intersection_zpow,intersection_zpow,
    intersection_comm π dim (A^(n:ℤ)) A,intersection_zpow,
    intersection_comm π dim (A^(n:ℤ)) B,intersection_zpow,
    intersection_comm π dim B A]
  ring

variable (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)

include dim hf

theorem intersection_pull_self (B : X.Line) :
    intersection π dim (f.lineMap B) (f.lineMap B) =
      (coverDegree f : ℤ) * intersection π dim B B := by
  have := IsProjective.isProper π
  obtain ⟨A,ha⟩ := IsProjective.exists_isVeryAmple π
  have hA := very_ample_intersection_projection π dim f hf ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((ample_of_very ha).eventually_isVeryAmple_mul B π)
  have he (n : ℕ) (hn : N ≤ n) :
      2*(n:ℤ)*(intersection π dim (f.lineMap A) (f.lineMap B) -
        (coverDegree f : ℤ)*intersection π dim A B) +
      (intersection π dim (f.lineMap B) (f.lineMap B) -
        (coverDegree f : ℤ)*intersection π dim B B) = 0 := by
    have h := very_ample_intersection_projection π dim f hf (hN n hn)
    rw [map_mul,map_pow,intersection_twist,intersection_twist,hA] at h
    nlinarith
  have h₁ := he N le_rfl
  have h₂ := he (N+1) (Nat.le_succ _)
  push_cast at h₂
  have hh : intersection π dim (f.lineMap A) (f.lineMap B) =
      (coverDegree f : ℤ)*intersection π dim A B := by nlinarith
  rw [hh,sub_self,mul_zero,zero_add] at h₁
  exact sub_eq_zero.mp h₁

theorem intersection_projection_formula (L M : X.Line) :
    intersection π dim (f.lineMap L) (f.lineMap M) =
      (coverDegree f : ℤ) * intersection π dim L M := by
  have h' := intersection_pull_self π dim f hf (L*M)
  have e₁ := intersection_twist π dim (f.lineMap L) (f.lineMap M) 1
  have e₂ := intersection_twist π dim L M 1
  simp only [pow_one,Nat.cast_one,one_pow,mul_one,one_mul] at e₁ e₂
  rw [map_mul,e₁,e₂,intersection_pull_self π dim f hf L,
    intersection_pull_self π dim f hf M] at h'
  linarith

end DML.Ramification
