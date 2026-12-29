import IntersectionProjectionFormula
import RelativePicard

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)

include dim hf

omit [CharZero K] in
theorem prime_self_projection {x y : X} (hx : Order.height x = 1) (hy : f x = y)
    (hs : (⇑f) ⁻¹' {y} = {x}) :
    ∃ n : ℕ, 0 < n ∧ localLength f x = (n : ℕ∞) ∧
      (coverDegree f : ℤ) * weight (primeLine y) y = (n:ℤ)^2 * weight (primeLine x) x := by
  have := IsProjective.isProper π
  have hy' : Order.height y = 1 := hy ▸ (height_image π f x).trans hx
  obtain ⟨n,hn,hlen,he⟩ := prime_moving_iso π dim f hx hy hs
  have hh := intersection_projection_formula π dim f hf (primeLine y) (primeLine y)
  rw [intersection_prime π dim hy'] at hh
  rw [intersection_iso_left π dim he.symm,intersection_comm π dim ((primeLine x)^n) _,
    intersection_iso_left π dim he.symm,← zpow_natCast,intersection_zpow,
    intersection_comm π dim ((primeLine x)^(n:ℤ)) (primeLine x),intersection_zpow,
    intersection_prime π dim hx] at hh
  refine ⟨n,hn,hlen,?_⟩
  rw [pow_two,mul_assoc]
  exact hh.symm

end DML.Ramification
