import NumericFinitePull
import PrimeIntersectionSign

noncomputable section
namespace DML.Numeric
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
theorem negative_prime_unique {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K)
    [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {x : X} (hx : Order.height x = 1) (hneg : weight (primeLine x) x < 0) :
    (⇑f) ⁻¹' {f x} = {x} := by
  classical
  have := IsProjective.isProper π
  have : LocallyOfFiniteType π := inferInstance
  obtain ⟨H,hH⟩ := IsProjective.exists_isVeryAmple π
  have hH' := ample_of_very hH
  obtain ⟨v,hv⟩ := primePull_surjective π f hf H hH' (primeClass (primeLine x))
  let x' : PrimePoint X := ⟨x,hx⟩
  obtain ⟨a,ha,hax⟩ := primePull_apply π f hf H hH' x'
  have heval : a * v.val (primeNext π f x') = (weight (primeLine x) x : ℝ) := by
    rw [← hax v, hv]
    rfl
  have hvneg : v.val (primeNext π f x') < 0 := by
    have hn : (weight (primeLine x) x : ℝ) < 0 := by exact_mod_cast hneg
    nlinarith
  apply Set.Subset.antisymm
  · intro y hy
    have hfy : f y = f x := hy
    have hyh : Order.height y = 1 := by
      rw [← height_image π f y, hfy]
      exact (height_image π f x).trans hx
    let y' : PrimePoint X := ⟨y,hyh⟩
    obtain ⟨b,hb,hby⟩ := primePull_apply π f hf H hH' y'
    have heq : primeNext π f y' = primeNext π f x' := Subtype.ext hfy
    have hvnonneg : 0 ≤ (weight (primeLine x) y : ℝ) ∨ y = x := by
      by_cases hyx : x = y
      · exact Or.inr hyx.symm
      · left
        exact_mod_cast distinct_prime_nonnegative π dim hx hyh hyx
    rcases hvnonneg with hh | hh
    · have heval' : b * v.val (primeNext π f x') = (weight (primeLine x) y : ℝ) := by
        rw [← heq, ← hby v, hv]
        rfl
      have := mul_neg_of_pos_of_neg hb hvneg
      exact ((not_lt_of_ge hh) (heval' ▸ this)).elim
    · exact hh
  · exact singleton_subset_iff.mpr rfl

end DML.Numeric
