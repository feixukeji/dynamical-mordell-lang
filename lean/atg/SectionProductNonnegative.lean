import SectionPairIntersection
import PrimeIntersectionSign

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem section_product_nonnegative {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [Smooth p] [IsProjective p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅
      ProjectiveLine (Sp B.Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    (F : Finset X) (hF : ∀ x ∈ F, Order.height x = 1)
    (hsec : ∀ x ∈ F, ∃ s : B ⟶ X, IsClosedImmersion s ∧ s ≫ p = 𝟙 _ ∧ s (genericPoint B) = x)
    (hcard : 2 ≤ F.card) :
    0 ≤ intersection π dim (∏ x ∈ F, primeLine x) (∏ x ∈ F, primeLine x) := by
  classical
  let W (x : X) : ℤ := weight (primeLine x) x
  have hpair (x y : X) (hx : x ∈ F) (hy : y ∈ F) :
      W x + W y = 2*weight (primeLine x) y := by
    obtain ⟨s,_,hs,rfl⟩ := hsec x hx
    obtain ⟨t,_,ht,rfl⟩ := hsec y hy
    exact section_pair_intersection π dim ρ w p hp e he s t hs ht
  have hsum : 0 ≤ ∑ x ∈ F, W x := by
    by_cases hpos : ∀ x ∈ F, 0 ≤ W x
    · exact Finset.sum_nonneg hpos
    · push Not at hpos
      obtain ⟨x,hx,hn⟩ := hpos
      have hb (y : X) (hy : y ∈ F.erase x) : -W x ≤ W y := by
        have hneq := Finset.ne_of_mem_erase hy
        have hmem := Finset.mem_of_mem_erase hy
        have h := distinct_prime_nonnegative π dim (hF x hx) (hF y hmem) hneq.symm
        have hh := hpair x y hx hmem
        omega
      have hl := Finset.sum_le_sum (fun y hy => hb y hy)
      rw [Finset.sum_const,nsmul_eq_mul] at hl
      have hcount : 1 ≤ ((F.erase x).card : ℤ) := by
        rw [Finset.card_erase_of_mem hx]
        exact_mod_cast (show 1 ≤ F.card-1 by omega)
      have he := Finset.sum_erase_add F W hx
      nlinarith [mul_le_mul_of_nonneg_right hcount (show 0 ≤ -W x by omega)]
  let Q : PrimePresentation (∏ x ∈ F, primeLine x) :=
    ⟨F,fun _ => 1,hF,by simp; exact LineBundle.Isomorphic.refl _⟩
  let I := intersection π dim (∏ x ∈ F, primeLine x) (∏ x ∈ F, primeLine x)
  have hI : 2*I = ∑ x ∈ F, ∑ y ∈ F, (W x + W y) := by
    dsimp only [I]
    rw [intersection_eq_of_presentation π dim Q]
    simp only [Q,one_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [weight_prod_prime π F _ (hF x hx),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    exact (hpair y x hy hx).symm.trans (add_comm ..)
  have hI' : 0 ≤ (∑ x ∈ F, ∑ y ∈ F, (W x + W y)) := by
    rw [show (∑ x ∈ F, ∑ y ∈ F, (W x + W y)) =
        (F.card:ℤ)*(∑ x ∈ F, W x) + (F.card:ℤ)*(∑ y ∈ F, W y) by
      calc
        _ = ∑ x ∈ F, ((F.card:ℤ)*W x + ∑ y ∈ F, W y) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
        _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hsum) (mul_nonneg (Nat.cast_nonneg _) hsum)
  omega

end DML.Ramification
