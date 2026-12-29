import LineReturnDML
import FullCycles
import RateCriterion

/-! On the geometric plane the deficient point can be chosen
independently of the return time. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [CharZero K]
open DML.Extension
variable (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))

theorem strict_of_power {X : Scheme.{0}} (u : X ⟶ X) (z : X) (b : ℕ)
    {a : ℕ} (hs : StrictReturns (morphismIterate u a) z (b^a)) :
    StrictReturns u z b := by
  intro n hn hfix hfull
  have hr : (⇑(morphismIterate u a))^[n] z = z := by
    rw [← iterate_apply,iterate_mul_hom,iterate_apply,Nat.mul_comm,Function.iterate_mul]
    exact Function.iterate_fixed hfix a
  have hbad := hs n hn hr
  change ¬ fibreIdeal (morphismIterate (morphismIterate u a) n) z ≤ _ at hbad
  rw [iterate_mul_hom,← pow_mul,mul_comm a n,pow_mul] at hbad
  exact hbad (full_at_multiples u z hfix hfull a)

include hf hd hp

theorem geometric_returning_line_strict (bad : ¬ FieldDML (base K) f hf)
    (g : space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K))
    (hg : g ≫ base (AlgebraicClosure K) = base (AlgebraicClosure K))
    (he : g ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f)
    (l : Line (AlgebraicClosure K)) (a : ℕ) (ha : 0 < a)
    (hl : (⇑(morphismIterate g a)) ⁻¹' l.carrier = l.carrier) :
    ∃ p ∈ l.carrier, p ∈ maximalCycles g d ∧ StrictReturns g p d := by
  obtain ⟨p,hp',hm,hs⟩ := geometric_line_strict _ (iterate_over f _ hf a)
    (one_lt_pow₀ hd ha.ne') (polarized_iterate f hp a) (fun h => bad
      (FieldDML.of_iterate _ _ _ ha h)) _ (iterate_over g _ hg a) (iterate_compatible _ he a) l hl
  exact ⟨p,hp',maximalCycles_iterate_subset g d a ha hm,strict_of_power g p d hs⟩

theorem geometric_strict_cycle (bad : ¬ FieldDML (base K) f hf)
    (g : space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K))
    (hg : g ≫ base (AlgebraicClosure K) = base (AlgebraicClosure K))
    (he : g ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f) :
    ∃ p ∈ maximalCycles g d, StrictReturns g p d := by
  classical
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
  have sq := dynamic_square (base K) _ _ _ (plane_square (geomBase K)) f hf g hg he
  have : IsFinite g := MorphismProperty.of_isPullback sq (inferInstance : IsFinite f)
  have : AlgebraicGeometry.Surjective g :=
    MorphismProperty.of_isPullback sq (inferInstance : AlgebraicGeometry.Surjective f)
  have : IsDominant g := ⟨g.surjective.denseRange⟩
  let S := maximalCycles g d
  have hfin : S.Finite := (maximal_set g hg hd (change_weight f hp _ g he)).1
  let _ := hfin.fintype
  by_contra h
  have hex (z : S) : ∃ n : ℕ, 0 < n ∧ (⇑g)^[n] z.val = z.val ∧
      localIdeal g z.val n ≤ maximalIdeal ((space (AlgebraicClosure K)).Os z.val)^(d^n) := by
    by_contra hn
    exact h ⟨z.val,z.property,fun i hi hr hi' => hn ⟨i,hi,hr,hi'⟩⟩
  choose a ha hr ho using hex
  let n := ∏ z : S, a z
  have hn : 0 < n := Finset.prod_pos fun z _ => ha z
  obtain ⟨p,hm,hbad⟩ := geometric_order_defect _ (iterate_over f _ hf n)
    (one_lt_pow₀ hd hn.ne') (polarized_iterate f hp n) (fun h => bad
      (FieldDML.of_iterate _ _ _ hn h)) _ (iterate_over g _ hg n) (iterate_compatible _ he n)
  let w : S := ⟨p,maximalCycles_iterate_subset g d n hn hm⟩
  obtain ⟨k,hk⟩ := (show a w ∣ n from Finset.dvd_prod_of_mem a (Finset.mem_univ w))
  change ¬ fibreIdeal (morphismIterate (morphismIterate g n) 1) p ≤ _ at hbad
  rw [iterate_mul_hom,mul_one,hk,pow_mul] at hbad
  exact hbad (full_at_multiples g p (hr w) (ho w) k)

end DML.ProjectivePlane
