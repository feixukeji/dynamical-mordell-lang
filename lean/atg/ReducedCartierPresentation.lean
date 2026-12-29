import ReducedCartierPrime

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical DML.Picard

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
theorem reduced_cut_presentation {K : Type} [Field K] {X C : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsReduced C]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (i : C ⟶ X) [IsClosedImmersion i]
    {L : X.Line} {s : X.Raw} (hs : Cut i L s) (hn : s ≠ 0) :
    ∃ F : Finset X, (∀ x : X, x ∈ F ↔ Order.height x = 1 ∧ x ∈ range (⇑i)) ∧
      (∏ x ∈ F, primeLine x).Isomorphic L := by
  classical
  have h := rank_two π dim
  have ha : X.atGen s ≠ 0 := (gen_unit_of_ne hs.reg hn).ne_zero
  have hfin := finite_frame π dim L ha
  let T := hfin.toFinset
  have hT (x : X) : x ∈ T ↔ Order.height x = 1 ∧ ¬ IsUnit (s x) := by
    rw [Set.Finite.mem_toFinset]
    change (Order.height x = 1 ∧ ¬ LocalUnit x (L.coeff x * X.atGen s)) ↔ _
    rw [← (hs.reg x).toFn]
    constructor
    · rintro ⟨hh,hu⟩
      exact ⟨hh,fun he => hu (LocalUnit.of_unit he)⟩
    · rintro ⟨hh,hu⟩
      refine ⟨hh,?_⟩
      rintro ⟨u,hu'⟩
      exact hu (X.toFn_injective x hu' ▸ u.isUnit)
  let M := ∏ x ∈ T, primeLine x
  let a := X.atGen s / ∏ x ∈ T, X.atGen (primeEquation x)
  have ha0 : a ≠ 0 := div_ne_zero ha (Finset.prod_ne_zero_iff.mpr fun x hx =>
    prime_equation_ne h ((hT x).mp hx).1 _)
  have hcoeff (F : Finset X) (z : X) :
      (∏ x ∈ F, primeLine x).coeff z = ∏ x ∈ F, (primeLine x).coeff z := by
    induction F using Finset.induction_on with
    | empty => simp [coeff_one]
    | @insert x F hx ih => rw [Finset.prod_insert hx,Finset.prod_insert hx,coeff_mul,ih]
  have hratio (z : X) : ((L/M).coeff z) * a =
      X.toFn z (s z) / ∏ x ∈ T, X.toFn z (primeEquation x z) := by
    dsimp [M,a]
    rw [coeff_div,hcoeff,div_mul_div_comm,← Finset.prod_mul_distrib,← (hs.reg z).toFn]
    congr 1
    apply Finset.prod_congr rfl
    intro x hx
    rw [← ((prime_curve_cut π dim x ((hT x).mp hx).1).reg z).toFn]
  have hu_prod (F : Finset X) (z : X) (hz : Order.height z = 1) (hF : F ⊆ T) (hne : z ∉ F) :
      LocalUnit z (∏ x ∈ F, X.toFn z (primeEquation x z)) := by
    induction F using Finset.induction_on with
    | empty => exact .one z
    | @insert x F hx ih =>
      rw [Finset.prod_insert hx]
      have hxt := hF (Finset.mem_insert_self ..)
      have hnz : x ≠ z := fun e => hne (e ▸ Finset.mem_insert_self ..)
      have hu := (prime_equation_unit h ((hT x).mp hxt).1 z).mpr
        (fun he => hnz (prime_eq_of_mem ((hT x).mp hxt).1 hz he).symm)
      exact (LocalUnit.of_unit hu).mul (ih (fun i hi => hF (Finset.mem_insert_of_mem hi))
        (fun e => hne (Finset.mem_insert_of_mem e)))
  have hiso : M.Isomorphic L := by
    apply frame_iso π dim ha0
    intro z hz
    rw [hratio]
    by_cases he : z ∈ T
    · rw [← Finset.insert_erase he,Finset.prod_insert (by simp : z ∉ T.erase z),← div_div]
      have hm := reduced_cut_associated π dim i hs hz ((hT z).mp he).2
      obtain ⟨u,hu⟩ := hm.symm
      have hh : X.toFn z (s z) / X.toFn z (primeEquation z z) = X.toFn z (u : X.Os z) := by
        apply (div_eq_iff ((map_ne_zero_iff _ (X.toFn_injective z)).mpr
          (prime_equation_ne h hz z))).mpr
        rw [← map_mul,mul_comm]
        exact congrArg (X.toFn z) hu.symm
      rw [hh,div_eq_mul_inv]
      exact (LocalUnit.of_unit u.isUnit).mul
        (hu_prod (T.erase z) z hz (Finset.erase_subset ..) (by simp)).inv
    · rw [div_eq_mul_inv]
      exact (LocalUnit.of_unit (of_not_not fun hu => he ((hT z).mpr ⟨hz,hu⟩))).mul
        (hu_prod T z hz Subset.rfl he).inv
  refine ⟨T,fun x => ?_,hiso⟩
  rw [hT,hs.toCuts.isUnit_iff,← i.mem_support_ker]
  simp

end DML.Ramification
