import SurfaceIntersectionPairing

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical DML.Picard

variable {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)

include π dim

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
omit [IsAlgClosed K] in
theorem effective_prime_presentation {L : X.Line} {s : X.Raw} (hs : L.Reg s) (hn : s ≠ 0) :
    ∃ P : PrimePresentation L, ∀ x : X, Order.height x = 1 →
      (x ∈ P.F ↔ ¬ IsUnit (s x)) ∧ (x ∈ P.F → 0 < P.a x) := by
  classical
  have h := rank_two π dim
  have ha : X.atGen s ≠ 0 := (gen_unit_of_ne hs hn).ne_zero
  have hfin := finite_frame π dim L ha
  let T := hfin.toFinset
  have hT (x : X) : x ∈ T ↔ Order.height x = 1 ∧ ¬ IsUnit (s x) := by
    rw [Set.Finite.mem_toFinset]
    change (Order.height x = 1 ∧ ¬ LocalUnit x (L.coeff x * X.atGen s)) ↔ _
    rw [← (hs x).toFn]
    constructor
    · rintro ⟨hh,hu⟩
      exact ⟨hh,fun he => hu (LocalUnit.of_unit he)⟩
    · rintro ⟨hh,hu⟩
      refine ⟨hh,?_⟩
      rintro ⟨u,hu'⟩
      exact hu (X.toFn_injective x hu' ▸ u.isUnit)
  have hparam (x : X) (hx : x ∈ T) :
      ∃ n : ℕ, 0 < n ∧ Associated (s x) ((primeEquation x x)^n) := by
    have hx' := (hT x).mp hx
    have := dvr_prime h x hx'.1
    obtain ⟨n,hn'⟩ := IsDiscreteValuationRing.associated_pow_irreducible
      ((reg_ne_zero_iff hs x).mp hn) (prime_parameter π dim hx'.1)
    have hp : 0 < n := by
      by_contra! hz
      rw [show n = 0 by omega,pow_zero] at hn'
      exact hx'.2 (hn'.isUnit_iff.mpr isUnit_one)
    exact ⟨n,hp,hn'⟩
  choose n hpos hpow using hparam
  let m (x : X) := if hx : x ∈ T then n x hx else 0
  let M := ∏ x ∈ T, (primeLine x)^(m x)
  let a := X.atGen s / ∏ x ∈ T, (X.atGen (primeEquation x))^(m x)
  have ha0 : a ≠ 0 := div_ne_zero ha (Finset.prod_ne_zero_iff.mpr fun x hx =>
    pow_ne_zero _ (prime_equation_ne h ((hT x).mp hx).1 _))
  have hcoeff (F : Finset X) (z : X) :
      (∏ x ∈ F, (primeLine x)^(m x)).coeff z = ∏ x ∈ F, ((primeLine x).coeff z)^(m x) := by
    induction F using Finset.induction_on with
    | empty => simp [coeff_one]
    | @insert x F hx ih =>
      rw [Finset.prod_insert hx,Finset.prod_insert hx,coeff_mul,coeff_pow,ih]
  have hratio (z : X) : ((L/M).coeff z) * a =
      X.toFn z (s z) / ∏ x ∈ T, (X.toFn z (primeEquation x z))^(m x) := by
    dsimp [M,a]
    rw [coeff_div,hcoeff,div_mul_div_comm,← Finset.prod_mul_distrib,← (hs z).toFn]
    congr 1
    apply Finset.prod_congr rfl
    intro x hx
    rw [← mul_pow,← ((prime_curve_cut π dim x ((hT x).mp hx).1).reg z).toFn]
  have hu_prod (F : Finset X) (z : X) (hz : Order.height z = 1) (hF : F ⊆ T) (hne : z ∉ F) :
      LocalUnit z (∏ x ∈ F, (X.toFn z (primeEquation x z))^(m x)) := by
    induction F using Finset.induction_on with
    | empty => exact .one z
    | @insert x F hx ih =>
      rw [Finset.prod_insert hx]
      have hxt := hF (Finset.mem_insert_self ..)
      have hnz : x ≠ z := fun e => hne (e ▸ Finset.mem_insert_self ..)
      have hu := (prime_equation_unit h ((hT x).mp hxt).1 z).mpr
        (fun he => hnz (prime_eq_of_mem ((hT x).mp hxt).1 hz he).symm)
      have hh := (LocalUnit.of_unit hu).zpow (m x : ℤ)
      rw [zpow_natCast] at hh
      exact hh.mul (ih (fun i hi => hF (Finset.mem_insert_of_mem hi))
        (fun e => hne (Finset.mem_insert_of_mem e)))
  have hiso : M.Isomorphic L := by
    apply frame_iso π dim ha0
    intro z hz
    rw [hratio]
    by_cases he : z ∈ T
    · rw [← Finset.insert_erase he,Finset.prod_insert (by simp : z ∉ T.erase z),← div_div]
      have hm : Associated (s z) ((primeEquation z z)^(m z)) := by simpa [m,he] using hpow z he
      obtain ⟨u,hu⟩ := hm.symm
      have hh : X.toFn z (s z) / (X.toFn z (primeEquation z z))^(m z) = X.toFn z (u : X.Os z) := by
        apply (div_eq_iff (pow_ne_zero _ ((map_ne_zero_iff _ (X.toFn_injective z)).mpr
          (prime_equation_ne h hz z)))).mpr
        rw [← map_pow,← map_mul,mul_comm]
        exact congrArg (X.toFn z) hu.symm
      rw [hh,div_eq_mul_inv]
      exact (LocalUnit.of_unit u.isUnit).mul
        (hu_prod (T.erase z) z hz (Finset.erase_subset ..) (by simp)).inv
    · rw [div_eq_mul_inv]
      exact (LocalUnit.of_unit (of_not_not fun hu => he ((hT z).mpr ⟨hz,hu⟩))).mul
        (hu_prod T z hz Subset.rfl he).inv
  refine ⟨⟨T,fun x => (m x : ℤ),fun x hx => ((hT x).mp hx).1,?_⟩,?_⟩
  · simpa only [zpow_natCast] using hiso
  · intro x hx
    exact ⟨⟨fun ht => ((hT x).mp ht).2,fun hnu => (hT x).mpr ⟨hx,hnu⟩⟩,
      fun ht => by
        change (0 : ℤ) < (m x : ℤ)
        exact_mod_cast (show 0 < m x by simpa [m,ht] using hpos x ht)⟩

end DML.Ramification
