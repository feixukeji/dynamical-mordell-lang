import PlanePrimeForm

/-! Positive degree factors both cut out curves, so a reduced
equation for a single prime cannot factor nontrivially. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification DML.Picard
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {x : space K}
    (hx : Order.height x = 1) {m : ℕ} {P : Form K}
    (hp : P.IsHomogeneous m) (hne : P ≠ 0)
    (hcut : ∀ z : space K, Ideal.span {PSpace.poly P z} = (incl x).ker.stalk z)

include hx hp hne hcut

theorem prime_form_factor {A : Form K} (ha : A ∣ P)
    (hu : IsUnit (PSpace.poly A x)) : IsUnit A := by
  obtain ⟨B,hB⟩ := ha
  have ha' : A ≠ 0 := left_ne_zero_of_mul (hB.symm.trans_ne hne)
  have hh := (homogeneous_factors hp hne hB).1
  by_cases hd : A.totalDegree = 0
  · have e := totalDegree_eq_zero_iff_eq_C.mp hd
    exact e.symm ▸ (isUnit_iff_ne_zero.mpr (show A.coeff 0 ≠ 0 from
      fun h => ha' (e.trans ((congrArg C h).trans (map_zero _))))).map C
  have hs : PSpace.poly A ≠ 0 := fun e =>
    formValue_ne hh ha' (by rw [formValue,RingHom.comp_apply,e,map_zero])
  obtain ⟨_,_,_,z,hz,hz'⟩ := section_zero_curve (Nat.pos_of_ne_zero hd) _
    (PSpace.reg_poly hh) hs
  have he : z ∈ closure {x} := by
    by_contra h
    have hh' : IsUnit (primeEquation x z) :=
      (prime_equation_unit (rank_two (base K) (surface K)) hx z).mpr h
    have htop : Ideal.span {PSpace.poly P z} = ⊤ := by
      rw [hcut,(cuts_cartier (prime_cartier (rank_two (base K) (surface K)) x hx)).stalk]
      exact Ideal.span_singleton_eq_top.mpr hh'
    have hu' := Ideal.span_singleton_eq_top.mp htop
    rw [hB,map_mul,Pi.mul_apply,IsUnit.mul_iff] at hu'
    exact hz' hu'.1
  exact (hz' ((prime_eq_of_mem hx hz he).symm ▸ hu)).elim

theorem reduced_prime_form : Prime P := by
  have hs : Associated (PSpace.poly P x) (primeEquation x x) := by
    rw [← Ideal.span_singleton_eq_span_singleton,hcut]
    exact (cuts_cartier (prime_cartier (rank_two (base K) (surface K)) x hx)).stalk x
  have hi := hs.irreducible_iff.mpr (prime_parameter (base K) (surface K) hx)
  apply Irreducible.prime
  constructor
  · intro h
    exact hi.not_isUnit ((h.map PSpace.poly).apply x)
  intro A B he
  have hh : PSpace.poly P x = PSpace.poly A x * PSpace.poly B x := by
    rw [he,map_mul,Pi.mul_apply]
  rcases hi.isUnit_or_isUnit hh with ha|hb
  · exact Or.inl (prime_form_factor hx hp hne hcut ⟨B,he⟩ ha)
  · exact Or.inr (prime_form_factor hx hp hne hcut ⟨A,he.trans (mul_comm _ _)⟩ hb)

end DML.ProjectivePlane
