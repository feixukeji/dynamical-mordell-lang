module

public import FactorialFrame

/-! One boundary prime generates the line-bundle classes. This follows
the excision argument in TauCeti/AlgebraicGeometry/ProjectiveSpectrum/Picard
(Apache 2.0), expressed using DVRs and X.Line on the OAI toolchain. -/
@[expose] public noncomputable section
namespace DML.Picard
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry DML.Ramification

variable {K : Type} [Field K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    {x : X} (hx : Order.height x = 1)

include π dim hx

omit [IsProjective π] in
theorem prime_parameter : Irreducible (primeEquation x x) := by
  have := dvr_prime (rank_two π dim) x hx
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,← stalk_at_prime]
  exact (cuts_cartier (prime_cartier (rank_two π dim) x hx)).stalk x

omit [IsProjective π] in
theorem clear_boundary {L : X.Line} {a : X.Fn} (ha : a ≠ 0)
    (h : ∀ y : X, Order.height y = 1 → y ≠ x → LocalUnit y (L.coeff y * a)) :
    ∃ n : ℤ, ((primeLine x)^n).Isomorphic L := by
  have sm := rank_two π dim
  have := dvr_prime sm x hx
  obtain ⟨n,hn⟩ := local_strip (prime_parameter π dim hx)
    (mul_ne_zero (L.coeff_ne_zero x) ha)
  let s := primeEquation x
  let A := primeLine x
  have hs : A.Reg s := (cuts_cartier (prime_cartier sm x hx)).reg
  have hne : X.atGen s ≠ 0 := prime_equation_ne sm hx (genericPoint X)
  refine ⟨n,frame_iso π dim (a := a / X.atGen s ^ n) (div_ne_zero ha (zpow_ne_zero _ hne)) ?_⟩
  intro y hy
  rw [coeff_div,coeff_zpow,div_mul_div_comm,← mul_zpow,← (hs y).toFn]
  by_cases e : y = x
  · subst y; exact hn
  have hu : IsUnit (s y) := (prime_equation_unit sm hx y).mpr
    (fun he => e (prime_eq_of_mem hx hy he))
  rw [div_eq_mul_inv]
  exact (h y hy e).mul ((LocalUnit.of_unit hu).zpow n).inv

theorem excision {U : X.Opens} [Nonempty U] [UniqueFactorizationMonoid Γ(X,U)]
    (hU : IsAffineOpen U) (hb : (U : Set X) = (closure {x})ᶜ) (L : X.Line) :
    ∃ n : ℤ, ((primeLine x)^n).Isomorphic L := by
  obtain ⟨a,ha,h⟩ := factorial_frame (rank_two π dim) hU L dim
  refine clear_boundary π dim hx ha (fun y hy hne => h y ?_ hy)
  exact hb.ge (fun hm => hne (prime_eq_of_mem hx hy hm))

end DML.Picard
