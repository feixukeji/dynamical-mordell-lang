module

public import CartierCurve

/-! Local equations of a reduced prime divisor. A critical prime
occurs with coefficient at least one in the Jacobian. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Vojta.Geometry
open scoped nonZeroDivisors

variable {X : Scheme.{0}}

abbrev primeEquation (x : X) : X.Raw := cartierSection (incl x).ker
abbrev primeLine (x : X) : X.Line := cartierLine (incl x).ker

theorem stalk_at_prime (x : X) :
    (incl x).ker.stalk x = maximalIdeal (X.Os x) := by
  suffices ∀ y : locus x, y = genericPoint (locus x) →
      (incl x).ker.stalk (incl x y) = maximalIdeal (X.Os (incl x y)) by
    exact Eq.mp (congrArg (fun a : X => (incl x).ker.stalk a = maximalIdeal (X.Os a))
      (locus_generic x)) (this _ rfl)
  rintro _ rfl
  rw [(incl x).stalk_ker]
  let g := (incl x).mapOs (genericPoint (locus x))
  let _ := (locus x).fieldGeneric
  apply le_antisymm (le_maximalIdeal (RingHom.ker_ne_top g))
  intro a ha
  exact of_not_not fun hn => mem_nonunits_iff.mp ha
    (IsUnit.of_map g a (isUnit_iff_ne_zero.mpr hn))

variable [AlgebraicGeometry.IsIntegral X] {K : Type} [Field K]
    {π : X ⟶ Sp K} (h : SmoothN π 2) {x : X} (hx : Order.height x = 1)
include h hx

theorem prime_equation_ne (z : X) : primeEquation x z ≠ 0 :=
  mem_nonZeroDivisors_iff_ne_zero.mp
    ((cuts_cartier (prime_cartier h x hx)).regular (prime_cartier h x hx) z)

theorem prime_equation_unit (z : X) :
    IsUnit (primeEquation x z) ↔ z ∉ closure {x} := by
  rw [← locus_range,← (incl x).mem_support_ker]
  exact (cuts_cartier (prime_cartier h x hx)).isUnit_iff

theorem prime_equation_dvd (a : X.Os x) (hn : ¬ IsUnit a) : primeEquation x x ∣ a := by
  rw [← Ideal.mem_span_singleton]
  have e : (incl x).ker.stalk x = Ideal.span {primeEquation x x} :=
    (cuts_cartier (prime_cartier h x hx)).stalk x
  rw [← e,stalk_at_prime]
  exact mem_nonunits_iff.mpr hn

theorem prime_jacobian (f : X ⟶ X) (hf : f ≫ π = π) (hc : ¬ f.EtaleAt x) :
    primeEquation x x ∣ h.jacobian h hf x :=
  prime_equation_dvd h hx _ (fun hu => hc (etale_of_det h h f hf x hu))

end DML.Ramification
