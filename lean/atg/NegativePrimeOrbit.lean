import NegativeUnique
import NegativeDescentOrbit

/-! The fibre uniqueness of a negative curve persists along all
iterates which remain negative. -/
noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
variable (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)

def NegativePrime (X : Scheme.{0}) : Set X :=
  {x | Order.height x = 1 ∧ weight (primeLine x) x < 0}

include π dim hf

theorem negative_preimage_unique {x : X} (hx : x ∈ NegativePrime X) :
    (⇑f) ⁻¹' {f x} = {x} :=
  DML.Numeric.negative_prime_unique π dim f hf hx.1 hx.2

theorem negative_preimage_iterate {x : X} (hx : x ∈ NegativePrime X)
    (hforward : MapsTo f (NegativePrime X) (NegativePrime X)) (n : ℕ) :
    (⇑f)^[n] ⁻¹' {(⇑f)^[n] x} = {x} := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ',preimage_comp,Function.comp_apply,negative_preimage_unique π dim f hf
      (hforward.iterate n hx),ih]

end DML.Ramification
