import NegativePrimeOrbit

/-! A singleton generic fibre of a finite flat morphism of surfaces
pulls back the whole closed curve as a set. -/
noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
variable {Y : Scheme.{0}} {f : X ⟶ X}

omit [IsAlgClosed K] [CharZero K] [AlgebraicGeometry.IsIntegral X] in
theorem prime_closure_preimage [Flat f] {x y : X}
    (hy : f x = y) (hs : (⇑f) ⁻¹' {y} = {x}) :
    (⇑f) ⁻¹' closure {y} = closure {x} := by
  ext z
  rw [mem_preimage,← specializes_iff_mem_closure,← specializes_iff_mem_closure]
  constructor
  · intro h
    obtain ⟨w,hw,he⟩ := Flat.generalizingMap f h
    have h₁ : w = x := hs.le he
    exact h₁ ▸ hw
  · intro h
    simpa only [hy] using h.map f.continuous

end DML.Ramification
