module

public import PrimeGerm

/-! Every prime of the local ring is the ideal of a generization.
This lets us detect the support of a prime factor using the set of
points of the plane, including nonclosed points. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {p : space K}

omit [IsAlgClosed K] [CharZero K] in
theorem prime_support (I : Ideal ((space K).Os p)) [I.IsPrime] :
    ∃ x : space K, ∃ hx : p ∈ closure {x}, I = P x p hx := by
  obtain ⟨x,h,hx⟩ := (space K).exists_generizationOs_prime I
  let g := (space K).generizationOs h
  let _ := g.toAlgebra
  have : IsLocalization.AtPrime ((space K).Os x) I := hx
  refine ⟨x,specializes_iff_mem_closure.mp h,?_⟩
  exact (IsLocalization.AtPrime.under_maximalIdeal ((space K).Os x) I
    (inferInstance : IsLocalRing ((space K).Os x))).symm

end DML.ProjectivePlane
