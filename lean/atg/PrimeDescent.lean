module

public import CriticalProjection
public import GeometricPrime

/-! Descend a wandering critical prime which avoids exceptional points.
Irreducibility after base change distinguishes all its successive images. -/
@[expose] public noncomputable section
namespace DML.Extension
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Ramification

variable {K F : Type} [Field K] [Field F] {X Y : Scheme.{0}}

def AvoidingPrime (f : X ⟶ X) : Prop :=
  ∃ x ∈ primes f, Function.Injective (fun n : ℕ => (⇑f)^[n] x) ∧
    Disjoint (closure {x}) (exceptionalPoints f)

variable [CharZero K] [IsAlgClosed K] (π : X ⟶ Sp K) [IsProjective π]
    (q : Y ⟶ Sp F) (j : Y ⟶ X) (e : Sp F ⟶ Sp K)
    (sq : IsPullback j q π e)
    (f : X ⟶ X) [IsFinite f] (hf : f ≫ π = π)
    (g : Y ⟶ Y) (hg : g ≫ q = q) (he : g ≫ j = j ≫ f)

include sq hf hg he in
theorem images_distinct {z : Y} (hz : Order.height z = 1)
    (hx : Order.height (j z) = 1)
    (hi : Function.Injective (fun n : ℕ => (⇑g)^[n] z)) :
    Function.Injective (fun n : ℕ => (⇑f)^[n] (j z)) := by
  have := IsProjective.isProper π
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have := IsProjective.isProper q
  have : IsFinite g := MorphismProperty.of_isPullback
    (dynamic_square π q j e sq f hf g hg he) (inferInstance : IsFinite f)
  have h (n) := geometric_prime_closure π q j e sq _ ((height_iterate π f (j z) n).trans hx)
    _ ((height_iterate q g z n).trans hz) (over_iterate j f g he n z)
  intro m n eq
  apply hi
  apply prime_eq_of_mem ((height_iterate q g z n).trans hz) ((height_iterate q g z m).trans hz)
  change (⇑f)^[m] (j z) = (⇑f)^[n] (j z) at eq
  rw [h n,← eq,← h m]
  exact subset_closure rfl

include sq hf hg he in
theorem avoiding_down [AlgebraicGeometry.IsIntegral X] [Smooth π] [IsDominant f]
    (dim : topologicalKrullDim X = 2) (h : AvoidingPrime g) : AvoidingPrime f := by
  obtain ⟨z,hz,hi,hd⟩ := h
  have hx := prime_projects π q j e sq dim f hf g hg he hz
  have hcl := geometric_prime_closure π q j e sq _ hx.1 z hz.1 rfl
  exact ⟨j z,hx,images_distinct π q j e sq f hf g hg he hz.1 hx.1 hi,
    disjoint_down π q j e sq f g he hcl hd⟩

end DML.Extension
