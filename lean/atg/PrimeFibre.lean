module

public import PrimeDescent
public import PrimeIdealChange

/-! If a lifted prime is étale, the ideal of the corresponding local
fibre on the base is the maximal ideal. -/
@[expose] public noncomputable section
namespace DML.Extension
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open DML.Ramification OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K F : Type} [Field K] [Field F] [CharZero K] [IsAlgClosed K] [IsAlgClosed F]
    {X Y : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] (q : Y ⟶ Sp F)
    (j : Y ⟶ X) (e : Sp F ⟶ Sp K) (sq : IsPullback j q π e)
    (f : X ⟶ X) [IsFinite f] (hf : f ≫ π = π)
    (g : Y ⟶ Y) (hg : g ≫ q = q) (he : g ≫ j = j ≫ f)

include sq hf hg he in
theorem prime_fibre {z : Y} (hz : Order.height z = 1) (hx : Order.height (j z) = 1)
    (het : g.EtaleAt z) : fibreIdeal f (j z) = maximalIdeal (X.Os (j z)) := by
  have := IsProjective.isProper π
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have := IsProjective.isProper q
  have : IsFinite g := MorphismProperty.of_isPullback
    (dynamic_square π q j e sq f hf g hg he) (inferInstance : IsFinite f)
  have h1 : Order.height (g z) = 1 := (height_image q g z).trans hz
  have h2 : Order.height (j (g z)) = 1 := by
    rw [← Scheme.Hom.comp_apply,he,Scheme.Hom.comp_apply,height_image π,hx]
  have hc := geometric_prime_closure π q j e sq _ h2 _ h1 rfl
  have := flat_projection_map π q j e sq
  exact fibre_descends j f g he z (prime_ideal_change π q j e sq _ hc) het

end DML.Extension
