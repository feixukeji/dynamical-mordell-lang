module

public import PrimeFibre
public import PrimeRamification

/-! A chosen wandering critical curve remains critical and avoids all
exceptional points after an arbitrary extension of algebraically closed fields. -/
@[expose] public noncomputable section
namespace DML.Extension
open AlgebraicGeometry CategoryTheory Set
open DML.Ramification OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K F : Type} [Field K] [Field F] [CharZero K] [IsAlgClosed K] [IsAlgClosed F]
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (q : Y ⟶ Sp F) (j : Y ⟶ X) (e : Sp F ⟶ Sp K) (sq : IsPullback j q π e)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : Y ⟶ Y) (hg : g ≫ q = q) (he : g ≫ j = j ≫ f)

include dim sq hf hg he

theorem prime_ascends {z : Y} (hz : Order.height z = 1) (hx : j z ∈ primes f) :
    z ∈ primes g := by
  exact ⟨hz,fun het => map_maximalIdeal_ne_of_not_etale π dim f hf _ hx.2
    (prime_fibre π q j e sq f hf g hg he hz hx.1 het)⟩

theorem avoiding_up {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d)) (h : AvoidingPrime f) : AvoidingPrime g := by
  obtain ⟨x,hx,hi,hdis⟩ := h
  obtain ⟨z,hz,heq,hcl⟩ := geometric_prime_exists π q j e sq x hx.1
  refine ⟨z,prime_ascends π dim q j e sq f hf g hg he hz (by rwa [heq]),?_,?_⟩
  · intro m n hmn
    apply hi
    have hc := congrArg j hmn
    change j ((⇑g)^[m] z) = j ((⇑g)^[n] z) at hc
    rwa [over_iterate j f g he,over_iterate j f g he,heq] at hc
  · rw [hcl,exceptional_change π q j e sq f hf g hg he dim ha hd hp x hx.1]
    exact Set.disjoint_left.mpr fun _ h₁ h₂ => Set.disjoint_left.mp hdis h₁ h₂

end DML.Extension
