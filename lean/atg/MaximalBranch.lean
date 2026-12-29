module

public import AttractionChange
public import AttractionMultiplicity

/-! Geometric transfer of the refined critical-curve condition. -/
@[expose] public noncomputable section
namespace DML.Extension
open AlgebraicGeometry CategoryTheory Set Function
open Ramification OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K F : Type} [Field K] [Field F] {X Y : Scheme.{0}}

def AvoidsMaximal (f : X ⟶ X) (d : ℕ) : Prop :=
  ∃ x ∈ primes f, Function.Injective (fun k : ℕ => (⇑f)^[k] x) ∧
    Disjoint (closure {x}) (maximalCycles f d)

theorem AvoidingPrime.avoidsMaximal {f : X ⟶ X} (h : AvoidingPrime f) (d : ℕ) :
    AvoidsMaximal f d := by
  obtain ⟨x,hx,hi,he⟩ := h
  exact ⟨x,hx,hi,he.mono_right (maximal_subset f d)⟩

variable [CharZero K] [IsAlgClosed K] [IsAlgClosed F] [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (q : Y ⟶ Sp F) (j : Y ⟶ X) (e : Sp F ⟶ Sp K) (sq : IsPullback j q π e)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : Y ⟶ Y) (hg : g ≫ q = q) (he : g ≫ j = j ≫ f) {d : ℕ}

include dim sq hf hg he

theorem maximal_branch_down (h : AvoidsMaximal g d) : AvoidsMaximal f d := by
  obtain ⟨z,hz,hi,hd⟩ := h
  have hx := prime_projects π q j e sq dim f hf g hg he hz
  have hcl := geometric_prime_closure π q j e sq _ hx.1 z hz.1 rfl
  refine ⟨j z,hx,images_distinct π q j e sq f hf g hg he hz.1 hx.1 hi,Set.disjoint_left.mpr ?_⟩
  intro w hw ht
  obtain ⟨v,hv,_⟩ := Scheme.exists_preimage_of_isPullback sq w
    (Classical.ofNonempty : Sp F) (Subsingleton.elim ..)
  subst w
  exact Set.disjoint_left.mp hd (hcl.ge hw) (maximal_up π q j e sq f g he ht)

theorem maximal_branch_up {H : X.Line} (ha : H.IsAmple) (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d)) (h : AvoidsMaximal f d) : AvoidsMaximal g d := by
  obtain ⟨x,hx,hi,hdis⟩ := h
  obtain ⟨z,hz,heq,hcl⟩ := geometric_prime_exists π q j e sq x hx.1
  refine ⟨z,prime_ascends π dim q j e sq f hf g hg he hz (by rwa [heq]),?_,?_⟩
  · intro m n hmn
    apply hi
    have hc := congrArg j hmn
    change j ((⇑g)^[m] z) = j ((⇑g)^[n] z) at hc
    rwa [over_iterate j f g he,over_iterate j f g he,heq] at hc
  · rw [hcl]
    exact Set.disjoint_left.mpr fun _ hw ht => Set.disjoint_left.mp hdis hw
      (maximal_down π q j e sq f g he dim hf hg ha hd hp x hx.1 ht)

end DML.Extension
