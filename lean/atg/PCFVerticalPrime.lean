import VerticalCriticalFibre
import CurveMapCanonical

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function IsLocalRing
open OAI.NumberTheory.Transcendence.MixedTate OAI.NumberTheory.Vojta.Geometry
open DML.ProjectivePlane

variable {K : Type} [Field K] [IsAlgClosed K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)

include dim w hp

omit [AlgebraicGeometry.IsIntegral B] in
theorem vertical_prime_unique_same_fibre {x x' : X}
    (hx : Order.height x = 1) (hx' : Order.height x' = 1)
    (hy : IsClosed {p x}) (he : p x' = p x) : x' = x := by
  classical
  have := IsProjective.isProper ρ
  let y := p x
  let i := pointOfClosedPoint ρ y hy
  have hi : i ≫ ρ = 𝟙 _ := pointOfClosedPoint_comp ..
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  let k : Sp K := closedPoint K
  have hik : i k = y := pointOfClosedPoint_apply ..
  let j := pullback.fst p i
  let C := pullback p i
  have : AlgebraicGeometry.IsIntegral C := inferInstance
  have hd : topologicalKrullDim C = 1 := dim_curve (fibre_smoothn π dim ρ w p hp i)
  have hgen : Order.height (genericPoint C) = 1 := WithBot.coe_eq_coe.mp
    ((Scheme.dim_eq_height (x := genericPoint C) (fun z => genericPoint_specializes z)).symm.trans hd)
  have hG (z : C) (hz : Order.height (j z) = 1) : z = genericPoint C := by
    rw [j.height_of_isClosedImmersion] at hz
    by_contra hn
    have ht : z < genericPoint C := lt_iff_le_not_ge.mpr
      ⟨genericPoint_specializes z,fun h =>
        hn ((show z ⤳ genericPoint C from h).antisymm (genericPoint_specializes z)).eq⟩
    have hh := Order.height_strictMono ht (by rw [hz]; exact ENat.one_lt_top)
    rw [hz,hgen] at hh
    exact (lt_irrefl _) hh
  obtain ⟨a,ha,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := i) x k hik.symm
  obtain ⟨b,hb,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := i) x' k (he.trans hik.symm)
  have e₁ := hG a (ha.symm ▸ hx)
  have e₂ := hG b (hb.symm ▸ hx')
  exact hb.symm.trans ((congrArg j (e₂.trans e₁.symm)).trans ha)

variable [IsProjective π] [CharZero K] [IsDominant p]
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : B ⟶ B) [IsFinite g] (hc : f ≫ p = p ≫ g)

include hf hc

theorem pcf_wandering_horizontal (hpcf : LinePCF g) {x : X} (hx : x ∈ primes f)
    (hi : Function.Injective (fun n : ℕ => (⇑f)^[n] x)) : p x = genericPoint B := by
  have := IsProjective.isProper ρ
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType ρ
  have := LocallyOfFiniteType.jacobsonSpace ρ
  by_contra hn
  have hc' : closure {p x} ≠ (univ : Set B) :=
    fun he => hn ((show IsGenericPoint (p x) univ from he).eq (genericPoint_spec B))
  have hy : IsClosed {p x} := (finite_closed_curve (dim_curve w) isClosed_closure hc').2
    (subset_closure (mem_singleton _))
  have hncrit := vertical_critical_projects π dim ρ w p hp f hf g hc hx hy
  have hsemi : Semiconj (⇑p) (⇑f) (⇑g) := fun z => congrArg (fun h : X ⟶ B => h z) hc
  have hfinite : (range (fun n : ℕ => (⇑g)^[n] (p x))).Finite := by
    apply (hpcf.insert (p x)).subset
    rintro _ ⟨n,rfl⟩
    cases n with
    | zero => exact mem_insert _ _
    | succ n =>
      right
      exact mem_iUnion.mpr ⟨n,⟨p x,hncrit,rfl⟩⟩
  have hclosed (n : ℕ) : IsClosed {(⇑g)^[n] (p x)} := by
    induction n with
    | zero => exact hy
    | succ n ih => rw [iterate_succ_apply']; exact image_closed g ih
  have hIn : Function.Injective (fun n : ℕ => (⇑g)^[n] (p x)) := by
    intro a b hab
    have hab' : p ((⇑f)^[a] x) = p ((⇑f)^[b] x) := by
      rw [hsemi.iterate_right,hsemi.iterate_right]
      exact hab
    have ha : Order.height ((⇑f)^[a] x) = 1 := (height_iterate π f x a).trans hx.1
    have hb : Order.height ((⇑f)^[b] x) = 1 := (height_iterate π f x b).trans hx.1
    have hcl : IsClosed {p ((⇑f)^[a] x)} := by
      rw [hsemi.iterate_right]
      exact hclosed a
    exact hi (vertical_prime_unique_same_fibre π dim ρ w p hp hb ha (hab' ▸ hcl) hab')
  have hs := hfinite.preimage hIn.injOn
  apply (Set.infinite_univ (α := ℕ)).not_finite
  convert hs using 1
  ext n
  simp

end DML.Ramification
