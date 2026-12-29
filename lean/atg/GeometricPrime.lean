module

public import InvariantProjection

/-! The reduced geometric prime over a curve is unique under extension of algebraically closed fields. -/
@[expose] public noncomputable section
namespace DML.Extension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Order TopologicalSpace
open OAI.NumberTheory.Vojta.Geometry DML.Ramification

variable {K L : Type} [Field K] [Field L] [CharZero K] [IsAlgClosed K]
    {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) (q : Y ⟶ Sp L) (j : Y ⟶ X) (e : Sp L ⟶ Sp K)
    (sq : IsPullback j q π e) [IsProjective π]

include sq in
theorem geometric_prime_exists (x : X) (hx : Order.height x = 1) :
    ∃ y : Y, Order.height y = 1 ∧ j y = x ∧ closure {y} = (⇑j) ⁻¹' closure {x} := by
  let a := incl x
  let W := pullback a j
  let r : W ⟶ locus x := pullback.fst _ _
  let i : W ⟶ Y := pullback.snd _ _
  have sub : IsPullback r i a j := .of_hasPullback ..
  have p : IsPullback r (i ≫ q) (a ≫ π) e := sub.paste_vert sq
  have : IsClosedImmersion i := MorphismProperty.of_isPullback sub
    (inferInstance : IsClosedImmersion a)
  have := IsProjective.of_isClosedImmersion a
  have := IsProjective.comp a π
  have := IsProjective.isProper (a ≫ π)
  have := geom_integral_of_closed (a ≫ π)
  have : AlgebraicGeometry.IsIntegral W :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ p
  have hdim := (Extension.dimension (a ≫ π) e r (i ≫ q) p).trans (locus_dim x hx)
  let y := i (genericPoint W)
  have hy : Order.height y = 1 := by
    unfold y
    rw [i.height_of_isClosedImmersion]
    have h := Scheme.dim_eq_height (x := genericPoint W) (fun z => genericPoint_specializes z)
    exact WithBot.coe_eq_coe.mp (h.symm.trans hdim)
  have hyx : j y = x := by
    have : AlgebraicGeometry.Surjective e :=
      ⟨Function.surjective_to_subsingleton _⟩
    have : AlgebraicGeometry.Surjective r := MorphismProperty.of_isPullback p.flip inferInstance
    have : IsDominant r := ⟨r.surjective.denseRange⟩
    have h := congrArg (fun m : W ⟶ X => m (genericPoint W)) sub.w
    change a (r (genericPoint W)) = j y at h
    rw [r.genericPoint_map] at h
    exact h.symm.trans (locus_generic x)
  have hcl : closure {y} = range (⇑i) := by
    have h := (genericPoint_spec W).image i.continuous
    rw [image_univ, i.isClosedMap.isClosed_range.closure_eq] at h
    exact h
  refine ⟨y, hy, hyx, hcl.trans ?_⟩
  rw [range_fst_of_isPullback sub.flip, locus_range]

include sq in
theorem geometric_prime_closure (x : X) (hx : Order.height x = 1)
    (y : Y) (hy : Order.height y = 1) (hyx : j y = x) :
    closure {y} = (⇑j) ⁻¹' closure {x} := by
  obtain ⟨z, hz, hzx, hcl⟩ := geometric_prime_exists π q j e sq x hx
  have hle : y ≤ z := specializes_iff_mem_closure.mpr (by
    rw [hcl]
    change j y ∈ closure {x}
    rw [hyx]
    exact subset_closure (mem_singleton x))
  have heq : y = z := by
    by_contra hn
    have hlt : y < z := lt_iff_le_not_ge.mpr
      ⟨hle, fun h => hn ((show y ⤳ z from h).antisymm (show z ⤳ y from hle)).eq⟩
    have hh := Order.height_strictMono hlt (show Order.height y < ⊤ by rw [hy]; simp)
    rw [hy, hz] at hh
    exact (lt_irrefl _ hh)
  rwa [heq]

end DML.Extension
