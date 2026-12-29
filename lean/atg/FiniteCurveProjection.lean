import UnequalPolarizedVisits
import RationalVertices

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open OAI.NumberTheory.Transcendence.MixedTate OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) [IsProjective π] (dx : topologicalKrullDim X = 1)
    (q : Y ⟶ Sp K) [IsProjective q] (dy : topologicalKrullDim Y = 1)
    (u : X ⟶ Y) (hu : u ≫ q = π)

include dx dy hu

theorem dominant_curve_finite [IsDominant u] : IsFinite u := by
  have := IsProjective.isProper π
  have := IsProjective.isProper q
  have : IsProper (u ≫ q) := by rw [hu]; infer_instance
  have : IsProper u := IsProper.of_comp u q
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType q
  have := LocallyOfFiniteType.jacobsonSpace π
  have := LocallyOfFiniteType.jacobsonSpace q
  have hX (x : X) (hx : x ≠ genericPoint X) : IsClosed {x} := by
    have hn : closure {x} ≠ (univ : Set X) := fun h =>
      hx ((show IsGenericPoint x univ from h).eq (genericPoint_spec X))
    exact (finite_closed_curve dx isClosed_closure hn).2 (subset_closure (mem_singleton x))
  have hY (y : Y) (hy : y ≠ genericPoint Y) : IsClosed {y} := by
    have hn : closure {y} ≠ (univ : Set Y) := fun h =>
      hy ((show IsGenericPoint y univ from h).eq (genericPoint_spec Y))
    exact (finite_closed_curve dy isClosed_closure hn).2 (subset_closure (mem_singleton y))
  have hng : ¬ IsClosed {genericPoint Y} := by
    intro h
    have hh := Scheme.dim_eq_height (x := genericPoint Y) (fun z => genericPoint_specializes z)
    rw [dy,height_zero_of_closed h] at hh
    exact (by decide : (1 : WithBot ℕ∞) ≠ 0) hh
  have : LocallyQuasiFinite u := LocallyQuasiFinite.of_finite_preimage_singleton _ fun y => by
    by_cases hy : y = genericPoint Y
    · refine (finite_singleton (genericPoint X)).subset ?_
      intro x hx
      by_contra hn
      have hx' := hX x hn
      have hh : IsClosed {u x} := by simpa using u.isClosedMap _ hx'
      have hx1 : u x = y := hx
      rw [hx1,hy] at hh
      exact hng hh
    · have hcl := hY y hy
      have hp : (⇑u) ⁻¹' {y} ≠ (univ : Set X) := by
        intro he
        have heq : u (genericPoint X) = y := he.ge (mem_univ _)
        exact hy ((u.genericPoint_map).symm.trans heq |>.symm)
      exact (finite_closed_curve dx (hcl.preimage u.continuous) hp).1
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

end DML.Ramification
