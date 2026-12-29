import FiniteCurveProjection
import CurveTuple

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open OAI.NumberTheory.Transcendence.MixedTate OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
theorem dominant_map_from_curve_finite {K : Type} [Field K] {C Z : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral C] [AlgebraicGeometry.IsIntegral Z] [Nontrivial Z]
    (q : C ⟶ Sp K) [IsProjective q] (hC : topologicalKrullDim C = 1)
    (ρ : Z ⟶ Sp K) [IsProjective ρ] (u : C ⟶ Z) [IsDominant u] (hu : u ≫ ρ = q) :
    IsFinite u := by
  have := IsProjective.isProper q
  have := IsProjective.isProper ρ
  have : IsProper (u ≫ ρ) := hu.symm ▸ inferInstance
  have : IsProper u := IsProper.of_comp u ρ
  have := LocallyOfFiniteType.jacobsonSpace q
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType q
  have hcl (x : C) (hx : x ≠ genericPoint C) : IsClosed {x} := by
    have hn : closure {x} ≠ (univ : Set C) := fun h =>
      hx ((show IsGenericPoint x univ from h).eq (genericPoint_spec C))
    exact (finite_closed_curve hC isClosed_closure hn).2 (subset_closure rfl)
  have : LocallyQuasiFinite u := LocallyQuasiFinite.of_finite_preimage_singleton _ fun y => by
    by_cases hy : IsClosed {y}
    · have hne : (⇑u) ⁻¹' {y} ≠ (univ : Set C) := by
        intro h
        have e : Set.range (⇑u) ⊆ {y} := by
          rintro _ ⟨x,rfl⟩
          exact h.ge (mem_univ _)
        have h' := closure_mono e
        rw [u.denseRange.closure_range,hy.closure_eq] at h'
        obtain ⟨a,b,hab⟩ := exists_pair_ne Z
        exact hab ((show a = y from h' (mem_univ _)).trans
          (show b = y from h' (mem_univ _)).symm)
      exact (finite_closed_curve hC (hy.preimage u.continuous) hne).1
    · refine (finite_singleton (genericPoint C)).subset ?_
      intro x hx
      by_contra! hn
      have hh := u.isClosedMap {x} (hcl x hn)
      rw [image_singleton,show u x = y from hx] at hh
      exact hy hh
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

end DML.Ramification
