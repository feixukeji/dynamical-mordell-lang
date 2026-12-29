module
public import ProjectionFibre
public import HorizontalDegree

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.MixedTate

set_option backward.isDefEq.respectTransparency false in
theorem horizontal_finite_dominant {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {p : space K} {hc : IsClosed {p}} (ρ : Projection hc)
    {D : Scheme.{0}} [AlgebraicGeometry.IsIntegral D]
    (q : D ⟶ Sp K) [IsProjective q] (w : SmoothN q 1)
    (ν : D ⟶ space K) (v : D ⟶ source K) (hv : v ≫ lineBase K = q)
    (h : ∀ x : D, ∀ z : (punctured hc).toScheme, ν x = (punctured hc).ι z → v x = ρ.map z)
    (hp : ν (genericPoint D) ≠ p) (hn : ∀ l : Line K, ν (genericPoint D) ∉ l.carrier) :
    IsFinite v ∧ IsDominant v := by
  classical
  have := w.smooth
  have : SmoothOfRelativeDimension 1 q :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, w.rdim⟩
  have : IsProjective (lineBase K) := inferInstanceAs
    (IsProjective (ProjectiveLine.π (Sp K)))
  have := IsProjective.isProper q
  have : IsProper (v ≫ lineBase K) := by rw [hv]; infer_instance
  have : IsProper v := IsProper.of_comp v (lineBase K)
  have := QuasiCompact.compactSpace_of_compactSpace q
  obtain ⟨x, _, hx⟩ := isClosed_univ.exists_closed_singleton
    (Set.univ_nonempty : (Set.univ : Set D).Nonempty)
  have hy : IsClosed {v x} := by simpa using v.isClosedMap _ hx
  obtain ⟨l, _, hl⟩ := projection_fibre ρ (v x) hy
  let z : (punctured hc).toScheme := ⟨ν (genericPoint D), hp⟩
  have hz : v (genericPoint D) = ρ.map z := h _ z rfl
  have nc : ∃ a b : D, v a ≠ v b := by
    by_contra! hh
    have hm : z ∈ (⇑ρ.map) ⁻¹' {v x} := by
      change ρ.map z = v x
      rw [← hz, hh]
    rw [hl] at hm
    exact hn l hm
  have : IsFinite v := Lang.curve_finMap q v nc
  have := Line.integral_source K
  have := LocallyOfFiniteType.jacobsonSpace (lineBase K)
  have := QuasiCompact.compactSpace_of_compactSpace (lineBase K)
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (lineBase K)
  have : IsDominant v := by
    by_contra hnd
    have hr : Set.range (⇑v) ≠ Set.univ := by
      intro hr
      apply hnd
      exact ⟨by change Dense (Set.range (⇑v)); rw [hr]; exact dense_univ⟩
    have hc' := (finite_closed_curve (Line.source_dim K) v.isClosedMap.isClosed_range hr).2
    have he : ∀ a : D, v a = v (genericPoint D) := by
      intro a
      exact ((genericPoint_specializes a).map v.continuous).mem_closed
        (hc' (Set.mem_range_self _)) (Set.mem_singleton _)
    obtain ⟨a,b,hab⟩ := nc
    exact hab ((he a).trans (he b).symm)
  exact ⟨inferInstance, inferInstance⟩

end DML.ProjectivePlane
