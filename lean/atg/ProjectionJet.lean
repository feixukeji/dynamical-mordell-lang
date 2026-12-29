module
public import PointDegree
public import HorizontalDegree

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification

theorem pullback_not_square {X Y : Scheme.{0}} (r : X ⟶ Y) (σ : Y ⟶ X)
    (he : σ ≫ r = 𝟙 _) (y : Y) (_L : Y.Line) (s : Y.Raw)
    (hs : s y ∉ maximalIdeal (Y.Os y)^2) :
    r.rawMap s (σ y) ∉ maximalIdeal (X.Os (σ y))^2 := by
  intro hh
  apply hs
  have hm := Ideal.mem_map_of_mem (σ.mapOs y) hh
  rw [Ideal.map_pow] at hm
  have hm' := Ideal.pow_right_mono (map_maximalIdeal_le (σ.mapOs y)) 2 hm
  rw [← Scheme.Hom.rawMap_apply] at hm'
  rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, he, Scheme.Hom.id_rawMap] at hm'
  exact hm'

theorem line_section_simple_at {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (y : source K) (hy : IsClosed {y}) :
    ∃ (L : (source K).Line) (s : (source K).Raw), L.Reg s ∧
      s y ∈ maximalIdeal ((source K).Os y) ∧
      s y ∉ maximalIdeal ((source K).Os y)^2 := by
  have := Line.integral_source K
  have : IsProjective (lineBase K) := inferInstanceAs
    (IsProjective (ProjectiveLine.π (Sp K)))
  obtain ⟨L,s,hs,_,_,_,he⟩ := DML.Ramification.degree_one_at (Line.source_smooth K) hy
  have hmem : s y ∈ maximalIdeal ((source K).Os y) := by
    rw [← he]
    exact Ideal.subset_span (Set.mem_singleton _)
  refine ⟨L,s,hs,hmem,?_⟩
  intro hh
  have := (Line.source_smooth K).smooth
  have := (lineBase K).isRegularLocalRing y
  have := (lineBase K).isDomain_os y
  have hdim := (lineBase K).rdim_eq y
  rw [(Line.source_smooth K).rdim, height_zero_of_closed hy, zero_add,
    Scheme.coheight_of_regular] at hdim
  have := dvr_of_embedding_dim ((source K).Os y)
    (Nat.cast_injective (R := ℕ∞) hdim.symm)
  have hle : maximalIdeal ((source K).Os y) ≤ maximalIdeal ((source K).Os y)^2 := by
    rw [← he] at hh ⊢
    exact Ideal.span_singleton_le_iff_mem _ |>.mpr hh
  have hh' := Order.coheight_anti hle
  rw [← Module.length_quotient, ← Module.length_quotient] at hh'
  have h1 := IsDiscreteValuationRing.length_quotient_pow_maximalIdeal ((source K).Os y) 1
  rw [pow_one, Nat.cast_one] at h1
  rw [IsDiscreteValuationRing.length_quotient_pow_maximalIdeal, h1] at hh'
  exact (by decide : ¬ (2 : ℕ∞) ≤ 1) hh'

end DML.ProjectivePlane
