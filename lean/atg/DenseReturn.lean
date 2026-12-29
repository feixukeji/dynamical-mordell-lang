module

public import SurfaceStatement

/-! On a surface every bad orbit meets every dense open. This persists
after projection along an arbitrary field extension, even when new
components appear. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function TopologicalSpace

variable {X : Scheme.{0}}

theorem bad_meets_dense [AlgebraicGeometry.IsNoetherian X]
    (hd : topologicalKrullDim X ≤ 2) (f : X ⟶ X)
    {x : X} {Y : Set X} (hy : IsClosed Y) (bad : ¬ Visits f x Y)
    (U : X.Opens) (hu : Dense (U : Set X)) :
    ∃ n : ℕ, (⇑f)^[n] x ∈ U := by
  obtain ⟨k,m,_,Z,_,h⟩ := obstruction_of_bad f.continuous hy bad
  obtain ⟨w,hw,hz⟩ := meets_component (surface_component hd h.dimension.2) hu
  by_contra! hn
  have sub : (Z : Set X) ⊆ (U : Set X)ᶜ := by
    rw [h.support]
    apply hull_subset U.isOpen.isClosed_compl
    intro n
    rw [ap_apply]
    exact hn _
  exact sub hz hw

variable {K L : Type} [Field K] [Field L]
    (π : X ⟶ Sp K) [LocallyOfFiniteType π] [QuasiCompact π]
    (hd : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π)

include hd in
theorem bad_projection (e : Sp L ⟶ Sp K)
    (x : (pullback π e : Scheme.{0})) (Y : Set (pullback π e : Scheme.{0}))
    (hy : IsClosed Y) (bad : ¬ Visits (Extension.baseMap π f hf e) x Y)
    (U : X.Opens) (hu : Dense (U : Set X)) :
    ∃ n : ℕ, (⇑f)^[n] (pullback.fst π e x) ∈ U := by
  let j := pullback.fst π e
  let q := pullback.snd π e
  let g := Extension.baseMap π f hf e
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType q
  have dim := (Extension.dimension π e j q (.of_hasPullback ..)).le.trans hd
  have sc : Semiconj j g f := fun y => by
    rw [← Scheme.Hom.comp_apply,← (Extension.square π f hf e).w,Scheme.Hom.comp_apply]
  obtain ⟨n,hn⟩ := bad_meets_dense dim g hy bad (j ⁻¹ᵁ U) (hu.preimage j.isOpenMap)
  exact ⟨n,by rw [← sc.iterate_right]; exact hn⟩

include hd in
theorem nondominant_field_dml [IrreducibleSpace X] (h : ¬ IsDominant f) :
    FieldDML π f hf := by
  apply FieldDML.of_extension
  intro L _ e x Y hy
  by_contra hb
  let U : X.Opens := ⟨(closure (range f))ᶜ,isClosed_closure.isOpen_compl⟩
  have hne : (U : Set X).Nonempty := Set.nonempty_compl.mpr
    (fun ht => h ⟨denseRange_iff_closure_range.mpr ht⟩)
  let g := Extension.baseMap π f hf e
  have bad : ¬ Visits g (g x) Y := fun ht => hb (Visits.of_shift 1 ht)
  obtain ⟨n,hn⟩ := bad_projection π hd f hf e _ _ hy bad U (U.isOpen.dense hne)
  have he : pullback.fst π e (g x) = f (pullback.fst π e x) := by
    rw [← Scheme.Hom.comp_apply,← (Extension.square π f hf e).w,Scheme.Hom.comp_apply]
  rw [he,← iterate_succ_apply,iterate_succ_apply'] at hn
  exact hn (subset_closure (mem_range_self _))

end DML
