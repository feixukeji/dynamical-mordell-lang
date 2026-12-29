module

public import LogLine
public import OAI.NumberTheory.Vojta.Geometry.Birational.ResolutionCriteria

/-! The curve alternative in §12.3, over the field of definition.
Denseness of rational sections ensures the function field has no
new algebraic constants, even when the base field is not closed. -/
@[expose] public noncomputable section
namespace DML.LogCurve
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry

variable {k : Type} [Field k] {X Y : Scheme.{0}}

theorem dense_forward {π : X ⟶ Sp k} (h : DenseSections π)
    (j : X ⟶ Y) [IsDominant j] {ρ : Y ⟶ Sp k} (he : j ≫ ρ = π) : DenseSections ρ := by
  apply (j.denseRange.dense_image j.continuous h).mono
  rintro _ ⟨x,⟨s,hs,⟨z,rfl⟩⟩,rfl⟩
  exact ⟨s ≫ j,by rw [Category.assoc,he,hs],z,rfl⟩

theorem dense_open {π : X ⟶ Sp k} (h : DenseSections π)
    (j : Y ⟶ X) [IsOpenImmersion j] : DenseSections (j ≫ π) := by
  apply (h.preimage j.isOpenMap).mono
  rintro y ⟨s,hs,⟨z,hz⟩⟩
  have sub : range s ⊆ range j := by
    rintro _ ⟨w,rfl⟩
    rw [Subsingleton.elim w z,hz]
    exact mem_range_self _
  let t := IsOpenImmersion.lift j s sub
  have ht : t ≫ j = s := IsOpenImmersion.lift_fac ..
  exact ⟨t,by rw [← Category.assoc,ht,hs],z,j.isEmbedding.injective
    (by rw [← Scheme.Hom.comp_apply,ht,hz])⟩

theorem dense_birat {π : X ⟶ Sp k} (h : DenseSections π)
    {f : Y ⟶ X} (hf : Birat f) : DenseSections (f ≫ π) := by
  obtain ⟨W,j,_,_,_,_⟩ := hf
  exact dense_forward (dense_open h (j ≫ f)) j (Category.assoc ..).symm

theorem dependence [CharZero k] [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp k) [IsProjective π] (hd : topologicalKrullDim X = 1)
    (h : DenseSections π) {D : Set X} (sn : SNC π D) (hne : D ≠ univ)
    (hn : ¬ Big (logCanonical π D))
    {ι : Type} [Fintype ι] [Nonempty ι] (u : ι → X.Fn) (hu : ∀ i, u i ≠ 0)
    (reg : ∀ i x, x ∉ D → u i ∈ X.fnLocal x ∧ (u i)⁻¹ ∈ X.fnLocal x)
    (a : ι → k) (ha : ∀ i, a i ≠ 0) (rel : ∑ i, π.spFn (a i) * u i = 0) :
    ∃ i j, i ≠ j ∧ ∃ r : k, u i = π.spFn r * u j := by
  let := π.spFn.toAlgebra
  have := IsProjective.isProper π
  have := sn.smooth
  have sm : SmoothN π 1 := ⟨sn.smooth,fun x => by exact_mod_cast (π.rdim_eq_dim x).trans hd⟩
  obtain ⟨d,ker,hd'⟩ := curve_derivation sm
  have hb : X.atGen (boundarySection D) ≠ 0 := by
    obtain ⟨y,hy⟩ := Set.nonempty_compl.mpr hne
    exact ((cuts_boundary sn.nc.isCartier).reg y).atGen_ne_zero
      ((isUnit_boundarySection sn.isClosed sn.nc.isCartier).mpr hy)
  obtain ⟨t,ht,hline⟩ := regular_family π h hd _ hn (fun i => slope d (u i)) _ hb
    (fun i => regular_slope sn d hd' _ (hu i) (reg i))
  exact constant_ratio d (fun x hx => regular_of_dense π h x (ker x hx))
    t ht u hu hline a ha (by simp only [Algebra.smul_def]; exact rel)

end DML.LogCurve
