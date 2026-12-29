import TwoPlaces
import AffineLayerBoundary
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! The bound concerns points on a smooth model after base change,
so different branches over the same point at infinity are counted
separately. An affine curve always has at least one such point. -/
noncomputable section
namespace DML.Plane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [CharZero K]

def FewPlaces (A : Poly K) : Prop :=
  ∃ (C : Scheme.{0}) (k : C ⟶ Sp (Poly K)), IsClosedImmersion k ∧
    range k = PrimeSpectrum.zeroLocus {A} ∧ AlgebraicGeometry.IsIntegral C ∧
    ∃ (Y : Scheme.{0}) (ρ : Y ⟶ Sp K) (a : C ⟶ Y),
      IsProjective ρ ∧ GeometricallyIntegral ρ ∧ IsOpenImmersion a ∧ IsDominant a ∧
      a ≫ ρ = k ≫ Sp.map (algebraMap K (Poly K)) ∧ topologicalKrullDim Y = 1 ∧
      let D := (geomProj ρ) ⁻¹' (range a)ᶜ
      ∃ (Z : Scheme.{0}) (u : Z ⟶ geom ρ), Resolves (geomπ ρ) D u ∧
        topologicalKrullDim Z = 1 ∧ (⇑u ⁻¹' D).Finite ∧
        1 ≤ (⇑u ⁻¹' D).ncard ∧ (⇑u ⁻¹' D).ncard ≤ 2 ∧
        degree (canonical (u ≫ geomπ ρ)) + ((⇑u ⁻¹' D).ncard : ℤ) ≤ 0

omit [CharZero K] in
theorem affine_boundary_nonempty {C Y : Scheme.{0}} (k : C ⟶ Sp (Poly K))
    [IsClosedImmersion k] (ρ : Y ⟶ Sp K) [IsProjective ρ] (a : C ⟶ Y) [IsOpenImmersion a]
    (he : a ≫ ρ = k ≫ Sp.map (algebraMap K (Poly K))) (hd : topologicalKrullDim Y = 1) :
    ((range a)ᶜ).Nonempty := by
  by_contra hn
  have hsur : Function.Surjective a := fun y => by
    by_contra hh
    exact hn ⟨y,hh⟩
  have : IsIso a := (isIso_iff_isOpenImmersion_and_surjective a).mpr ⟨inferInstance,⟨hsur⟩⟩
  have := IsProjective.isProper ρ
  have ha : IsAffineHom ρ := by
    rw [← IsIso.inv_hom_id_assoc a ρ,he]
    infer_instance
  have : IsFinite ρ := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance,ha⟩
  have hle := ρ.dim_le_of_locallyQuasiFinite
  rw [hd] at hle
  change (1 : WithBot ℕ∞) ≤ topologicalKrullDim (PrimeSpectrum K) at hle
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,ringKrullDim_eq_zero_of_isField
    (Field.toIsField K)] at hle
  exact (by decide : ¬ (1 : WithBot ℕ∞) ≤ 0) hle

theorem SmallBoundary.few {A : Poly K} (h : SmallBoundary A) : FewPlaces A := by
  obtain ⟨C,k,hk,he,hi,Y,ρ,a,hp,hg,ho,ha,hπ,hd,hn⟩ := h
  let D := (geomProj ρ) ⁻¹' (range a)ᶜ
  have sq : IsPullback (geomProj ρ) (geomπ ρ) ρ (geomBase K) := .of_hasPullback ..
  have : AlgebraicGeometry.IsIntegral (geom ρ) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ sq
  have : IsProjective (geomπ ρ) := IsProjective.of_isPullback sq hp
  have := IsProjective.isProper ρ
  have := IsProjective.isProper (geomπ ρ)
  have hc : IsClosed D := a.isOpenMap.isOpen_range.isClosed_compl.preimage (geomProj ρ).continuous
  have hne : D ≠ univ := by
    obtain ⟨p,hp'⟩ := (geomProj ρ).surjective (a (genericPoint C))
    exact fun hh => (show geomProj ρ p ∉ range a from hh.ge (mem_univ p)) ⟨_,hp'.symm⟩
  obtain ⟨Z,u,hu,hd',hfin,hcard,hdeg⟩ :=
    Marked.two_geometric_places (geomπ ρ) hc hne ((Extension.dimension ρ _ _ _ sq).trans hd) hn
  have := hu.proper
  have := hu.birat.surjective
  refine ⟨C,k,hk,he,hi,Y,ρ,a,hp,hg,ho,ha,hπ,hd,Z,u,hu,hd',hfin,?_,hcard,hdeg⟩
  obtain ⟨y,hy⟩ := affine_boundary_nonempty k ρ a hπ hd
  obtain ⟨p,rfl⟩ := (geomProj ρ).surjective y
  obtain ⟨z,rfl⟩ := u.surjective p
  exact (Set.ncard_pos hfin).mpr ⟨z,hy⟩

end DML.Plane
