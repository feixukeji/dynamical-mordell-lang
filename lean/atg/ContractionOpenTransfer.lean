import ContractionVisits

noncomputable section
namespace DML.Extension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Vojta.Geometry

theorem fibre_singleton_of_isoLocus {X Y : Scheme.{0}} (σ : X ⟶ Y) (x : X)
    (hx : σ x ∈ isoLocus σ) : (⇑σ) ⁻¹' {σ x} = {x} := by
  classical
  obtain ⟨U,hU,hxU⟩ := mem_isoLocus.mp hx
  have := hU
  have : IsOpenImmersion (σ ∣_ U) := IsOpenImmersion.of_isIso _
  ext y
  constructor
  · intro hy
    have hy' : σ y = σ x := hy
    have hyU : σ y ∈ U := hy' ▸ hxU
    have hy'': y ∈ σ ⁻¹ᵁ U := by change σ y ∈ U; exact hyU
    have hx'': x ∈ σ ⁻¹ᵁ U := by change σ x ∈ U; exact hxU
    have h : (σ ∣_ U) (⟨y,hy''⟩ : (σ ⁻¹ᵁ U).toScheme) =
        (σ ∣_ U) (⟨x,hx''⟩ : (σ ⁻¹ᵁ U).toScheme) := by
      apply Subtype.ext
      have hyc := morphismRestrict_base_coe σ U (⟨y,hy''⟩ : (σ ⁻¹ᵁ U).toScheme)
      have hxc := morphismRestrict_base_coe σ U (⟨x,hx''⟩ : (σ ⁻¹ᵁ U).toScheme)
      exact hyc.trans (hy'.trans hxc.symm)
    exact mem_singleton_iff.mpr (congrArg Subtype.val ((σ ∣_ U).isEmbedding.injective h))
  · intro hy
    rw [mem_singleton_iff.mp hy]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem contraction_field_dml_open {K : Type} [Field K] {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) [IsQuasiProjective π]
    [GeometricallyIntegral π] (hd : topologicalKrullDim X ≤ 2)
    (σ : X ⟶ Y) [IsProper σ] (hσ : σ ≫ ρ = π)
    (f : X ⟶ X) (g : Y ⟶ Y) (hf : f ≫ π = π) (hg : g ≫ ρ = ρ)
    (he : f ≫ σ = σ ≫ g) (S : Set X) (hS : IsClosed S) (hproper : S ≠ univ)
    (hinv : (⇑f) ⁻¹' S = S) (hiso : ∀ x : X, x ∉ S → σ x ∈ isoLocus σ)
    (hgDML : FieldDML ρ g hg) : FieldDML π f hf := by
  apply contraction_field_dml π ρ hd σ hσ f g hf hg he S hS hproper hinv _ hgDML
  intro F _ b x hx
  apply fibre_singleton_of_isoLocus
  have hh := (isoLocus_baseChange (contractionBase_square π ρ σ hσ b).flip)
  apply hh
  change (pullback.fst ρ b) ((contractionBase π ρ σ hσ b) x) ∈ isoLocus σ
  rw [← Scheme.Hom.comp_apply, contractionBase_fst, Scheme.Hom.comp_apply]
  exact hiso _ hx

end DML.Extension
