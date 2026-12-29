import CurveSection
import ProperSections

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {B X : Scheme.{0}} [AlgebraicGeometry.IsIntegral B]
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProper p]

include ρ w

set_option backward.isDefEq.respectTransparency false in
theorem generic_curve_section (u : Sp B.Fn ⟶ X)
    (hu : u ≫ p = B.fromSpecStalk (genericPoint B)) :
    ∃ s : B ⟶ X, s ≫ p = 𝟙 _ ∧ B.fromSpecStalk (genericPoint B) ≫ s = u := by
  let η : Sp B.Fn ⟶ B := B.fromSpecStalk (genericPoint B)
  have hi : IsGenericInclusion η := ⟨Iso.refl _,Category.id_comp _⟩
  have := hi.isDominant
  have := hi.isPreimmersion
  have := IsProjective.isProper ρ
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType ρ
  have : QuasiCompact u := ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩
  have := isIntegral_image u
  let r := u.imageι ≫ p
  have : IsProper r := inferInstanceAs (IsProper (u.imageι ≫ p))
  have : LocallyOfFinitePresentation r :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have he : u.toImage ≫ r = η := by unfold r; rw [← Category.assoc,u.toImage_imageι]; exact hu
  have pb : IsPullback η (𝟙 _) (𝟙 _) η := .of_id_snd
  obtain ⟨U,_,_,a,b,ha,hab,hb⟩ := Lang.spreadHom hi pb r (𝟙 _) u.toImage
    (by rw [he,Category.comp_id]) (U₀ := ⊤) trivial
  have hdom : IsDominant (a ≫ b) := by rw [hab]; infer_instance
  have := IsDominant.of_comp a b
  have hout : IsDominant (a ≫ (𝟙 B ⁻¹ᵁ U).ι) := by rw [ha]; infer_instance
  have := IsDominant.of_comp a (𝟙 B ⁻¹ᵁ U).ι
  have bir : Birat r := Birat.of_dominant_section (hb.trans (Category.comp_id _))
  have hr : IsIso r := isIso_of_range_subset_isoLocus .of_id_fst (by
    intro x _
    have : ValuationRing (B.presheaf.stalk x) := curve_valuation w x
    exact bir.mem_isoLocus_of_valuationRing x)
  refine ⟨inv r ≫ u.imageι, ?_, ?_⟩
  · rw [Category.assoc]
    exact IsIso.inv_hom_id r
  · change η ≫ inv r ≫ u.imageι = u
    rw [← he,Category.assoc,IsIso.hom_inv_id_assoc,u.toImage_imageι]

end DML.Ramification
