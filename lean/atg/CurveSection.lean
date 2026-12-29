import ExtendProjection
import FibrationBaseFactor

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {B X : Scheme.{0}} [AlgebraicGeometry.IsIntegral B]
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProper p]

include ρ w

set_option backward.isDefEq.respectTransparency false in
theorem extend_curve_section (U : B.Opens) (hU : genericPoint B ∈ U)
    (v : U.toScheme ⟶ X) (hv : v ≫ p = U.ι) :
    ∃ s : B ⟶ X, s ≫ p = 𝟙 _ ∧ U.ι ≫ s = v := by
  have := IsProjective.isProper ρ
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType ρ
  have : Nonempty U.toScheme := ⟨⟨genericPoint B,hU⟩⟩
  have := isIntegral_of_isOpenImmersion U.ι
  have : IsDominant U.ι := Opens.isDominant_ι (U.isOpen.dense ⟨_,hU⟩)
  have : QuasiCompact (v ≫ p) := by rw [hv]; infer_instance
  have : QuasiCompact v := .of_comp v p
  have := isIntegral_image v
  let r := v.imageι ≫ p
  have hr : v.toImage ≫ r = U.ι := by
    dsimp [r]
    rw [← Category.assoc,v.toImage_imageι,hv]
  have : IsProper r := inferInstanceAs (IsProper (v.imageι ≫ p))
  have : IsDominant v.toImage := inferInstance
  have hb : Birat r := Birat.of_dominant_section hr
  have hall (x : B) : x ∈ isoLocus r := by
    have : ValuationRing (B.presheaf.stalk x) := curve_valuation w x
    exact hb.mem_isoLocus_of_valuationRing x
  have : IsIso r := isIso_of_range_subset_isoLocus (IsPullback.of_id_fst (f := r))
    (fun _ _ => hall _)
  refine ⟨inv r ≫ v.imageι,by rw [Category.assoc]; exact IsIso.inv_hom_id r,?_⟩
  rw [← hr,Category.assoc v.toImage r _,← Category.assoc r (inv r),IsIso.hom_inv_id,
    Category.id_comp,v.toImage_imageι]

end DML.Ramification
