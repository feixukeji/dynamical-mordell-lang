module

public import BirationalImageDegree
public import FlatCurveTarget
public import SingleFibreLength
public import OAI.NumberTheory.Vojta.Geometry.Scheme.Image

/-! The image of a normalized curve inside the base change to the
lower normalization is still birational to the upper normalization.
Over a singleton fibre it carries the full degree. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K]
    {X : Scheme.{0}} {π : X ⟶ Sp K}
variable {x : X} {T B : Scheme.{0}}

theorem CurveModel.image_birat (c : CurveModel π x) (a : T ⟶ X) [IsFinite a]
    (v : c.C ⟶ T) [IsFinite v] (hv : v ≫ a = c.map) :
    Birat v.toImage := by
  have := isIntegral_image v
  have : IsFinite (v.toImage ≫ v.imageι) := by rw [v.toImage_imageι]; infer_instance
  have : IsFinite v.toImage := IsFinite.of_comp v.toImage v.imageι
  have hsub : range (v.imageι ≫ a) ⊆ range (incl x) := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨p,rfl⟩ := v.toImage.surjective z
    rw [← Scheme.Hom.comp_apply,← Category.assoc,v.toImage_imageι,hv,
      CurveModel.map,Scheme.Hom.comp_apply]
    exact mem_range_self _
  obtain ⟨b,hb⟩ := IsClosedImmersion.exists_lift_of_reduced (v.imageι ≫ a) (incl x) hsub
  have eq : v.toImage ≫ b = c.j := by
    apply (cancel_mono (incl x)).mp
    rw [Category.assoc,hb,← Category.assoc,v.toImage_imageι,hv]
  have hbir : Birat (v.toImage ≫ b) := eq.symm ▸ c.birat
  have := hbir.isDominant
  have := IsDominant.of_comp v.toImage b
  exact birat_of_factor v.toImage b hbir

theorem image_singleton_length [IsAlgClosed K]
    [AlgebraicGeometry.IsIntegral B] {q : B ⟶ Sp K} [IsProjective q] (hq : SmoothN q 1)
    {C : Scheme.{0}} [AlgebraicGeometry.IsIntegral C] (v : C ⟶ T) [IsFinite v]
    (hv : Birat v.toImage) (b : T ⟶ B) [IsFinite b]
    (u : C ⟶ B) [IsDominant u] (he : v ≫ b = u)
    (z : C) (hc : IsClosed {u z}) (hs : (⇑u) ⁻¹' {u z} = {z}) :
    localLength (v.imageι ≫ b) (v.toImage z) = (coverDegree u : ℕ∞) := by
  have := isIntegral_image v
  have : IsFinite (v.toImage ≫ v.imageι) := by rw [v.toImage_imageι]; infer_instance
  have : IsFinite v.toImage := IsFinite.of_comp v.toImage v.imageι
  let p := v.imageι ≫ b
  have eq : v.toImage ≫ p = u := by
    unfold p
    rw [← Category.assoc,v.toImage_imageι,he]
  have : IsDominant (v.toImage ≫ p) := by rw [eq]; infer_instance
  have := IsDominant.of_comp v.toImage p
  have : IsFinite p := inferInstanceAs (IsFinite (v.imageι ≫ b))
  have := flat_curve_target hq p
  have e (y) : p (v.toImage y) = u y := by rw [← Scheme.Hom.comp_apply,eq]
  have hp : (⇑p) ⁻¹' {p (v.toImage z)} = {v.toImage z} := by
    ext y
    obtain ⟨w,rfl⟩ := v.toImage.surjective y
    rw [mem_preimage,mem_singleton_iff,mem_singleton_iff,e,e]
    exact ⟨fun h => congrArg v.toImage (show w = z from hs.le h),
      fun h => (e w).symm.trans ((congrArg p h).trans (e z))⟩
  have hh := singleton_length q p (v.toImage z) (by rwa [e]) hp
  have hdeg := birational_image_degree v.toImage hv p
  simp only [eq] at hdeg
  exact hh.trans (congrArg Nat.cast hdeg.symm)

end DML.Ramification
