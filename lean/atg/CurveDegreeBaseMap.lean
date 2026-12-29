import UnequalDegreeProductRational

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification

theorem curve_baseMap_dominant {K L : Type} [Field K] [Field L]
    {X : Scheme.{0}} (π : X ⟶ Sp K) (f : X ⟶ X)
    [IsFinite f] [IsDominant f] (hf : f ≫ π = π) (a : Sp L ⟶ Sp K) :
    IsDominant (DML.Extension.baseMap π f hf a) := by
  have hs : AlgebraicGeometry.Surjective f := surjective_of_isDominant_of_isClosed_range f
    f.isClosedMap.isClosed_range
  have hs' : AlgebraicGeometry.Surjective (DML.Extension.baseMap π f hf a) :=
    MorphismProperty.of_isPullback (DML.Extension.square π f hf a) hs
  exact ⟨hs'.surj.denseRange⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem curve_degree_baseMap {K L : Type} [Field K] [Field L]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π] (w : SmoothN π 1)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (a : Sp L ⟶ Sp K) :
    letI : AlgebraicGeometry.IsIntegral (pullback π a : Scheme) :=
      GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd π a)
    letI : IsDominant (DML.Extension.baseMap π f hf a) := curve_baseMap_dominant π f hf a
    coverDegree (DML.Extension.baseMap π f hf a) = coverDegree f := by
  let q := pullback.snd π a
  let j := pullback.fst π a
  let g := DML.Extension.baseMap π f hf a
  have sq : IsPullback j q π a := .of_hasPullback ..
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have sb : IsPullback j g f j := DML.Extension.square π f hf a
  have : IsFinite g := MorphismProperty.of_isPullback sb inferInstance
  have : AlgebraicGeometry.Surjective f := surjective_of_isDominant_of_isClosed_range f
    f.isClosedMap.isClosed_range
  have : AlgebraicGeometry.Surjective g := MorphismProperty.of_isPullback sb inferInstance
  have : IsDominant g := ⟨(inferInstance : AlgebraicGeometry.Surjective g).surj.denseRange⟩
  have : Flat f := flat_curve_target w f
  have : Flat g := MorphismProperty.of_isPullback sb inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian q
  have : LocallyOfFinitePresentation f := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation g := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  change coverDegree g = _
  rw [← rank_eq_degree g (genericPoint _), Scheme.Hom.finrank_of_isPullback _ _ _ _ sb,
    rank_eq_degree]

end DML.Product
