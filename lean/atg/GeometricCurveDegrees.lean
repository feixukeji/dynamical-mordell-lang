import GeometricCurveAmpleness
import FlatProjection

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (w : SmoothN π 1) (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)

include w hf

set_option backward.isDefEq.respectTransparency false in
theorem geom_curve_pull_degree (L : X.Line) :
    degree ((geomProj π).lineMap (f.lineMap L)) =
      (coverDegree f : ℤ) * degree ((geomProj π).lineMap L) := by
  let q := geomπ π
  let j := geomProj π
  let g := DML.Extension.baseMap π f hf (geomBase K)
  have sq : IsPullback j q π (geomBase K) := .of_hasPullback ..
  have := IsProjective.isProper π
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have := IsProjective.isProper q
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have w' : SmoothN q 1 := ⟨inferInstance,fun z =>
    (Scheme.Hom.rdim_baseChange sq z).trans (w.rdim _)⟩
  have : IsAffineHom j := MorphismProperty.of_isPullback sq.flip inferInstance
  have hg : g ≫ q = q := DML.Extension.over ..
  have sb : IsPullback j g f j := DML.Extension.square π f hf _
  have he : g ≫ j = j ≫ f := sb.w.symm
  have : IsFinite g := MorphismProperty.of_isPullback sb inferInstance
  have : AlgebraicGeometry.Surjective f := surjective_of_isDominant_of_isClosed_range f
    f.isClosedMap.isClosed_range
  have : AlgebraicGeometry.Surjective g := MorphismProperty.of_isPullback sb inferInstance
  have : Flat f := f.flat_of_smooth_lqf π π (fun z => by rw [w.rdim,w.rdim])
  have : Flat g := MorphismProperty.of_isPullback sb inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian q
  have : LocallyOfFinitePresentation f := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation g := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hdeg : coverDegree g = coverDegree f := by
    rw [← rank_eq_degree g (genericPoint _), Scheme.Hom.finrank_of_isPullback _ _ _ _ sb,rank_eq_degree]
  have heq : g.lineMap (j.lineMap L) = j.lineMap (f.lineMap L) := by
    change (g.lineMap.comp j.lineMap) L = (j.lineMap.comp f.lineMap) L
    rw [← Scheme.Hom.comp_lineMap,← Scheme.Hom.comp_lineMap,he]
  have hh := flat_projection q (dim_curve w') q (dim_curve w') g hg (j.lineMap L)
  rw [heq,hdeg] at hh
  exact hh

omit [AlgebraicGeometry.IsIntegral X] [IsFinite f] [IsDominant f] hf in
theorem geom_curve_ample_degree_pos (L : X.Line) (ha : L.IsAmple) :
    0 < degree ((geomProj π).lineMap L) := by
  let q := geomπ π
  let j := geomProj π
  have sq : IsPullback j q π (geomBase K) := .of_hasPullback ..
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have := IsProjective.isProper q
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have w' : SmoothN q 1 := ⟨inferInstance,fun z =>
    (Scheme.Hom.rdim_baseChange sq z).trans (w.rdim _)⟩
  have : IsAffineHom j := MorphismProperty.of_isPullback sq.flip inferInstance
  obtain ⟨n,hn,ha'⟩ := (ha.pull_affine j).exists_isVeryAmple q
  have h := degree_pos q (dim_curve w') ha'
  rw [DML.Numeric.power_degree q (dim_curve w')] at h
  exact pos_of_mul_pos_right h (Int.natCast_nonneg _)

end DML.Ramification
