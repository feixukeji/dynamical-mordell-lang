import P1ProductFieldChange
import ProductGeometricIntegral

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification DML.Product

theorem productMap_finite_dominant {K : Type} [Field K] {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K)
    (u : X ⟶ X) (v : Y ⟶ Y)
    [IsFinite u] [IsFinite v] [IsDominant u] [IsDominant v]
    (hu : u ≫ π = π) (hv : v ≫ ρ = ρ) :
    IsFinite (productMap π ρ u v hu hv) ∧ IsDominant (productMap π ρ u v hu hv) := by
  have su : AlgebraicGeometry.Surjective u :=
    surjective_of_isDominant_of_isClosed_range u u.isClosedMap.isClosed_range
  have sv : AlgebraicGeometry.Surjective v :=
    surjective_of_isDominant_of_isClosed_range v v.isClosedMap.isClosed_range
  have fu : IsFinite (leftMap π ρ u hu) := MorphismProperty.of_isPullback
    (left_square π ρ u hu).flip inferInstance
  have fv : IsFinite (rightMap π ρ v hv) := MorphismProperty.of_isPullback
    (right_square π ρ v hv).flip inferInstance
  have su' : AlgebraicGeometry.Surjective (leftMap π ρ u hu) :=
    MorphismProperty.of_isPullback (left_square π ρ u hu).flip su
  have sv' : AlgebraicGeometry.Surjective (rightMap π ρ v hv) :=
    MorphismProperty.of_isPullback (right_square π ρ v hv).flip sv
  have : IsFinite (leftMap π ρ u hu) := fu
  have : IsFinite (rightMap π ρ v hv) := fv
  have : AlgebraicGeometry.Surjective (leftMap π ρ u hu) := su'
  have : AlgebraicGeometry.Surjective (rightMap π ρ v hv) := sv'
  have hs : AlgebraicGeometry.Surjective (productMap π ρ u v hu hv) :=
    inferInstanceAs (AlgebraicGeometry.Surjective (leftMap π ρ u hu ≫ rightMap π ρ v hv))
  exact ⟨inferInstanceAs (IsFinite (leftMap π ρ u hu ≫ rightMap π ρ v hv)), ⟨hs.surj.denseRange⟩⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
theorem p1_product_base_change_degree {K L : Type} [Field K] [Field L]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (w : SmoothN π 1) (a : Sp L ⟶ Sp K)
    (u : X ⟶ X) [IsFinite u] [IsDominant u]
    (v : source K ⟶ source K) [IsFinite v] [IsDominant v]
    (hu : u ≫ π = π) (hv : v ≫ lineBase K = lineBase K) :
    letI : AlgebraicGeometry.IsIntegral X := inferInstance
    letI : AlgebraicGeometry.IsIntegral (source K) := Line.integral_source K
    letI : AlgebraicGeometry.IsIntegral (source L) := Line.integral_source L
    letI : AlgebraicGeometry.IsIntegral (pullback π a : Scheme) :=
      GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd π a)
    letI : AlgebraicGeometry.IsIntegral (pullback π (lineBase K) : Scheme) := by
      have : IsProjective (lineBase K) := inferInstance
      have : GeometricallyIntegral (lineBase K) := p1_geometricallyIntegral K
      have := IsProjective.isProper (lineBase K)
      have := LocallyOfFiniteType.isLocallyNoetherian (lineBase K)
      infer_instance
    letI : AlgebraicGeometry.IsIntegral (pullback (pullback.snd π a) (lineBase L) : Scheme) := by
      have : GeometricallyIntegral (lineBase L) := p1_geometricallyIntegral L
      have : IsProjective (lineBase L) := inferInstance
      have := IsProjective.isProper (lineBase L)
      have := LocallyOfFiniteType.isLocallyNoetherian (lineBase L)
      have : GeometricallyIntegral (pullback.snd π a) := inferInstance
      infer_instance
    letI : IsFinite (DML.Extension.baseMap π u hu a) :=
      MorphismProperty.of_isPullback (DML.Extension.square π u hu a) inferInstance
    letI : IsDominant (DML.Extension.baseMap π u hu a) := curve_baseMap_dominant π u hu a
    letI : IsFinite (p1BaseMap a v) := (p1BaseMap_finite_dominant a v hv).1
    letI : IsDominant (p1BaseMap a v) := (p1BaseMap_finite_dominant a v hv).2
    letI : IsDominant (productMap π (lineBase K) u v hu hv) :=
      (productMap_finite_dominant π (lineBase K) u v hu hv).2
    letI : IsDominant (productMap (pullback.snd π a) (lineBase L)
        (DML.Extension.baseMap π u hu a) (p1BaseMap a v)
        (DML.Extension.over ..) (p1BaseMap_over ..)) :=
      (productMap_finite_dominant (pullback.snd π a) (lineBase L)
        (DML.Extension.baseMap π u hu a) (p1BaseMap a v)
        (DML.Extension.over ..) (p1BaseMap_over ..)).2
    coverDegree (productMap (pullback.snd π a) (lineBase L)
        (DML.Extension.baseMap π u hu a) (p1BaseMap a v)
        (DML.Extension.over ..) (p1BaseMap_over ..)) =
      coverDegree (productMap π (lineBase K) u v hu hv) := by
  classical
  have : AlgebraicGeometry.IsIntegral (source K) := Line.integral_source K
  have : AlgebraicGeometry.IsIntegral (source L) := Line.integral_source L
  have : GeometricallyIntegral (lineBase K) := p1_geometricallyIntegral K
  have : GeometricallyIntegral (lineBase L) := p1_geometricallyIntegral L
  have : IsProjective (lineBase K) := inferInstance
  have : IsProjective (lineBase L) := inferInstance
  have := IsProjective.isProper (lineBase K)
  have := IsProjective.isProper (lineBase L)
  have := LocallyOfFiniteType.isLocallyNoetherian (lineBase K)
  have := LocallyOfFiniteType.isLocallyNoetherian (lineBase L)
  have : AlgebraicGeometry.IsIntegral (pullback π a : Scheme) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd π a)
  have : GeometricallyIntegral (pullback.snd π a) := inferInstance
  have : AlgebraicGeometry.IsIntegral (pullback π (lineBase K) : Scheme) := inferInstance
  have : AlgebraicGeometry.IsIntegral
      (pullback (pullback.snd π a) (lineBase L) : Scheme) := inferInstance
  let U := DML.Extension.baseMap π u hu a
  let V := p1BaseMap a v
  have : IsFinite U := MorphismProperty.of_isPullback (DML.Extension.square π u hu a) inferInstance
  have : IsDominant U := curve_baseMap_dominant π u hu a
  have : IsFinite V := (p1BaseMap_finite_dominant a v hv).1
  have : IsDominant V := (p1BaseMap_finite_dominant a v hv).2
  have : Flat u := flat_curve_target w u
  have : Flat v := flat_curve_target (Line.source_smooth K) v
  have : Flat U := MorphismProperty.of_isPullback (DML.Extension.square π u hu a) inferInstance
  have : Flat V := MorphismProperty.of_isPullback (p1BaseMap_square a v hv) inferInstance
  have := IsProjective.isProper π
  have := IsProjective.isProper (pullback.snd π a)
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd π a)
  have : LocallyOfFinitePresentation u :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation v :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation U :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation V :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨_,h₁⟩ := product_cover_degree π (lineBase K) u v hu hv
  obtain ⟨_,h₂⟩ := product_cover_degree (pullback.snd π a) (lineBase L) U V
    (DML.Extension.over ..) (p1BaseMap_over ..)
  change coverDegree (productMap (pullback.snd π a) (lineBase L) U V
    (DML.Extension.over ..) (p1BaseMap_over ..)) =
    coverDegree (productMap π (lineBase K) u v hu hv)
  rw [h₂,h₁,curve_degree_baseMap π w u hu a,p1BaseMap_degree a v hv]

end DML.ProjectivePlane
