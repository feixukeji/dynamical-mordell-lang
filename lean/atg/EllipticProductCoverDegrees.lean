import EllipticProductCoverDML
import ProductCoverDegree

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Product DML.ProjectivePlane

attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false in
theorem elliptic_product_cover_dml_degrees {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X D : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral D]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (δ : D ⟶ Sp K) [IsProjective δ] (w : SmoothN δ 1) (hcan : degree (canonical δ) = 0)
    (u : D ⟶ D) [IsFinite u] [IsDominant u] (v : source K ⟶ source K) [IsFinite v] [IsDominant v]
    (hu : u ≫ δ = δ) (hv : v ≫ lineBase K = lineBase K)
    (j : (pullback δ (lineBase K) : Scheme) ⟶ X) [IsFinite j] [AlgebraicGeometry.Surjective j]
    (hj : j ≫ π = pullback.fst δ (lineBase K) ≫ δ)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (hc : productMap δ (lineBase K) u v hu hv ≫ j = j ≫ f)
    (hne : coverDegree f ≠ (coverDegree u)^2) :
    DML.FieldDML π f hf := by
  have := IsProjective.isProper π
  have := IsProjective.isProper δ
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian δ
  have := w.smooth
  have := (Line.source_smooth K).smooth
  have := IsProjective.isProper (lineBase K)
  have := LocallyOfFiniteType.isLocallyNoetherian (lineBase K)
  have : GeometricallyIntegral δ := geom_integral_of_closed δ
  have : GeometricallyIntegral (lineBase K) := geom_integral_of_closed (lineBase K)
  let q := pullback.fst δ (lineBase K)
  let τ := q ≫ δ
  have : AlgebraicGeometry.IsIntegral (pullback δ (lineBase K) : Scheme) := inferInstance
  have sq := (IsPullback.of_hasPullback δ (lineBase K)).flip
  have : Smooth q := MorphismProperty.of_isPullback sq inferInstance
  have : Smooth τ := inferInstance
  have ht : SmoothN τ 2 := ⟨inferInstance,fun z => by
    dsimp [τ]
    rw [Scheme.Hom.rdim_comp,w.rdim,Scheme.Hom.rdim_baseChange sq,(Line.source_smooth K).rdim]⟩
  have hw := rank_two π dim
  have : Flat j := j.flat_of_smooth_lqf τ π (fun _ => by rw [ht.rdim,hw.rdim])
  have : Flat f := f.flat_of_smooth_lqf π π (fun _ => by rw [hw.rdim,hw.rdim])
  have : Flat u := flat_curve_target w u
  have : Flat v := flat_curve_target (Line.source_smooth K) v
  have : LocallyOfFinitePresentation j := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation f := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation u := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation v := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨_,hprod⟩ := product_cover_degree δ (lineBase K) u v hu hv
  let H := productMap δ (lineBase K) u v hu hv
  have : IsLocallyNoetherian (pullback δ (lineBase K) : Scheme) :=
    LocallyOfFiniteType.isLocallyNoetherian τ
  have : IsFinite (leftMap δ (lineBase K) u hu) :=
    MorphismProperty.of_isPullback (left_square ..).flip inferInstance
  have : IsFinite (rightMap δ (lineBase K) v hv) :=
    MorphismProperty.of_isPullback (right_square ..).flip inferInstance
  have : IsFinite H := inferInstanceAs (IsFinite (leftMap δ (lineBase K) u hu ≫ rightMap δ (lineBase K) v hv))
  have : Flat H := H.flat_of_smooth_lqf τ τ (fun _ => by rw [ht.rdim,ht.rdim])
  have : LocallyOfFinitePresentation H := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : IsDominant j := ⟨j.surjective.denseRange⟩
  have hh := finite_flat_degree_semiconj j f H hc
  have hn : coverDegree u ≠ coverDegree v := by
    intro he
    apply hne
    rw [← hh]
    change coverDegree H = _ at hprod
    rw [hprod,← he,pow_two]
  exact elliptic_product_cover_dml π δ w hcan u v hu hv j hj f hf hc (Or.inl hn)

end DML.Ramification
