import NegativeFibreDegree
import SmoothFibreData
import FibrationDegreeProduct
import IntersectionProjection

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

theorem finite_flat_surjective_connected {X Y : Scheme.{0}} [Nonempty X]
    [PreconnectedSpace Y] (f : X ⟶ Y) [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] : AlgebraicGeometry.Surjective f := by
  have hc : IsClopen (range (⇑f)) := ⟨f.isClosedMap.isClosed_range,f.isOpenMap.isOpen_range⟩
  have he := isClopen_iff.mp hc
  exact ⟨range_eq_univ.mp (he.resolve_left (range_nonempty _).ne_empty)⟩

variable {K : Type} [Field K] {X B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (g : B ⟶ B) [IsFinite g] [IsDominant g]
    (hc : f ≫ p = p ≫ g)

include dim w hp

omit [IsProjective π] [IsDominant f] [IsDominant g] in
theorem fibration_lift_surjective : AlgebraicGeometry.Surjective (fibrationLift p f g hc) := by
  have := IsProjective.isProper ρ
  have := LocallyOfFiniteType.isLocallyNoetherian ρ
  have : AlgebraicGeometry.IsIntegral (pullback p g : Scheme) := inferInstance
  have : IsProjective (pullback.snd p g) :=
    IsProjective.of_isPullback (.of_hasPullback ..) inferInstance
  have := IsProjective.isProper (pullback.snd p g)
  have : IsLocallyNoetherian (pullback p g : Scheme) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd p g ≫ ρ)
  have := fibrationLift_finite p f g hc
  have := fibrationLift_flat π dim ρ w p hp f g hc
  have : LocallyOfFinitePresentation (fibrationLift p f g hc) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  exact finite_flat_surjective_connected (fibrationLift p f g hc)

omit [IsProjective π] [IsDominant f] [IsDominant g] in
theorem fibration_fibre_surj {S : Scheme.{0}} (i : S ⟶ B) :
    AlgebraicGeometry.Surjective (fibrationFibreMap p f g hc i) := by
  have := fibration_lift_surjective π dim ρ w p hp f g hc
  let v := overFibreMap p (pullback.snd p g) (fibrationLift p f g hc)
    (fibrationLift_snd ..) i
  have : AlgebraicGeometry.Surjective v :=
    MorphismProperty.of_isPullback (overFibreMap_square ..) inferInstance
  change AlgebraicGeometry.Surjective (v ≫ (pullbackLeftPullbackSndIso p g i).hom)
  infer_instance

omit [AlgebraicGeometry.IsIntegral B] [IsProjective π] [IsProjective ρ]
  [IsProjective p] [GeometricallyIntegral p] [IsDominant f] [IsDominant g] in
theorem fibration_fibre_flat {S : Scheme.{0}} (i : S ⟶ B) :
    Flat (fibrationFibreMap p f g hc i) := by
  have := fibrationLift_flat π dim ρ w p hp f g hc
  let v := overFibreMap p (pullback.snd p g) (fibrationLift p f g hc)
    (fibrationLift_snd ..) i
  have : Flat v := MorphismProperty.of_isPullback (overFibreMap_square ..) inferInstance
  change Flat (v ≫ (pullbackLeftPullbackSndIso p g i).hom)
  infer_instance

omit [Field K] [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
  [IsProjective π] [Smooth π] dim [IsProjective ρ] w [IsProjective p] [Smooth p]
  [GeometricallyIntegral p] hp [IsDominant f] [IsDominant g] in
theorem fibration_fibre_finite {S : Scheme.{0}} (i : S ⟶ B) :
    IsFinite (fibrationFibreMap p f g hc i) := by
  have := fibrationLift_finite p f g hc
  let v := overFibreMap p (pullback.snd p g) (fibrationLift p f g hc)
    (fibrationLift_snd ..) i
  have : IsFinite v := MorphismProperty.of_isPullback (overFibreMap_square ..) inferInstance
  change IsFinite (v ≫ (pullbackLeftPullbackSndIso p g i).hom)
  infer_instance

theorem actual_degree_product [IsLocallyNoetherian B] [IsDominant (fibrationLift p f g hc)] :
    coverDegree f = coverDegree (fibrationLift p f g hc) * coverDegree g := by
  have := IsProjective.isProper π
  have := IsProjective.isProper ρ
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian ρ
  have : AlgebraicGeometry.IsIntegral (pullback p g : Scheme) := inferInstance
  have : IsProjective (pullback.snd p g) :=
    IsProjective.of_isPullback (.of_hasPullback ..) inferInstance
  have := IsProjective.isProper (pullback.snd p g)
  have : IsLocallyNoetherian (pullback p g : Scheme) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd p g ≫ ρ)
  have := fibrationLift_finite p f g hc
  have hw := rank_two π dim
  have : Flat f := f.flat_of_smooth_lqf π π (fun x => by rw [hw.rdim,hw.rdim])
  have := w.smooth
  have : Flat g := g.flat_of_smooth_lqf ρ ρ (fun x => by rw [w.rdim,w.rdim])
  have := fibrationLift_flat π dim ρ w p hp f g hc
  have : LocallyOfFinitePresentation f := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation g := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation (fibrationLift p f g hc) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  exact fibration_degree_mul p f g hc

end DML.Ramification
