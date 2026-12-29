import FibrationFibres
import CurveMapCanonical
import VerticalCut

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) (w : SmoothN ρ 1)
    (p : X ⟶ B) [Smooth p] (hp : p ≫ ρ = π)

include dim w hp

theorem fibration_rdim (x : X) : p.rdim x = 1 := by
  have := w.smooth
  have h := Scheme.Hom.rdim_comp p ρ x
  rw [hp,(rank_two π dim).rdim,w.rdim] at h
  omega

theorem fibre_smoothn (i : Sp K ⟶ B) : SmoothN (pullback.snd p i) 1 := by
  have sq : IsPullback (pullback.fst p i) (pullback.snd p i) p i := .of_hasPullback ..
  refine ⟨MorphismProperty.of_isPullback sq (inferInstance : Smooth p),fun z => ?_⟩
  rw [Scheme.Hom.rdim_baseChange sq,fibration_rdim π dim ρ w p hp]

theorem fibre_smoothn_point (y : B) : SmoothN (p.fiberToSpecResidueField y) 1 := by
  have sq : IsPullback (p.fiberι y) (p.fiberToSpecResidueField y) p (B.fromSpecResidueField y) :=
    .of_hasPullback ..
  refine ⟨MorphismProperty.of_isPullback sq (inferInstance : Smooth p),fun z => ?_⟩
  rw [Scheme.Hom.rdim_baseChange sq,fibration_rdim π dim ρ w p hp]

theorem fibre_dimension (y : B) [GeometricallyIntegral p] : topologicalKrullDim (p.fiber y) = 1 :=
  dim_curve (fibre_smoothn_point π dim ρ w p hp y)

end DML.Ramification
