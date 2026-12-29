import RelativeXiNef
import FibreIntersectionDegree
import RelativeNumericalBasis
import RelativeFactor

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Picard DML.ProjectivePlane

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})
    {y : B} (hy : IsClosed {y}) (i : Sp K ⟶ B) [IsClosedImmersion i]
    (e : (pullback p i : Scheme) ≅ source K) (he : e.hom ≫ lineBase K = pullback.snd p i)

include dim w hp hs hx hr hy he

theorem relative_canonical_coordinates
    (hrel : ∀ L : X.Line, ∃ (m : ℤ) (N : B.Line),
      ((primeLine x)^m * p.lineMap N).Isomorphic L) :
    let S := primeLine x
    let F := p.lineMap (cartierLine (incl y).ker)
    (∃ N : B.Line, degree N = intersection π dim S S ∧
      (S^(-2:ℤ) * p.lineMap N).Isomorphic (canonical p)) ∧
      intersection π dim (canonical p) (canonical p) = 0 ∧
      intersection π dim (canonical p) F = -2 := by
  classical
  let S := primeLine x
  let F := p.lineMap (cartierLine (incl y).ker)
  have wp : SmoothN p 1 := ⟨inferInstance,fibration_rdim π dim ρ w p hp⟩
  have hKF : intersection π dim (canonical p) F = -2 := by
    rw [intersection_comm π dim _ F,
      fibre_intersection_degree ρ π dim w p hp hy i (canonical p)]
    have sq : IsPullback (pullback.fst p i) (pullback.snd p i) p i := .of_hasPullback ..
    have : AlgebraicGeometry.IsIntegral (pullback p i : Scheme) := inferInstance
    have : IsProjective (pullback.snd p i) := IsProjective.of_isPullback sq inferInstance
    have hc := canonical_baseChange sq ⟨1,wp.rdim⟩
    have hd := dim_curve (fibre_smoothn π dim ρ w p hp i)
    rw [← degree_congr (pullback.snd p i) hd hc,relative_canonical_fibre_p1 p i e he,
      p1_canonical_degree]
  have hKS := relative_canonical_section_intersection π dim ρ w p wp hp s hs hx hr
  obtain ⟨m,N,hN⟩ := hrel (canonical p)
  obtain ⟨hkk,hkf,hks⟩ := relative_coordinates_actual π dim ρ w p hp s hs hx hr m N hN hy
  change intersection π dim (canonical p) F = m at hkf
  have hm : m = -2 := hkf.symm.trans hKF
  have hNdeg : degree N = intersection π dim S S := by
    change intersection π dim (canonical p) S = m*intersection π dim S S + degree N at hks
    rw [hm] at hks
    change intersection π dim (canonical p) S = - intersection π dim S S at hKS
    omega
  rw [hm] at hN
  refine ⟨⟨N,hNdeg,hN⟩,?_,hKF⟩
  rw [hkk,hm,hNdeg]
  ring

end DML.Ramification
