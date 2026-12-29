import FibreNumericalClass
import P1CyclicChart
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.SmoothDifferentials

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.ProjectivePlane

theorem relative_canonical_fibre {X B Y T : Scheme.{0}} (p : X ⟶ B) [Smooth p]
    (h : ConstRdim p) (j : Y ⟶ X) (q : Y ⟶ T) (i : T ⟶ B)
    (sq : IsPullback j q p i) : (canonical q).Isomorphic (j.lineMap (canonical p)) :=
  canonical_baseChange sq h

theorem relative_canonical_comp {X B Z : Scheme.{0}} (p : X ⟶ B) [Smooth p]
    (ρ : B ⟶ Z) [Smooth ρ] (hp : ConstRdim p) (hρ : ConstRdim ρ) :
    (canonical (p ≫ ρ)).Isomorphic (canonical p * p.lineMap (canonical ρ)) :=
  canonical_comp hp hρ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem relative_canonical_fibre_p1 {K : Type} [Field K] [IsAlgClosed K]
    {X B : Scheme.{0}} (p : X ⟶ B) [Smooth p] [IsProjective p] [GeometricallyIntegral p]
    (i : Sp K ⟶ B) [IsClosedImmersion i]
    (e : (pullback p i : Scheme) ≅ source K)
    (he : e.hom ≫ lineBase K = pullback.snd p i) :
    degree (canonical (pullback.snd p i)) = degree (canonical (lineBase K)) := by
  classical
  have := Line.integral_source K
  have := Line.source_smooth K
  have : AlgebraicGeometry.IsIntegral (pullback p i : Scheme) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (IsPullback.of_hasPullback p i)
  have : IsProjective (pullback.snd p i) :=
    IsProjective.of_isPullback (IsPullback.of_hasPullback p i) inferInstance
  have hd : topologicalKrullDim (pullback p i : Scheme) = 1 :=
    dim_curve (show SmoothN (pullback.snd p i) 1 from by
      have : Smooth (pullback.snd p i) := inferInstance
      exact ⟨inferInstance, fun z => by
        have hh := (e.hom.rdim_of_etale z)
        have he' : (e.hom ≫ lineBase K).rdim z = 1 := by
          rw [e.hom.rdim_comp, hh, PSpace.rdim_fst]
          simp
        rwa [he] at he'⟩)
  have hc : (canonical (pullback.snd p i)).Isomorphic
      (e.hom.lineMap (canonical (lineBase K))) := by
    rw [← he]
    exact canonical_precomp e.hom ⟨1, (Line.source_smooth K).rdim⟩
  have hdg : coverDegree e.hom = 1 := by
    rw [← rank_eq_degree e.hom (genericPoint _), e.hom.finrank_eq_one_of_isIso]
    rfl
  have hh := flat_projection (lineBase K) (Line.source_dim K) (pullback.snd p i) hd
    e.hom he (canonical (lineBase K))
  rw [hdg, Nat.cast_one, one_mul] at hh
  exact (degree_congr (pullback.snd p i) hd hc).trans hh

end DML.Ramification
