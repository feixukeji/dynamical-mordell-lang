import RuledPolarizationCanonical
import P1ProductNonPCF

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.ProjectivePlane
attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false in
theorem ruled_p1_nonpcf_no_chain {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (p : X ⟶ source K) [IsProjective p] [Smooth p] [GeometricallyIntegral p]
    (hp : p ≫ lineBase K = π)
    (s : source K ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    (e : (pullback p ((source K).fromSpecStalk (genericPoint (source K))) : Scheme) ≅
      ProjectiveLine (Sp (source K).Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p ((source K).fromSpecStalk (genericPoint (source K))))
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : source K ⟶ source K) [IsFinite g] [IsDominant g]
    (hg : g ≫ lineBase K = lineBase K) (hc : f ≫ p = p ≫ g)
    {d : ℕ} (hd : 1 < d) (hgd : coverDegree g = d)
    (hfd : coverDegree f = d^2) (hn : ¬ LinePCF g)
    {H : X.Line} (hH : H.IsAmple) : ¬ GrowingPrimeChain π f H := by
  have hpol : (f.lineMap H).Isomorphic (H^d) := by
    rw [← hgd]
    exact ruled_polarization_of_degrees π dim p hp s hs e he f hf g hg hc
      (by rw [hfd,hgd]) H
  exact nonpcf_fibration_no_chain π dim hf p hp hg hc hH hd hpol
    (p1_polarized_of_degree g hg hgd) hn

end DML.Ramification
