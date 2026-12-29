import RuledPolarization
import ThreeSectionsMap

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification DML.Picard

attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false in
theorem ruled_polarization_of_degrees {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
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
    (hfd : coverDegree f = (coverDegree g)^2) :
    ∀ L : X.Line, (f.lineMap L).Isomorphic (L^(coverDegree g)) := by
  classical
  have hρ := Line.source_smooth K
  obtain ⟨hx,hr⟩ := section_prime_data (lineBase K) hρ s
  have : IsProjective (lineBase K) := inferInstanceAs (IsProjective (ProjectiveLine.π (Sp K)))
  have := IsProjective.isProper (lineBase K)
  have := QuasiCompact.compactSpace_of_compactSpace (lineBase K)
  obtain ⟨y,_,hy⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty : (Set.univ : Set (source K)).Nonempty)
  let i := pointOfClosedPoint (lineBase K) y hy
  have hi : i (IsLocalRing.closedPoint K) = y := pointOfClosedPoint_apply ..
  have hi' : i ≫ lineBase K = 𝟙 _ := pointOfClosedPoint_comp ..
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi'
  exact ruled_polarization π dim p hp s hs hx hr e he y hy i
    ((congrArg (⇑i) (Subsingleton.elim (default : Sp K) (IsLocalRing.closedPoint K))).trans hi)
    f hf g hg hc rfl hfd

end DML.ProjectivePlane
