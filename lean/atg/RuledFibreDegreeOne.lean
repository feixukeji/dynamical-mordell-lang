import FibrationActualDegree
import CanonicalCurveEtale
import ExpandingDegree
import SmoothAll

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical

set_option backward.isDefEq.respectTransparency false in
theorem ruled_fibre_degree_one_dml {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : B ⟶ B) [IsFinite g] [IsDominant g] (hg : g ≫ ρ = ρ) (hc : f ≫ p = p ≫ g)
    (hcan : 0 ≤ degree (canonical ρ)) (hd : coverDegree f = coverDegree g) :
    DML.FieldDML π f hf := by
  have := IsProjective.isProper ρ
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian ρ
  have := w.smooth
  have : Etale g := nonnegative_canonical_curve_etale ρ w g hg hcan
  let a := pullback.fst p g
  let q := pullback.snd p g
  let u := fibrationLift p f g hc
  have : AlgebraicGeometry.IsIntegral (pullback p g : Scheme) := inferInstance
  have : Smooth q := MorphismProperty.of_isPullback (IsPullback.of_hasPullback p g) inferInstance
  have : Smooth (q ≫ ρ) := inferInstance
  have : Etale a := MorphismProperty.of_isPullback (IsPullback.of_hasPullback p g).flip inferInstance
  have : IsFinite u := fibrationLift_finite p f g hc
  have : AlgebraicGeometry.Surjective u := fibration_lift_surjective π dim ρ w p hp f g hc
  have : IsDominant u := ⟨u.surjective.denseRange⟩
  have hm := actual_degree_product π dim ρ w p hp f g hc
  have hgpos := finite_cover_degree_pos g
  have hdeg : coverDegree u ≤ 1 := by
    change coverDegree f = coverDegree u * coverDegree g at hm
    rw [hd] at hm
    nlinarith
  have : IsIso u := degree_one_iso (normal_of_smooth (q ≫ ρ)) u hdeg
  have he : u ≫ a = f := fibrationLift_fst ..
  have : Etale f := he ▸ inferInstanceAs (Etale (u ≫ a))
  exact DML.etale_dml π f hf

end DML.Ramification
