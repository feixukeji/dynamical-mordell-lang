import FibreNumericalClass
import FibrationActualDegree

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Picard

variable {K : Type} [Field K] [IsAlgClosed K] {X B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (hρ : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p]
    (ho : p ≫ ρ = π) (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : B ⟶ B) [IsFinite g] [IsDominant g]
    (hg : g ≫ ρ = ρ) (hc : f ≫ p = p ≫ g)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hpol : (f.lineMap H).Isomorphic (H^d))

include dim hρ ho hf hg hc ha hd hpol

theorem polarized_fibration_base_degree : coverDegree g = d := by
  have := hρ.smooth
  have := IsProjective.isProper ρ
  have := QuasiCompact.compactSpace_of_compactSpace ρ
  have := LocallyOfFiniteType.isLocallyNoetherian ρ
  have := IsProjective.isProper π
  obtain ⟨z,_,hz⟩ := isClosed_univ.exists_closed_singleton
    (Set.univ_nonempty : (Set.univ : Set (B)).Nonempty)
  let i := pointOfClosedPoint ρ z hz
  have hi : i ≫ ρ = 𝟙 _ := pointOfClosedPoint_comp ..
  have hgi : (i ≫ g) ≫ ρ = 𝟙 _ := by rw [Category.assoc,hg,hi]
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  have : IsClosedImmersion (i ≫ g) := isClosedImmersion_of_comp_eq_id _ _ hgi
  have := fibration_lift_surjective π dim ρ hρ p ho f g hc
  have := fibrationLift_flat π dim ρ hρ p ho f g hc
  have := fibration_fibre_surj π dim ρ hρ p ho f g hc i
  have := fibration_fibre_flat π dim ρ hρ p ho f g hc i
  have := fibration_fibre_finite p f g hc i
  have : AlgebraicGeometry.IsIntegral (pullback p g : Scheme) := inferInstance
  have : AlgebraicGeometry.IsIntegral (pullback p i : Scheme) := inferInstance
  have : AlgebraicGeometry.IsIntegral (pullback p (i ≫ g) : Scheme) := inferInstance
  have : IsProjective (pullback.snd p i) := IsProjective.of_isPullback (.of_hasPullback ..) inferInstance
  have : IsProjective (pullback.snd p (i ≫ g)) := IsProjective.of_isPullback (.of_hasPullback ..) inferInstance
  let j := pullback.fst p i
  let j' := pullback.fst p (i ≫ g)
  have dj := dim_curve (fibre_smoothn π dim ρ hρ p ho i)
  have dj' := dim_curve (fibre_smoothn π dim ρ hρ p ho (i ≫ g))
  have hsame : degree (j.lineMap H) = degree (j'.lineMap H) :=
    all_fibres_degree π dim ρ hρ p ho i (i ≫ g) H
  have ha' := ha.pull_affine j'
  have hpos : 0 < degree (j'.lineMap H) := by
    obtain ⟨m,hm,hm'⟩ := ha'.exists_isVeryAmple (pullback.snd p (i ≫ g))
    have hp' := degree_pos (pullback.snd p (i ≫ g)) dj' hm'
    rw [DML.Numeric.power_degree (pullback.snd p (i ≫ g)) dj'] at hp'
    exact pos_of_mul_pos_right hp' (Int.natCast_nonneg _)
  have hd' := fibration_fibre_degree p f g hc i dj dj' H hpol hsame hpos
  have : IsProjective (pullback.snd p g) := IsProjective.of_isPullback (.of_hasPullback ..) inferInstance
  have : IsLocallyNoetherian (pullback p g : Scheme) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd p g ≫ ρ)
  have := fibrationLift_finite p f g hc
  have : LocallyOfFinitePresentation (fibrationLift p f g hc) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : IsLocallyNoetherian (pullback p (i ≫ g) : Scheme) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd p (i ≫ g))
  have : LocallyOfFinitePresentation (fibrationFibreMap p f g hc i) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hl : coverDegree (fibrationLift p f g hc) = d :=
    (fibre_degree_eq_lift_degree p f g hc i).symm.trans hd'
  have hm := actual_degree_product π dim ρ hρ p ho f g hc
  rw [hl,polarized_degree_exact π dim f hf ha hpol,pow_two] at hm
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) hm.symm

end DML.Ramification
