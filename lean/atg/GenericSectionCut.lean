import RelativeGenericPicard
import NegativeFibreDegree

noncomputable section
namespace DML.Picard
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem generic_section_cut {K : Type} [Field K] {X B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [Smooth π] (dim : topologicalKrullDim X = 2)
    (p : X ⟶ B) (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 B)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x}) :
    ∃ (t : X.Raw),
      Cuts (Scheme.Hom.ker (pullback.lift
        (B.fromSpecStalk (genericPoint B) ≫ s) (𝟙 _)
        (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]) :
          Spec (B.presheaf.stalk (genericPoint B)) ⟶ (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme)))
        ((pullback.fst p (B.fromSpecStalk (genericPoint B))).lineMap (primeLine x))
        ((pullback.fst p (B.fromSpecStalk (genericPoint B))).rawMap t) := by
  classical
  have := IsProjective.of_isClosedImmersion s
  obtain ⟨u,hu,he⟩ := presentation_iso (hr.trans (locus_range x).symm)
  have := hu
  have sq : IsPullback u s (incl x) (𝟙 X) :=
    IsPullback.of_horiz_isIso ⟨by simpa using he⟩
  have hk : s.ker = (incl x).ker := by
    simpa using ker_of_closed_pullback sq.flip
  let t := primeEquation x
  have h := cuts_cartier (prime_cartier (rank_two π dim) x hx)
  have hs' : Cuts s.ker (primeLine x) t := by
    rw [hk]
    exact h
  let η := B.fromSpecStalk (genericPoint B)
  let j := pullback.fst p η
  let k : Spec (B.presheaf.stalk (genericPoint B)) ⟶ (pullback p η : Scheme) :=
    pullback.lift (η ≫ s) (𝟙 _) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  have hk₁ : k ≫ j = η ≫ s := pullback.lift_fst ..
  have hk₂ : k ≫ pullback.snd p η = 𝟙 _ := pullback.lift_snd ..
  have hsquare : IsPullback k η j s := by
    refine .mk' hk₁ ?_ ?_
    · intro T a b heq h
      have hh := congrArg (fun f => f ≫ pullback.snd p η) heq
      simpa only [Category.assoc, hk₂, Category.comp_id] using hh
    · intro T a b hab
      have hη : (a ≫ pullback.snd p η) ≫ η = b := by
        calc
          _ = (a ≫ j) ≫ p := by rw [Category.assoc, ← pullback.condition, ← Category.assoc]
          _ = _ := by rw [hab, Category.assoc, hs, Category.comp_id]
      refine ⟨a ≫ pullback.snd p η, ?_, hη⟩
      apply pullback.hom_ext
      · change ((a ≫ pullback.snd p η) ≫ k) ≫ j = a ≫ j
        rw [Category.assoc, hk₁, ← Category.assoc, hη, hab]
      · rw [Category.assoc, hk₂, Category.comp_id]
  have := MorphismProperty.of_isPullback hsquare.flip (inferInstance : IsClosedImmersion s)
  refine ⟨t, ?_⟩
  have hc := hs'.comap j
  rw [← ker_of_closed_pullback hsquare] at hc
  exact hc

end DML.Picard
