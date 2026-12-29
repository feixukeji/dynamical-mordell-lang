import FibrationFibres
import FlatProjection

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
theorem fibration_fibre_degree {K : Type} [Field K] [IsAlgClosed K]
    {X B : Scheme.{0}} (p : X ⟶ B) (f : X ⟶ X) [IsFinite f]
    (g : B ⟶ B) [IsFinite g] (hf : f ≫ p = p ≫ g)
    (i : Sp K ⟶ B) [Flat (fibrationLift p f g hf)]
    [AlgebraicGeometry.IsIntegral (pullback p i : Scheme)]
    [AlgebraicGeometry.IsIntegral (pullback p (i ≫ g) : Scheme)]
    [IsProjective (pullback.snd p i)] [IsProjective (pullback.snd p (i ≫ g))]
    (dx : topologicalKrullDim (pullback p i : Scheme) = 1)
    (dy : topologicalKrullDim (pullback p (i ≫ g) : Scheme) = 1)
    [IsDominant (fibrationFibreMap p f g hf i)]
    (H : X.Line) {d : ℕ}
    (hpol : (f.lineMap H).Isomorphic (H^d))
    (hsame : degree ((pullback.fst p i).lineMap H) =
      degree ((pullback.fst p (i ≫ g)).lineMap H))
    (hpos : 0 < degree ((pullback.fst p (i ≫ g)).lineMap H)) :
    coverDegree (fibrationFibreMap p f g hf i) = d := by
  classical
  let u := fibrationFibreMap p f g hf i
  have : IsFinite (fibrationLift p f g hf) := fibrationLift_finite p f g hf
  have : IsFinite (overFibreMap p (pullback.snd p g) (fibrationLift p f g hf)
        (fibrationLift_snd ..) i) :=
        MorphismProperty.of_isPullback (overFibreMap_square p (pullback.snd p g)
          (fibrationLift p f g hf) (fibrationLift_snd ..) i) inferInstance
  have : Flat (overFibreMap p (pullback.snd p g) (fibrationLift p f g hf)
        (fibrationLift_snd ..) i) :=
        MorphismProperty.of_isPullback (overFibreMap_square p (pullback.snd p g)
          (fibrationLift p f g hf) (fibrationLift_snd ..) i) inferInstance
  have : IsFinite u := by dsimp [u, fibrationFibreMap]; infer_instance
  have : Flat u := by dsimp [u, fibrationFibreMap]; infer_instance
  have hi : (u.lineMap ((pullback.fst p (i ≫ g)).lineMap H)).Isomorphic
      (((pullback.fst p i).lineMap H)^d) := by
    have he : u ≫ pullback.fst p (i ≫ g) = pullback.fst p i ≫ f :=
      fibrationFibreMap_fst ..
    rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, he, Scheme.Hom.comp_lineMap]
    simpa only [MonoidHom.comp_apply, map_pow] using hpol.pull (pullback.fst p i)
  have hh := flat_projection (pullback.snd p (i ≫ g)) dy
    (pullback.snd p i) dx u (fibrationFibreMap_snd ..)
    ((pullback.fst p (i ≫ g)).lineMap H)
  rw [degree_congr (pullback.snd p i) dx hi,
    Numeric.power_degree (pullback.snd p i) dx, hsame] at hh
  have he : (coverDegree u : ℤ) = (d : ℤ) :=
    mul_right_cancel₀ hpos.ne' hh.symm
  exact_mod_cast he

end DML.Ramification
