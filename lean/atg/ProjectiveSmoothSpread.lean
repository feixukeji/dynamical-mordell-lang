import SmoothSpread
import FieldDescent

noncomputable section
namespace DML.Reduction
open AlgebraicGeometry CategoryTheory Set Filter
open OAI.NumberTheory.Transcendence.Spread OAI.NumberTheory.Vojta.Geometry

set_option maxHeartbeats 2000000 in
theorem projective_smooth_model {I : Type} [Preorder I] [OrderTop I] [Stages I]
    (S : Tower I) [S.Good] {X : Scheme.{0}} (π : X ⟶ S.obj ⊤)
    [IsFP π] [IsProjective π] [Smooth π] (f : X ⟶ X) (hf : f ≫ π = π) :
    ∃ (i : I) (_ : i ≠ ⊤) (Z : Scheme.{0}) (q : Z ⟶ S.obj i) (j : X ⟶ Z)
      (g : Z ⟶ Z), IsProjective q ∧ Smooth q ∧
        IsPullback j π q (S.map le_top) ∧ g ≫ q = q ∧ j ≫ g = f ≫ j := by
  classical
  obtain ⟨i,hi,hi'⟩ := (Tower.descendsWith_of_spreads @IsProjective (f := π) inferInstance).family.exists_stage
  obtain ⟨Z,q,hcart,hfp,hproj,e,eq⟩ := hi' hi
  cases e
  cases eq
  have := hcart.good hfp
  have hl (a : Tower.After hi) := (hfp a).toLocallyOfFinitePresentation
  have hsm := hcart.spread @Smooth hl (inferInstance : Smooth (q ⊤))
  have hend := hcart.descends hl hcart.natural f hf
  obtain ⟨a,ha,hsm',g,hg,he⟩ := (hsm.and hend).exists_stage
  exact ⟨a.val, Tower.After.ne ha, Z.obj a, q a, Z.map le_top, g, hproj a, hsm',
    hcart le_top, hg, he⟩

end DML.Reduction
