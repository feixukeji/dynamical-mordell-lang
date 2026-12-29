import P1ProductFieldDegree
import LineTowerFinitelyGenerated
import SmoothPairModel

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter
open OAI.NumberTheory.Transcendence.Spread OAI.NumberTheory.Vojta.Geometry
open DML.Product DML.Ramification

set_option maxHeartbeats 5000000 in
theorem curve_p1_joint_stage {I : Type} [Preorder I] [OrderTop I] [Stages I]
    (S : Tower I) [S.Good] [IsLocallyNoetherian (S.obj ⊤)]
    {X : Scheme.{0}} (π : X ⟶ S.obj ⊤)
    [IsFP π] [IsProjective π] [Smooth π]
    (u : X ⟶ X) (hu : u ≫ π = π)
    (v : (lineTower S).obj ⊤ ⟶ (lineTower S).obj ⊤)
    (hv : v ≫ lineForget S ⊤ = lineForget S ⊤) :
    ∃ (i : I) (_ : i ≠ ⊤) (Z : Scheme.{0}) (q : Z ⟶ S.obj i)
      (j : X ⟶ Z) (U : Z ⟶ Z)
      (V : (lineTower S).obj i ⟶ (lineTower S).obj i),
      IsProjective q ∧ Smooth q ∧ IsPullback j π q (S.map le_top) ∧
      U ≫ q = q ∧ j ≫ U = u ≫ j ∧
      V ≫ lineForget S i = lineForget S i ∧
      (lineTower S).map le_top ≫ V = v ≫ (lineTower S).map le_top := by
  classical
  have hx := (Tower.descendsWith_of_spreads @IsProjective (f := π) inferInstance).family
  obtain ⟨i,hi,hi'⟩ := hx.exists_stage
  obtain ⟨Z,q,hq,hqfp,hqpr,ez,eq⟩ := hi' hi
  cases ez
  cases eq
  have := hq.good hqfp
  have hl (a : Tower.After hi) := (hqfp a).toLocallyOfFinitePresentation
  have hs := hq.spread @Smooth hl (inferInstance : Smooth (q ⊤))
  have hf := hq.descends hl hq.natural u hu
  have hvd := (Tower.eventually_after hi).mp (line_descends S v hv)
  obtain ⟨a,ha,hsm,⟨U,hU,hj⟩,⟨V,hV,hk⟩⟩ :=
    (hs.and (hf.and hvd)).exists_stage
  exact ⟨a.val,Tower.After.ne ha,Z.obj a,q a,Z.map le_top,U,V,
    hqpr a,hsm,hq le_top,hU,hj,hV,hk⟩

end DML.ProjectivePlane
