import SmoothFibrationModel
import GeomIntegralSquare

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter
open OAI.NumberTheory.Transcendence.Spread OAI.NumberTheory.Vojta.Geometry

set_option maxHeartbeats 5000000 in
theorem smooth_pair_model {I : Type} [Preorder I] [OrderTop I] [Stages I]
    (S : Tower I) [S.Good] {X Y : Scheme.{0}}
    (π : X ⟶ S.obj ⊤) (ρ : Y ⟶ S.obj ⊤)
    [IsFP π] [IsFP ρ] [IsProjective π] [IsProjective ρ] [Smooth π] [Smooth ρ]
    (u : X ⟶ X) (v : Y ⟶ Y)
    (hu : u ≫ π = π) (hv : v ≫ ρ = ρ) :
    ∃ (i : I) (_ : i ≠ ⊤) (Z W : Scheme.{0}) (q : Z ⟶ S.obj i) (r : W ⟶ S.obj i)
      (j : X ⟶ Z) (k : Y ⟶ W) (u' : Z ⟶ Z) (v' : W ⟶ W),
      IsProjective q ∧ IsProjective r ∧ Smooth q ∧ Smooth r ∧
      IsPullback j π q (S.map le_top) ∧ IsPullback k ρ r (S.map le_top) ∧
      u' ≫ q = q ∧ v' ≫ r = r ∧ j ≫ u' = u ≫ j ∧ k ≫ v' = v ≫ k := by
  classical
  have hx := (Tower.descendsWith_of_spreads @IsProjective (f := π) inferInstance).family
  have hy := (Tower.descendsWith_of_spreads @IsProjective (f := ρ) inferInstance).family
  obtain ⟨i,hi,hi'⟩ := (hx.and hy).exists_stage
  obtain ⟨Z,q,hq,hqfp,hqpr,ez,eq⟩ := hi'.1 hi
  obtain ⟨W,r,hr,hrfp,hrpr,ew,er⟩ := hi'.2 hi
  cases ez
  cases eq
  cases ew
  cases er
  have := hq.good hqfp
  have := hr.good hrfp
  have hl (a : Tower.After hi) := (hqfp a).toLocallyOfFinitePresentation
  have hl' (a : Tower.After hi) := (hrfp a).toLocallyOfFinitePresentation
  have hs := hq.spread @Smooth hl (inferInstance : Smooth (q ⊤))
  have hs' := hr.spread @Smooth hl' (inferInstance : Smooth (r ⊤))
  have hf := hq.descends hl hq.natural u hu
  have hg := hr.descends hl' hr.natural v hv
  obtain ⟨a,ha,⟨hz,hw⟩,⟨u',hu',hju⟩,⟨v',hv',hkv⟩⟩ :=
    ((hs.and hs').and (hf.and hg)).exists_stage
  exact ⟨a.val,Tower.After.ne ha,Z.obj a,W.obj a,q a,r a,Z.map le_top,W.map le_top,
    u',v',hqpr a,hrpr a,hz,hw,hq le_top,hr le_top,hu',hv',
    hju,hkv⟩

end DML.Product
