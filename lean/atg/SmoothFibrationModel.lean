import SmoothFibrationSpread

noncomputable section
namespace DML.Reduction
open AlgebraicGeometry CategoryTheory Set Filter
open OAI.NumberTheory.Transcendence.Spread OAI.NumberTheory.Vojta.Geometry

set_option maxHeartbeats 5000000 in
theorem smooth_fibration_model {I : Type} [Preorder I] [OrderTop I] [Stages I]
    (S : Tower I) [S.Good] {X B : Scheme.{0}}
    (π : X ⟶ S.obj ⊤) (ρ : B ⟶ S.obj ⊤)
    [IsFP π] [IsFP ρ] [IsProjective π] [IsProjective ρ] [Smooth π] [Smooth ρ]
    (f : X ⟶ X) (g : B ⟶ B) (p : X ⟶ B) [Smooth p]
    (hf : f ≫ π = π) (hg : g ≫ ρ = ρ) (hp : p ≫ ρ = π)
    (hfp : f ≫ p = p ≫ g) :
    ∃ (i : I) (_ : i ≠ ⊤) (Z W : Scheme.{0}) (q : Z ⟶ S.obj i) (r : W ⟶ S.obj i)
      (j : X ⟶ Z) (k : B ⟶ W) (f' : Z ⟶ Z) (g' : W ⟶ W) (p' : Z ⟶ W),
      IsProjective q ∧ IsProjective r ∧ Smooth q ∧ Smooth r ∧ Smooth p' ∧
      IsPullback j π q (S.map le_top) ∧ IsPullback k ρ r (S.map le_top) ∧
      IsPullback j p p' k ∧ f' ≫ q = q ∧ g' ≫ r = r ∧ p' ≫ r = q ∧
      f' ≫ p' = p' ≫ g' ∧ j ≫ f' = f ≫ j ∧ k ≫ g' = g ≫ k := by
  classical
  have hx := (Tower.descendsWith_of_spreads @IsProjective (f := π) inferInstance).family
  have hb := (Tower.descendsWith_of_spreads @IsProjective (f := ρ) inferInstance).family
  obtain ⟨i, hi, hi'⟩ := (hx.and hb).exists_stage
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
  have hsm := hq.spread @Smooth hl (inferInstance : Smooth (q ⊤))
  have hsm' := hr.spread @Smooth hl' (inferInstance : Smooth (r ⊤))
  have hmaps := smooth_fibration_spread (S.after hi) Z W hq hr hl hl'
    f g p hf hg hp hfp
  obtain ⟨a,ha,hz,hw,f',g',p',hp',hpb,hf',hg',hp'',hfp',hf'',hg''⟩ :=
    ((hsm.and (hsm'.and hmaps)).exists_stage)
  exact ⟨a.val, Tower.After.ne ha, Z.obj a, W.obj a, q a, r a, Z.map le_top, W.map le_top,
    f', g', p', hqpr a, hrpr a, hz, hw, hp', hq le_top, hr le_top, hpb,
    hf', hg', hp'', hfp', hf'', hg''⟩

end DML.Reduction
