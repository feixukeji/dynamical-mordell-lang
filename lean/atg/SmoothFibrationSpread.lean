import FibrationSpread

noncomputable section
namespace DML.Reduction
open AlgebraicGeometry CategoryTheory Set Filter
open OAI.NumberTheory.Transcendence.Spread OAI.NumberTheory.Vojta.Geometry

set_option maxHeartbeats 3000000 in
theorem smooth_fibration_spread {I : Type} [Preorder I] [OrderTop I] [Stages I]
    (S X Y : Tower I) [S.Good] [X.Good] [Y.Good]
    {q : ∀ i, X.obj i ⟶ S.obj i} {r : ∀ i, Y.obj i ⟶ S.obj i}
    (hq : X.Cartesian S q) (hr : Y.Cartesian S r)
    (hq' : ∀ i, LocallyOfFinitePresentation (q i))
    (hr' : ∀ i, LocallyOfFinitePresentation (r i))
    (f : X.obj ⊤ ⟶ X.obj ⊤) (g : Y.obj ⊤ ⟶ Y.obj ⊤)
    (p : X.obj ⊤ ⟶ Y.obj ⊤) [Smooth p]
    (hf : f ≫ q ⊤ = q ⊤) (hg : g ≫ r ⊤ = r ⊤)
    (hp : p ≫ r ⊤ = q ⊤) (hfp : f ≫ p = p ≫ g) :
    ∀ᶠ i in stages I, ∃ (f' : X.obj i ⟶ X.obj i)
      (g' : Y.obj i ⟶ Y.obj i) (p' : X.obj i ⟶ Y.obj i),
      Smooth p' ∧ IsPullback (X.map le_top) p p' (Y.map le_top) ∧
      f' ≫ q i = q i ∧ g' ≫ r i = r i ∧ p' ≫ r i = q i ∧ f' ≫ p' = p' ≫ g' ∧
      X.map le_top ≫ f' = f ≫ X.map le_top ∧
      Y.map le_top ≫ g' = g ≫ Y.map le_top := by
  classical
  obtain ⟨i, hi, hi'⟩ := ((hq.descends_natural hq' hq.natural f hf).and
    ((hr.descends_natural hr' hr.natural g hg).and
     (hr.descends_natural hr' hq.natural p hp))).exists_stage
  obtain ⟨F,hF,hF',eF⟩ := hi'.1 hi
  obtain ⟨G,hG,hG',eG⟩ := hi'.2.1 hi
  obtain ⟨P,hP,hP',eP⟩ := hi'.2.2 hi
  have hc := hP.cartesian_of_comp_eq (hr.after hi) (hq.after hi) hP'
  have hl (j : Tower.After hi) : LocallyOfFinitePresentation (P j) := by
    have : LocallyOfFinitePresentation (P j ≫ r j.val) := by rw [hP' j]; exact hq' _
    exact IsFP.lfp_of_comp (P j) (r j.val)
  have hs : Smooth (P ⊤) := by rw [eP]; infer_instance
  have hsm := hc.spread @Smooth hl hs
  have heq := (hr.after hi).eventually_eq
    (fun j => by have := hr' j.val; infer_instance) (hF.comp hP) (hP.comp hG)
    (fun j => by simp only [Category.assoc, hP', hF', hG'])
    (by rw [eF,eP,eG,hfp])
  apply (Tower.eventually_after hi).mpr
  filter_upwards [hsm,heq] with j hj he
  refine ⟨F j,G j,P j,hj,?_,hF' j,hG' j,hP' j,he,?_,?_⟩
  · have hcart := hc (le_top : j ≤ ⊤)
    rw [eP] at hcart
    exact hcart
  · have h := hF (le_top : j ≤ ⊤)
    change X.map (le_top : j.val ≤ ⊤) ≫ F j = F ⊤ ≫ X.map le_top at h
    rw [eF] at h
    exact h
  · have h := hG (le_top : j ≤ ⊤)
    change Y.map (le_top : j.val ≤ ⊤) ≫ G j = G ⊤ ≫ Y.map le_top at h
    rw [eG] at h
    exact h

end DML.Reduction
