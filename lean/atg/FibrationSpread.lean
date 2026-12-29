import ProjectiveSmoothSpread

noncomputable section
namespace DML.Reduction
open AlgebraicGeometry CategoryTheory Set Filter
open OAI.NumberTheory.Transcendence.Spread OAI.NumberTheory.Vojta.Geometry

set_option maxHeartbeats 2000000 in
theorem fibration_spread {I : Type} [Preorder I] [OrderTop I] [Stages I]
    (S X Y : Tower I) [S.Good] [X.Good] [Y.Good]
    {q : ∀ i, X.obj i ⟶ S.obj i} {r : ∀ i, Y.obj i ⟶ S.obj i}
    (hq : X.Cartesian S q) (hr : Y.Cartesian S r)
    (hq' : ∀ i, LocallyOfFinitePresentation (q i))
    (hr' : ∀ i, LocallyOfFinitePresentation (r i))
    (hepi : ∀ i, Epi (X.map (le_top : i ≤ ⊤)))
    (f : X.obj ⊤ ⟶ X.obj ⊤) (g : Y.obj ⊤ ⟶ Y.obj ⊤)
    (p : X.obj ⊤ ⟶ Y.obj ⊤)
    (hf : f ≫ q ⊤ = q ⊤) (hg : g ≫ r ⊤ = r ⊤)
    (hp : p ≫ r ⊤ = q ⊤) (hfp : f ≫ p = p ≫ g) :
    ∀ᶠ i in stages I, ∃ (f' : X.obj i ⟶ X.obj i)
      (g' : Y.obj i ⟶ Y.obj i) (p' : X.obj i ⟶ Y.obj i),
      f' ≫ q i = q i ∧ g' ≫ r i = r i ∧ p' ≫ r i = q i ∧ f' ≫ p' = p' ≫ g' ∧
      X.map le_top ≫ f' = f ≫ X.map le_top ∧
      Y.map le_top ≫ g' = g ≫ Y.map le_top ∧
      X.map le_top ≫ p' = p ≫ Y.map le_top := by
  classical
  have hf' := hq.descends hq' hq.natural f hf
  have hg' := hr.descends hr' hr.natural g hg
  have hp' := hr.descends hr' hq.natural p hp
  filter_upwards [hf', hg', hp'] with i hi hj hk
  obtain ⟨f', hf', hf''⟩ := hi
  obtain ⟨g', hg', hg''⟩ := hj
  obtain ⟨p', hp', hp''⟩ := hk
  have : Epi (X.map (le_top : i ≤ ⊤)) := hepi i
  have h : f' ≫ p' = p' ≫ g' := by
    apply (cancel_epi (X.map (le_top : i ≤ ⊤))).mp
    calc
      X.map le_top ≫ (f' ≫ p') = f ≫ p ≫ Y.map le_top := by
        rw [← Category.assoc, hf'', Category.assoc, hp'', ← Category.assoc]
      _ = p ≫ g ≫ Y.map le_top := by rw [← Category.assoc, hfp, Category.assoc]
      _ = X.map le_top ≫ (p' ≫ g') := by
        calc
          (p ≫ g) ≫ Y.map le_top = p ≫ (Y.map le_top ≫ g') := by rw [hg'', Category.assoc]
          _ = (X.map le_top ≫ p') ≫ g' := by rw [hp'', Category.assoc]
          _ = X.map le_top ≫ (p' ≫ g') := Category.assoc _ _ _
  exact ⟨f', g', p', hf', hg', hp', h, hf'', hg'', hp''⟩

/-- Faithfully flat base transitions make the cartesian transitions epic. -/
theorem cartesian_transition_epi {I : Type} [Preorder I] [OrderTop I]
    {S X : Tower I} {q : ∀ i, X.obj i ⟶ S.obj i}
    (hq : X.Cartesian S q)
    (hflat : ∀ i, Flat (S.map (le_top : i ≤ ⊤)))
    (hsurj : ∀ i, AlgebraicGeometry.Surjective (S.map (le_top : i ≤ ⊤))) :
    ∀ i, Epi (X.map (le_top : i ≤ ⊤)) := by
  intro i
  have := hflat i
  have := hsurj i
  have : Flat (X.map (le_top : i ≤ ⊤)) :=
    MorphismProperty.of_isPullback (hq le_top).flip inferInstance
  have : AlgebraicGeometry.Surjective (X.map (le_top : i ≤ ⊤)) :=
    MorphismProperty.of_isPullback (hq le_top).flip inferInstance
  exact Flat.epi_of_flat_of_surjective _

end DML.Reduction
