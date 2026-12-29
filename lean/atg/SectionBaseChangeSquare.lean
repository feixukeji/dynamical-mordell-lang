import RuledGenericSquare

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false in
theorem section_base_change_square {X Y B D : Scheme.{0}}
    (p : X ⟶ B) (k : D ⟶ B) (j : Y ⟶ X) (r : Y ⟶ D) (sq : IsPullback j r p k)
    (s : B ⟶ X) (hs : s ≫ p = 𝟙 _) :
    ∃ t : D ⟶ Y, IsPullback t k j s ∧ t ≫ r = 𝟙 _ := by
  let t := sq.lift (k ≫ s) (𝟙 D) (by rw [Category.assoc,hs,Category.comp_id,Category.id_comp])
  have ht₁ : t ≫ j = k ≫ s := sq.lift_fst ..
  have ht₂ : t ≫ r = 𝟙 _ := sq.lift_snd ..
  refine ⟨t,.mk' ht₁ ?_ ?_,ht₂⟩
  · intro W a b ha hb
    have h := congrArg (fun u : W ⟶ Y => u ≫ r) ha
    simpa only [Category.assoc,ht₂,Category.comp_id] using h
  · intro W a b hab
    let l := a ≫ r
    have hl : l ≫ k = b := by
      dsimp [l]
      rw [Category.assoc,← sq.w,← Category.assoc,hab,Category.assoc,hs,Category.comp_id]
    refine ⟨l,?_,hl⟩
    apply sq.hom_ext
    · rw [Category.assoc,ht₁,← Category.assoc,hl,hab]
    · rw [Category.assoc,ht₂,Category.comp_id]

end DML.Ramification
