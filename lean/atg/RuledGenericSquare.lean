import RuledFibreChange

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence

set_option backward.isDefEq.respectTransparency false in
theorem ruled_generic_change_square {X Y B D : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral B] [AlgebraicGeometry.IsIntegral D]
    (p : X ⟶ B) (k : D ⟶ B) [IsDominant k]
    (j : Y ⟶ X) (r : Y ⟶ D) (sq : IsPullback j r p k)
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅ ProjectiveLine (Sp B.Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B))) :
    ∃ e' : (pullback r (D.fromSpecStalk (genericPoint D)) : Scheme) ≅ ProjectiveLine (Sp D.Fn),
      e'.hom ≫ ProjectiveLine.π _ = pullback.snd r (D.fromSpecStalk (genericPoint D)) := by
  let b := D.fromSpecStalk (genericPoint D)
  have sq' := (IsPullback.of_hasPullback r b).paste_horiz sq
  obtain ⟨E,heE⟩ := nested_fibre_product p k b
  obtain ⟨E',heE'⟩ := ruled_generic_change p k e he
  have he₁ : sq'.isoPullback.hom ≫ pullback.snd p (b ≫ k) = pullback.snd r b :=
    sq'.isoPullback_hom_snd
  have he₂ : E.inv ≫ pullback.snd (pullback.snd p k) b = pullback.snd p (b ≫ k) := by
    rw [← heE,Iso.inv_hom_id_assoc]
  refine ⟨sq'.isoPullback ≪≫ E.symm ≪≫ E',?_⟩
  change (sq'.isoPullback.hom ≫ E.inv ≫ E'.hom) ≫ ProjectiveLine.π _ = _
  rw [Category.assoc,Category.assoc,heE',he₂,he₁]

end DML.Ramification
