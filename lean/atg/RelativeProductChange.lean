import ThreeCurveCover
import ThreeSectionsMap

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence

set_option backward.isDefEq.respectTransparency false in
theorem product_fibre_change {X B S T P : Scheme.{0}}
    (p : X ⟶ B) (i : S ⟶ B) (c : T ⟶ S)
    (e : (pullback p i : Scheme) ≅ S ⨯ P)
    (he : e.hom ≫ prod.fst = pullback.snd p i) :
    ∃ e' : (pullback p (c ≫ i) : Scheme) ≅ T ⨯ P,
      e'.hom ≫ prod.fst = pullback.snd p (c ≫ i) := by
  let q := pullback.snd p (c ≫ i)
  let j := pullback.fst p (c ≫ i)
  let m : (pullback p (c ≫ i) : Scheme) ⟶ (pullback p i : Scheme) :=
    pullback.lift j (q ≫ c) (by rw [Category.assoc]; exact pullback.condition)
  have hm₁ : m ≫ pullback.fst p i = j := pullback.lift_fst ..
  have hm₂ : m ≫ pullback.snd p i = q ≫ c := pullback.lift_snd ..
  let u : (pullback p (c ≫ i) : Scheme) ⟶ T ⨯ P := prod.lift q (m ≫ e.hom ≫ prod.snd)
  let d : T ⨯ P ⟶ S ⨯ P := prod.lift (prod.fst ≫ c) prod.snd
  have hd₁ : d ≫ prod.fst = prod.fst ≫ c := prod.lift_fst ..
  have hd₂ : d ≫ prod.snd = prod.snd := prod.lift_snd ..
  have hei : e.inv ≫ pullback.snd p i = prod.fst := by rw [← he,Iso.inv_hom_id_assoc]
  let v : T ⨯ P ⟶ (pullback p (c ≫ i) : Scheme) :=
    pullback.lift (d ≫ e.inv ≫ pullback.fst p i) prod.fst (by
      rw [Category.assoc,Category.assoc,pullback.condition,← Category.assoc e.inv,hei,
        ← Category.assoc d,hd₁,Category.assoc])
  have hu₁ : u ≫ prod.fst = q := prod.lift_fst ..
  have hu₂ : u ≫ prod.snd = m ≫ e.hom ≫ prod.snd := prod.lift_snd ..
  have hv₁ : v ≫ j = d ≫ e.inv ≫ pullback.fst p i := pullback.lift_fst ..
  have hv₂ : v ≫ q = prod.fst := pullback.lift_snd ..
  have hud : u ≫ d = m ≫ e.hom := by
    apply prod.hom_ext
    · rw [Category.assoc,hd₁,← Category.assoc,hu₁,Category.assoc,he,hm₂]
    · rw [Category.assoc,hd₂,hu₂,Category.assoc]
  have hvm : v ≫ m = d ≫ e.inv := by
    apply pullback.hom_ext
    · rw [Category.assoc,hm₁,hv₁,Category.assoc]
    · rw [Category.assoc,hm₂,← Category.assoc,hv₂,Category.assoc,hei,hd₁]
  refine ⟨⟨u,v,?_,?_⟩,hu₁⟩
  · apply pullback.hom_ext
    · change (u ≫ v) ≫ j = (𝟙 _) ≫ j
      rw [Category.assoc,hv₁,← Category.assoc,hud,Category.assoc,Iso.hom_inv_id_assoc,hm₁,Category.id_comp]
    · change (u ≫ v) ≫ q = (𝟙 _) ≫ q
      rw [Category.assoc,hv₂,hu₁,Category.id_comp]
  · apply prod.hom_ext
    · rw [Category.assoc,hu₁,hv₂,Category.id_comp]
    · rw [Category.assoc,hu₂,← Category.assoc,hvm,Category.assoc,Iso.inv_hom_id_assoc,hd₂,Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
theorem nested_fibre_product {X B D S : Scheme.{0}} (p : X ⟶ B) (a : D ⟶ B) (b : S ⟶ D) :
    ∃ e : (pullback (pullback.snd p a) b : Scheme) ≅ (pullback p (b ≫ a) : Scheme),
      e.hom ≫ pullback.snd p (b ≫ a) = pullback.snd (pullback.snd p a) b := by
  let sq := (IsPullback.of_hasPullback (pullback.snd p a) b).paste_horiz
    (IsPullback.of_hasPullback p a)
  exact ⟨sq.isoPullback,sq.isoPullback_hom_snd⟩

end DML.Ramification
