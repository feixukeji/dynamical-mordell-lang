import EllipticRuledCoverMap

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence DML.ProjectivePlane

set_option backward.isDefEq.respectTransparency false in
theorem trivial_cover_refine {K : Type} [Field K] {X B D T : Scheme.{0}}
    (ρ : B ⟶ Sp K) (p : X ⟶ B) (a : D ⟶ B) (c : T ⟶ D)
    (E : (pullback p a : Scheme) ≅ (pullback (a ≫ ρ) (lineBase K) : Scheme))
    (hE : E.hom ≫ pullback.fst (a ≫ ρ) (lineBase K) = pullback.snd p a) :
    ∃ E' : (pullback p (c ≫ a) : Scheme) ≅ (pullback ((c ≫ a) ≫ ρ) (lineBase K) : Scheme),
      E'.hom ≫ pullback.fst ((c ≫ a) ≫ ρ) (lineBase K) = pullback.snd p (c ≫ a) := by
  let δ := a ≫ ρ
  let τ := (c ≫ a) ≫ ρ
  let q := pullback.snd p (c ≫ a)
  let j := pullback.fst p (c ≫ a)
  let m := pullback.lift j (q ≫ c) (by rw [Category.assoc]; exact pullback.condition)
  have hm₁ : m ≫ pullback.fst p a = j := pullback.lift_fst ..
  have hm₂ : m ≫ pullback.snd p a = q ≫ c := pullback.lift_snd ..
  have hmc : IsPullback m q (pullback.snd p a) c :=
    IsPullback.of_right (by rw [hm₁]; exact .of_hasPullback ..) hm₂ (.of_hasPullback ..)
  have hec : IsPullback E.hom (pullback.snd p a) (pullback.fst δ (lineBase K)) (𝟙 D) :=
    IsPullback.of_horiz_isIso ⟨by rw [hE,Category.comp_id]⟩
  have hw := hmc.paste_horiz hec
  let b := m ≫ E.hom
  have hwb : IsPullback b q (pullback.fst δ (lineBase K)) c := by
    rw [Category.comp_id] at hw
    exact hw
  have sq := hwb.paste_horiz (IsPullback.of_hasPullback δ (lineBase K)).flip
  have hsq : IsPullback (b ≫ pullback.snd δ (lineBase K)) q (lineBase K) τ := by
    rw [Category.assoc]
    exact sq
  let e' := hsq.flip.isoPullback
  exact ⟨e',hsq.flip.isoPullback_hom_fst⟩

end DML.Ramification
