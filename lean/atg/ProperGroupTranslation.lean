import ProperGroupPointed
import OAI.NumberTheory.Transcendence.Geo.Point.Section

noncomputable section
namespace DML.Elliptic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence

theorem translation_section {K : Type} [Field K] (H : AGp (Sp K))
    (b c : H.ratPt) :
    H.alg.sectionEquiv (H.rawEquiv _ b) ≫ H.ratTranslation c =
      H.alg.sectionEquiv (H.rawEquiv _ (b+c)) := by
  apply H.alg.sectionEquiv.symm.injective
  rw [Equiv.symm_apply_apply,SFT.sectionEquiv_symm,SFT.pt_comp,SFT.pt_sectionEquiv]
  have hh := H.act_ratTranslation c b
  change H.run (H.ratTranslation c) (H.rawEquiv _ b) = b + H.ratMap _ c at hh
  rw [AGp.ratMap_id] at hh
  have he := congrArg (H.rawEquiv _) hh
  exact (AGp.raw_run _ _).symm.trans he

theorem zero_section {K : Type} [Field K] (H : AGp (Sp K)) :
    H.alg.sectionEquiv (H.rawEquiv _ (0 : H.ratPt)) = H.zeroHom := by
  apply H.alg.sectionEquiv.symm.injective
  rw [Equiv.symm_apply_apply,SFT.sectionEquiv_symm]
  exact (AGp.zeroHom_pt (SFT.basePt (Sp.pt (.id K)))).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
theorem exists_hom_translation {K : Type} [Field K] (G H : AGp (Sp K))
    (hG : G.Good) [IsProper G.alg.π] (f : G.alg ⟶ H.alg) :
    ∃ (g : G ⟶ H) (b : H.ratPt), g.alg ≫ H.ratTranslation b = f := by
  classical
  let b : H.ratPt := (H.rawEquiv _).symm (H.alg.sectionEquiv.symm (G.zeroHom ≫ f))
  have hb : G.zeroHom ≫ f = H.alg.sectionEquiv (H.rawEquiv _ b) := by
    dsimp [b]
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  let f₀ := f ≫ H.ratTranslation (-b)
  have h0 : G.zeroHom ≫ f₀ = H.zeroHom := by
    dsimp [f₀]
    rw [← Category.assoc,hb,translation_section,add_neg_cancel,zero_section]
  let g := G.ofAlg H f₀ (pointed_is_additive G H hG f₀ h0)
  refine ⟨g,b,?_⟩
  dsimp [g]
  rw [AGp.ofAlg_alg]
  dsimp [f₀]
  rw [Category.assoc,← H.ratTranslation_add,neg_add_cancel,H.ratTranslation_zero,
    Category.comp_id]

end DML.Elliptic
