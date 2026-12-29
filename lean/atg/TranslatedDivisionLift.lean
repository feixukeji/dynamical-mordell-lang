import GroupDivisionLift

noncomputable section
namespace DML.Elliptic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem translated_division_lift {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (G : AGp (Sp K)) (hG : G.Good) (g : G ⟶ G) (b : G.ratPt) {n : ℕ} (hn : 0 < n) :
    ∃ c : G.ratPt, n • c = b ∧
      (g.alg ≫ G.ratTranslation c) ≫ (n : G.End).alg =
        (n : G.End).alg ≫ (g.alg ≫ G.ratTranslation b) := by
  classical
  obtain ⟨hf,he,hs⟩ := hG.division (Nat.cast_ne_zero.mpr hn.ne')
  have := hs
  let s : (Sp K).pt K := Sp.pt (.id K)
  obtain ⟨c,hc⟩ := (n : G.End).ac_surjective s b
  have hc' : n • c = b := by simpa only [AGp.natCast_pt, AddMonoidHom.nsmul_apply,
    AddMonoidHom.id_apply] using hc
  refine ⟨c,hc',?_⟩
  have hcomm : G.ratTranslation c ≫ (n : G.End).alg =
      (n : G.End).alg ≫ G.ratTranslation b := by
    apply G.act_ext G
    intro R _ t x
    simp only [AGp.act_comp, AGp.act_ratTranslation, AGp.act_alg, AGp.natCast_pt,
      AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply, nsmul_add]
    rw [← (G.ratMap t).map_nsmul, hc']
  rw [Category.assoc,hcomm,← Category.assoc]
  have hh := (group_division_lift G hG g hn).2.2.2
  apply SFT.Hom.ext
  rw [SFT.comp_hom,SFT.comp_hom,SFT.comp_hom,SFT.comp_hom]
  rw [← Category.assoc,hh,Category.assoc]

end DML.Elliptic
