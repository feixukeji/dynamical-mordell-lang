import OAI.NumberTheory.Transcendence.MixedTate.AV.Division

noncomputable section
namespace DML.Elliptic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence

set_option backward.isDefEq.respectTransparency false in
theorem group_division_lift {K : Type} [Field K] [CharZero K]
    (G : AGp (Sp K)) (hG : G.Good) (g : G ⟶ G) {n : ℕ} (hn : 0 < n) :
    IsFinite (n : G.End).alg.hom ∧ Etale (n : G.End).alg.hom ∧
      AlgebraicGeometry.Surjective (n : G.End).alg.hom ∧
      g.alg.hom ≫ (n : G.End).alg.hom = (n : G.End).alg.hom ≫ g.alg.hom := by
  obtain ⟨hf,he,hs⟩ := hG.division (Nat.cast_ne_zero.mpr hn.ne')
  have hc : g ≫ (n : G.End) = (n : G.End) ≫ g := by
    rw [AGp.end_natCast, Preadditive.comp_nsmul, Preadditive.nsmul_comp,
      Category.comp_id, Category.id_comp]
  have hh := congrArg (fun f : G ⟶ G => f.alg.hom) hc
  refine ⟨hf,he,hs,?_⟩
  simpa only [AGp.comp_alg, SFT.comp_hom] using hh

end DML.Elliptic
