import SchemeEtaleCoverLift

noncomputable section
namespace DML.Elliptic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
theorem general_scheme_etale_lift {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {G H : AGp (Sp K)} (hG : G.Good) (hH : H.Good)
    [IsProper G.alg.π] [IsProper H.alg.π]
    (a : G.alg ⟶ H.alg) [IsFinite a.hom] [Etale a.hom]
    [AlgebraicGeometry.Surjective a.hom] (f : H.alg ⟶ H.alg) :
    ∃ n : ℕ, 0 < n ∧ ∃ b : H.alg.X ⟶ G.alg.X, ∃ F : H.alg.X ⟶ H.alg.X,
      b ≫ a.hom = (n : H.End).alg.hom ∧
      IsFinite (n : H.End).alg.hom ∧ Etale (n : H.End).alg.hom ∧
      AlgebraicGeometry.Surjective (n : H.End).alg.hom ∧
      F ≫ (n : H.End).alg.hom = (n : H.End).alg.hom ≫ f.hom := by
  classical
  obtain ⟨u,t,hu⟩ := exists_hom_translation G H hG a
  obtain ⟨v,s,hv⟩ := exists_hom_translation H H hH f
  have hu' : u.alg = a ≫ H.ratTranslation (-t) := by
    rw [← hu,Category.assoc,← H.ratTranslation_add,add_neg_cancel,
      H.ratTranslation_zero,Category.comp_id]
  have hu'' : u.alg.hom = a.hom ≫ (H.ratTranslation (-t)).hom := by
    rw [hu',SFT.comp_hom]
  have : IsIso (H.ratTranslation (-t)).hom := inferInstance
  have : IsFinite u.alg.hom := by rw [hu'']; infer_instance
  have : Etale u.alg.hom := by rw [hu'']; infer_instance
  have : AlgebraicGeometry.Surjective u.alg.hom := by rw [hu'']; infer_instance
  obtain ⟨n,hn,b,hb,hb'⟩ := good_isogeny_dominates_division hG u
  obtain ⟨c,hc,hc'⟩ := translated_division_lift H hH (𝟙 H) (-t) hn
  have hc'' : (H.ratTranslation c).hom ≫ (n : H.End).alg.hom =
      (n : H.End).alg.hom ≫ (H.ratTranslation (-t)).hom := by
    have hh := congrArg SFT.Hom.hom hc'
    simpa only [AGp.id_alg,SFT.comp_hom,Category.id_comp] using hh
  have hs : IsFinite (n : H.End).alg.hom ∧ Etale (n : H.End).alg.hom ∧
      AlgebraicGeometry.Surjective (n : H.End).alg.hom := hH.division (Nat.cast_ne_zero.mpr hn.ne')
  obtain ⟨d,hd,hd'⟩ := translated_division_lift H hH v s hn
  refine ⟨n,hn,(H.ratTranslation c).hom ≫ b,(v.alg ≫ H.ratTranslation d).hom,
    ?_,hs.1,hs.2.1,hs.2.2,?_⟩
  · have ha : a.hom = (AGp.Hom.alg u).hom ≫ (H.ratTranslation t).hom := by
      simpa only [SFT.comp_hom] using (congrArg SFT.Hom.hom hu).symm
    calc
      ((H.ratTranslation c).hom ≫ b) ≫ a.hom =
          ((H.ratTranslation c).hom ≫ (b ≫ (AGp.Hom.alg u).hom)) ≫
            (H.ratTranslation t).hom := by rw [ha]; simp only [Category.assoc]
      _ = ((H.ratTranslation c).hom ≫ (n : H.End).alg.hom) ≫
          (H.ratTranslation t).hom := by rw [hb']
      _ = _ := by
        rw [hc'',Category.assoc,← SFT.comp_hom (H.ratTranslation (-t))
          (H.ratTranslation t),← H.ratTranslation_add,neg_add_cancel,
          H.ratTranslation_zero,SFT.id_hom,Category.comp_id]
  · have hh := congrArg SFT.Hom.hom hd'
    have hvh := congrArg SFT.Hom.hom hv
    simp only [SFT.comp_hom] at hh hvh
    rw [hvh] at hh
    simpa only [SFT.comp_hom] using hh

end DML.Elliptic
