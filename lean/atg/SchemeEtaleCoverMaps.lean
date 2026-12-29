import GeneralSchemeEtaleLift

noncomputable section
namespace DML.Elliptic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence

theorem exists_hom_translation_scheme {K : Type} [Field K]
    (G H : AGp (Sp K)) (hG : G.Good) [IsProper G.alg.π]
    (f : G.alg.X ⟶ H.alg.X) (hf : f ≫ H.alg.π = G.alg.π) :
    ∃ (g : G ⟶ H) (b : H.ratPt),
      g.alg.hom ≫ (H.ratTranslation b).hom = f := by
  obtain ⟨g,b,hb⟩ := exists_hom_translation G H hG (⟨f,hf⟩ : G.alg ⟶ H.alg)
  exact ⟨g,b,congrArg SFT.Hom.hom hb⟩

theorem scheme_etale_cover_maps_lift {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {G H : AGp (Sp K)} (hG : G.Good) (hH : H.Good)
    [IsProper G.alg.π] [IsProper H.alg.π]
    (a : G.alg.X ⟶ H.alg.X) (ha : a ≫ H.alg.π = G.alg.π)
    [IsFinite a] [Etale a] [AlgebraicGeometry.Surjective a]
    (f : H.alg.X ⟶ H.alg.X) (hf : f ≫ H.alg.π = H.alg.π) :
    ∃ n : ℕ, 0 < n ∧ ∃ b : H.alg.X ⟶ G.alg.X, ∃ F : H.alg.X ⟶ H.alg.X,
      b ≫ a = (n : H.End).alg.hom ∧
      IsFinite (n : H.End).alg.hom ∧ Etale (n : H.End).alg.hom ∧
      AlgebraicGeometry.Surjective (n : H.End).alg.hom ∧
      F ≫ (n : H.End).alg.hom = (n : H.End).alg.hom ≫ f := by
  obtain ⟨n,hn,b,F,hb,hfin,het,hsur,hF⟩ :=
    general_scheme_etale_lift hG hH (⟨a,ha⟩ : G.alg ⟶ H.alg) (⟨f,hf⟩ : H.alg ⟶ H.alg)
  exact ⟨n,hn,b,F,hb,hfin,het,hsur,hF⟩

end DML.Elliptic
