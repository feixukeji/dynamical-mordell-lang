import ProperGroupTranslation

noncomputable section
namespace DML.Elliptic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
theorem scheme_etale_cover_lift {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {G H : AGp (Sp K)} (hG : G.Good) (hH : H.Good)
    [IsProper H.alg.π] (a : G ⟶ H)
    [IsFinite a.alg.hom] [Etale a.alg.hom] [AlgebraicGeometry.Surjective a.alg.hom]
    (f : H.alg ⟶ H.alg) :
    ∃ n : ℕ, 0 < n ∧ ∃ b : H.alg.X ⟶ G.alg.X, ∃ F : H.alg.X ⟶ H.alg.X,
      a.alg.hom ≫ b = (n : G.End).alg.hom ∧
      b ≫ a.alg.hom = (n : H.End).alg.hom ∧
      IsFinite (n : H.End).alg.hom ∧ Etale (n : H.End).alg.hom ∧
      AlgebraicGeometry.Surjective (n : H.End).alg.hom ∧
      F ≫ (n : H.End).alg.hom = (n : H.End).alg.hom ≫ f.hom := by
  obtain ⟨g,t,ht⟩ := exists_hom_translation H H hH f
  obtain ⟨n,hn,b,c,hb,hb',hc,hc'⟩ :
      ∃ n : ℕ, 0 < n ∧ ∃ b : H.alg.X ⟶ G.alg.X, ∃ c : H.ratPt,
        a.alg.hom ≫ b = (n : G.End).alg.hom ∧
        b ≫ a.alg.hom = (n : H.End).alg.hom ∧ n • c = t ∧
        (g.alg ≫ H.ratTranslation c) ≫ (n : H.End).alg =
          (n : H.End).alg ≫ (g.alg ≫ H.ratTranslation t) := by
    obtain ⟨n,hn,b,hb,hb',_,_,c,hc,hc'⟩ :=
      finite_etale_group_cover_lift hG hH a g t
    exact ⟨n,hn,b,c,hb,hb',hc,hc'⟩
  have hn' := hH.division (Nat.cast_ne_zero.mpr hn.ne')
  refine ⟨n,hn,b,(g.alg ≫ H.ratTranslation c).hom,hb,hb',hn'.1,hn'.2.1,hn'.2.2,?_⟩
  have hh := congrArg SFT.Hom.hom hc'
  rw [SFT.comp_hom,SFT.comp_hom,ht] at hh
  exact hh

end DML.Elliptic
