import GoodIsogenyDivision

noncomputable section
namespace DML.Elliptic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence

theorem finite_etale_group_cover_lift {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {G H : AGp (Sp K)} (hG : G.Good) (hH : H.Good) (a : G ⟶ H)
    [IsFinite a.alg.hom] [Etale a.alg.hom] [AlgebraicGeometry.Surjective a.alg.hom]
    (g : H ⟶ H) (t : H.ratPt) :
    ∃ n : ℕ, 0 < n ∧ ∃ b : H.alg.X ⟶ G.alg.X,
      a.alg.hom ≫ b = (n : G.End).alg.hom ∧
      b ≫ a.alg.hom = (n : H.End).alg.hom ∧
      IsFinite (n : H.End).alg.hom ∧ Etale (n : H.End).alg.hom ∧
      ∃ c : H.ratPt, n • c = t ∧
        (g.alg ≫ H.ratTranslation c) ≫ (n : H.End).alg =
          (n : H.End).alg ≫ (g.alg ≫ H.ratTranslation t) := by
  obtain ⟨n,hn,b,hb,hb'⟩ := good_isogeny_dominates_division hG a
  obtain ⟨c,hc,hc'⟩ := translated_division_lift H hH g t hn
  exact ⟨n,hn,b,hb,hb',(hH.division (Nat.cast_ne_zero.mpr hn.ne')).1,
    (hH.division (Nat.cast_ne_zero.mpr hn.ne')).2.1,c,hc,hc'⟩

end DML.Elliptic
