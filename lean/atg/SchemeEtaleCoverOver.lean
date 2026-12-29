import SchemeEtaleCoverMaps

noncomputable section
namespace DML.Elliptic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence

theorem scheme_etale_cover_over_lift {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {G H : AGp (Sp K)} (hG : G.Good) (hH : H.Good)
    [IsProper G.alg.π] [IsProper H.alg.π]
    (a : G.alg.X ⟶ H.alg.X) (ha : a ≫ H.alg.π = G.alg.π)
    [IsFinite a] [Etale a] [AlgebraicGeometry.Surjective a]
    (f : H.alg.X ⟶ H.alg.X) (hf : f ≫ H.alg.π = H.alg.π) :
    ∃ n : ℕ, 0 < n ∧ ∃ b : H.alg.X ⟶ G.alg.X, ∃ F : H.alg.X ⟶ H.alg.X,
      b ≫ G.alg.π = H.alg.π ∧ F ≫ H.alg.π = H.alg.π ∧
      b ≫ a = (n : H.End).alg.hom ∧
      IsFinite (n : H.End).alg.hom ∧ Etale (n : H.End).alg.hom ∧
      AlgebraicGeometry.Surjective (n : H.End).alg.hom ∧
      F ≫ (n : H.End).alg.hom = (n : H.End).alg.hom ≫ f := by
  obtain ⟨n,hn,b,F,hb,hfin,het,hsur,hF⟩ := scheme_etale_cover_maps_lift hG hH a ha f hf
  have hm : (n : H.End).alg.hom ≫ H.alg.π = H.alg.π := (n : H.End).alg.over
  have hb' : b ≫ G.alg.π = H.alg.π := by
    rw [← ha, ← Category.assoc, hb, hm]
  have hF' : F ≫ H.alg.π = H.alg.π := by
    calc
      _ = F ≫ ((n : H.End).alg.hom ≫ H.alg.π) := by rw [hm]
      _ = _ := by rw [← Category.assoc,hF,Category.assoc,hf,hm]
  exact ⟨n,hn,b,F,hb',hF',hb,hfin,het,hsur,hF⟩

end DML.Elliptic
