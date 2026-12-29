import IsogenyDominatesDivision

noncomputable section
namespace DML.Elliptic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence

theorem good_isogeny_dominates_division {K : Type} [Field K] [IsAlgClosed K]
    {G H : AGp (Sp K)} (hG : G.Good) (a : G ⟶ H)
    [IsFinite a.alg.hom] [Etale a.alg.hom] [AlgebraicGeometry.Surjective a.alg.hom] :
    ∃ n : ℕ, 0 < n ∧ ∃ b : H.alg.X ⟶ G.alg.X,
      a.alg.hom ≫ b = (n : G.End).alg.hom ∧ b ≫ a.alg.hom = (n : H.End).alg.hom := by
  have : Smooth G.alg.π := hG.smooth
  have : AlgebraicGeometry.IsReduced G.alg.X := Smooth.isReduced G.alg.π
  have : Smooth (pullback.fst a.alg.hom a.alg.hom) := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback a.alg.hom a.alg.hom).flip inferInstance
  have : AlgebraicGeometry.IsReduced (pullback a.alg.hom a.alg.hom : Scheme) :=
    Smooth.isReduced (pullback.fst a.alg.hom a.alg.hom)
  exact isogeny_dominates_division a

end DML.Elliptic
