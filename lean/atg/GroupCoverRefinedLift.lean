import SchemeEtaleCoverOver
import TrivialCoverRefinement

noncomputable section
namespace DML.Elliptic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification DML.ProjectivePlane

set_option backward.isDefEq.respectTransparency false in
theorem group_cover_refined_lift {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {D B : AGp (Sp K)} (hD : D.Good) (hB : B.Good)
    [IsProper D.alg.π] [IsProper B.alg.π] {X : Scheme.{0}}
    (p : X ⟶ B.alg.X)
    (a : D.alg.X ⟶ B.alg.X) [IsFinite a] [Etale a] [AlgebraicGeometry.Surjective a]
    (ha : a ≫ B.alg.π = D.alg.π)
    (g : B.alg.X ⟶ B.alg.X) (hg : g ≫ B.alg.π = B.alg.π)
    (E : (pullback p a : Scheme) ≅ (pullback (a ≫ B.alg.π) (lineBase K) : Scheme))
    (hE : E.hom ≫ pullback.fst (a ≫ B.alg.π) (lineBase K) = pullback.snd p a) :
    ∃ a' : B.alg.X ⟶ B.alg.X,
      IsFinite a' ∧ Etale a' ∧ AlgebraicGeometry.Surjective a' ∧ a' ≫ B.alg.π = B.alg.π ∧
      ∃ E' : (pullback p a' : Scheme) ≅ (pullback (a' ≫ B.alg.π) (lineBase K) : Scheme),
        E'.hom ≫ pullback.fst (a' ≫ B.alg.π) (lineBase K) = pullback.snd p a' ∧
        ∃ G : B.alg.X ⟶ B.alg.X, G ≫ a' = a' ≫ g := by
  obtain ⟨n,hn,b,G,hb,hG,hba,hfin,het,hsur,hcomm⟩ :=
    scheme_etale_cover_over_lift hD hB a ha g hg
  obtain ⟨E',he'⟩ := trivial_cover_refine B.alg.π p a b E hE
  let a' := b ≫ a
  have hh : a' ≫ B.alg.π = B.alg.π := by rw [Category.assoc,ha,hb]
  refine ⟨a',?_,?_,?_,hh,E',he',G,?_⟩
  · rw [show a' = (n : B.End).alg.hom from hba]; exact hfin
  · rw [show a' = (n : B.End).alg.hom from hba]; exact het
  · rw [show a' = (n : B.End).alg.hom from hba]; exact hsur
  · rw [show a' = (n : B.End).alg.hom from hba]; exact hcomm

end DML.Elliptic
