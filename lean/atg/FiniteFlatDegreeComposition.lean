import FibrationDegreeProduct
import CanonicalCurveEtale

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem finite_flat_degree_comp {A B C : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B] [AlgebraicGeometry.IsIntegral C]
    (f : A ⟶ B) [IsFinite f] [Flat f] [IsDominant f] [LocallyOfFinitePresentation f]
    (g : B ⟶ C) [IsFinite g] [Flat g] [IsDominant g] [LocallyOfFinitePresentation g] :
    coverDegree (f ≫ g) = coverDegree f * coverDegree g := by
  have hh := Scheme.Hom.finrank_comp f g (genericPoint C)
    (fun t _ => rank_eq_degree f t)
  rw [rank_eq_degree,rank_eq_degree] at hh
  exact hh.trans (Nat.mul_comm ..)

theorem finite_flat_degree_semiconj {A B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B]
    (j : A ⟶ B) [IsFinite j] [Flat j] [IsDominant j] [LocallyOfFinitePresentation j]
    (f : B ⟶ B) [IsFinite f] [Flat f] [IsDominant f] [LocallyOfFinitePresentation f]
    (g : A ⟶ A) [IsFinite g] [Flat g] [IsDominant g] [LocallyOfFinitePresentation g]
    (h : g ≫ j = j ≫ f) : coverDegree g = coverDegree f := by
  have hh := finite_flat_degree_comp g j
  rw [← rank_eq_degree (g ≫ j) (genericPoint B),h,rank_eq_degree,finite_flat_degree_comp j f] at hh
  have hj := finite_cover_degree_pos j
  nlinarith

end DML.Ramification
