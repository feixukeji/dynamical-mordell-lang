import FiniteFlatDegreeComposition
import ProductCriticalMap

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification

set_option backward.isDefEq.respectTransparency false in
theorem product_cover_degree {K : Type} [Field K]
    {A B : Scheme.{0}} [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B]
    (π : A ⟶ Sp K) (ρ : B ⟶ Sp K)
    [AlgebraicGeometry.IsIntegral (pullback π ρ : Scheme)]
    (f : A ⟶ A) [IsFinite f] [IsDominant f] [Flat f] [LocallyOfFinitePresentation f]
    (g : B ⟶ B) [IsFinite g] [IsDominant g] [Flat g] [LocallyOfFinitePresentation g]
    (hf : f ≫ π = π) (hg : g ≫ ρ = ρ) :
    ∃ (_ : IsDominant (productMap π ρ f g hf hg)),
      coverDegree (productMap π ρ f g hf hg) = coverDegree f * coverDegree g := by
  let u := leftMap π ρ f hf
  let v := rightMap π ρ g hg
  have sq := left_square π ρ f hf
  have sq' := right_square π ρ g hg
  have : AlgebraicGeometry.Surjective f :=
    surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  have : AlgebraicGeometry.Surjective g :=
    surjective_of_isDominant_of_isClosed_range g g.isClosedMap.isClosed_range
  have : AlgebraicGeometry.Surjective u := MorphismProperty.of_isPullback sq.flip inferInstance
  have : AlgebraicGeometry.Surjective v := MorphismProperty.of_isPullback sq'.flip inferInstance
  have : IsDominant u := ⟨u.surjective.denseRange⟩
  have : IsDominant v := ⟨v.surjective.denseRange⟩
  have : IsFinite u := MorphismProperty.of_isPullback sq.flip inferInstance
  have : IsFinite v := MorphismProperty.of_isPullback sq'.flip inferInstance
  have : Flat u := MorphismProperty.of_isPullback sq.flip inferInstance
  have : Flat v := MorphismProperty.of_isPullback sq'.flip inferInstance
  have : LocallyOfFinitePresentation u := MorphismProperty.of_isPullback sq.flip inferInstance
  have : LocallyOfFinitePresentation v := MorphismProperty.of_isPullback sq'.flip inferInstance
  let x := genericPoint (pullback π ρ : Scheme)
  have hdu : coverDegree u = coverDegree f := by
    rw [← rank_eq_degree u x,Scheme.Hom.finrank_of_isPullback _ _ _ _ sq.flip,rank_eq_degree]
  have hdv : coverDegree v = coverDegree g := by
    rw [← rank_eq_degree v x,Scheme.Hom.finrank_of_isPullback _ _ _ _ sq'.flip,rank_eq_degree]
  change ∃ (_ : IsDominant (u ≫ v)), _
  exact ⟨inferInstance,(finite_flat_degree_comp u v).trans (by rw [hdu,hdv])⟩

end DML.Product
