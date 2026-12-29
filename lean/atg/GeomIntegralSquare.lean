import GeomSourceIso

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem geometricallyIntegral_of_field_square {F K : Type} [Field F] [Field K] [Algebra F K]
    {X Z : Scheme.{0}} (π : X ⟶ Sp K) (q : Z ⟶ Sp F)
    (j : X ⟶ Z) (sq : IsPullback j π q (Sp.map (algebraMap F K)))
    [GeometricallyIntegral π] : GeometricallyIntegral q := by
  have : GeometricallyIntegral (pullback.snd q (Sp.map (algebraMap F K))) :=
    geometricallyIntegral_of_source_iso π (pullback.snd q (Sp.map (algebraMap F K)))
      sq.isoPullback sq.isoPullback_hom_snd
  exact geometricallyIntegral_of_field_basechange (K := K) q

end DML.Product
