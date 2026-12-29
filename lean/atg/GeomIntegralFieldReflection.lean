import GeomFieldDescent

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem geometricallyIntegral_of_field_basechange {F K : Type}
    [Field F] [Field K] [Algebra F K] {Z : Scheme.{0}} (q : Z ⟶ Sp F)
    [GeometricallyIntegral (pullback.snd q (Sp.map (algebraMap F K)))] :
    GeometricallyIntegral q := by
  rw [GeometricallyIntegral.eq_geometrically,
    geometrically_iff_of_commRing]
  intro E _ _ Y fst snd sq
  obtain ⟨M,_,_,⟨k⟩,⟨e⟩⟩ := field_amalgam (F := F) (K := K) (E := E)
  have h : Sp.map k.toRingHom ≫ Sp.map (algebraMap F K) =
      Sp.map e.toRingHom ≫ Sp.map (algebraMap F E) := by
    rw [← Sp.map_comp, ← Sp.map_comp]
    congr 1
    ext x
    exact (k.commutes x).trans (e.commutes x).symm
  have : AlgebraicGeometry.IsIntegral (pullback q (Sp.map (algebraMap F E)) : Scheme) :=
    integral_after_common_field q _ _ _ _ h
  have hi : AlgebraicGeometry.IsIntegral
      (pullback q (Spec.map (CommRingCat.ofHom (algebraMap F E))) : Scheme) := by
    change AlgebraicGeometry.IsIntegral (pullback q (Sp.map (algebraMap F E)) : Scheme)
    infer_instance
  exact @AlgebraicGeometry.IsIntegral.of_isIso _ _ hi sq.isoPullback.inv _

end DML.Product
