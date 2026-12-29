import GeomIntegralFieldReflection

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false in
theorem geometricallyIntegral_of_source_iso {S X Y : Scheme.{0}}
    (f : X ⟶ S) (g : Y ⟶ S) (e : X ≅ Y) (he : e.hom ≫ g = f)
    [GeometricallyIntegral f] : GeometricallyIntegral g := by
  constructor
  intro K _ y Z fst snd sq
  have hi : e.inv ≫ f = g := by rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have sq' : IsPullback (fst ≫ e.inv) snd f y := by
    exact sq.of_iso (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simpa using hi.symm) (by simp)
  exact GeometricallyIntegral.geometrically_isIntegral _ _ _ sq'

end DML.Product
