import UnequalDegreeProductField

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set

theorem integral_of_flat_surjective {X Y : Scheme.{0}} (f : X ⟶ Y)
    [Flat f] [AlgebraicGeometry.Surjective f] [AlgebraicGeometry.IsIntegral X] :
    AlgebraicGeometry.IsIntegral Y := by
  have : IrreducibleSpace Y := (AlgebraicGeometry.Surjective.surj (f := f)).irreducibleSpace f.continuous
  have hred (y : Y) : _root_.IsReduced (Y.Os y) := by
    obtain ⟨x,hx⟩ := (AlgebraicGeometry.Surjective.surj (f := f)) y
    have hi : Function.Injective (f.mapOs x) := (f.faithfullyFlat_mapOs x).injective
    rw [← hx]
    exact isReduced_of_injective (f.mapOs x) hi
  have : AlgebraicGeometry.IsReduced Y := @isReduced_of_isReduced_stalk Y hred
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

end DML.Product
