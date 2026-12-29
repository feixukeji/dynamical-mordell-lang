module
public import CurveNormalization
public import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta.Geometry

theorem flat_curve_target {K : Type} [Field K] {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {π : Y ⟶ Sp K} (h : SmoothN π 1) (f : X ⟶ Y) [IsDominant f] : Flat f := by
  apply Flat.of_stalkMap
  intro z
  change (f.mapOs z).Flat
  have : ValuationRing (Y.Os (f z)) := curve_valuation h (f z)
  have hinj : Function.Injective (f.mapOs z) := by
    intro a b hab
    apply (Y.toFn_injective (f z))
    apply (f.mapFn.injective)
    rw [f.mapFn_toFn, f.mapFn_toFn, hab]
  let _ := (f.mapOs z).toAlgebra
  have : Module.IsTorsionFree (Y.Os (f z)) (X.Os z) := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro r m hm
    change (f.mapOs z) r * m = 0 at hm
    rcases mul_eq_zero.mp hm with hr | hm
    · exact Or.inl (hinj (hr.trans (map_zero _).symm))
    · exact Or.inr hm
  exact RingHom.flat_algebraMap_iff.mpr
    ((Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).mpr
      (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance))

end DML.Ramification
