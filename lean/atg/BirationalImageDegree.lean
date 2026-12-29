module
public import GenericDegree

@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta.Geometry

theorem birational_image_degree {C W Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral C] [AlgebraicGeometry.IsIntegral W]
    [AlgebraicGeometry.IsIntegral Y] (v : C ⟶ W) [IsDominant v] (hv : Birat v)
    (q : W ⟶ Y) [IsDominant q] : coverDegree (v ≫ q) = coverDegree q := by
  let _ :=  q.mapFn.toAlgebra
  let _ :=  (v ≫ q).mapFn.toAlgebra
  let L : W.Fn →ₗ[Y.Fn] C.Fn :=
    { toFun := v.mapFn
      map_add' := v.mapFn.map_add
      map_smul' := by
        intro r w
        change v.mapFn (q.mapFn r * w) = (v ≫ q).mapFn r * v.mapFn w
        rw [map_mul, Scheme.Hom.mapFn_comp]
        rfl }
  have hb : Function.Bijective L := hv.bijective_mapFn
  exact (LinearEquiv.ofBijective L hb).finrank_eq.symm

theorem birat_of_factor {C W Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral C] [AlgebraicGeometry.IsIntegral W]
    [AlgebraicGeometry.IsIntegral Y] (v : C ⟶ W) [IsFinite v] [IsDominant v]
    (q : W ⟶ Y) [IsDominant q] (h : Birat (v ≫ q)) : Birat v := by
  apply birat_iff_bijective_mapFn.mpr
  refine ⟨v.mapFn.injective,?_⟩
  intro z
  obtain ⟨y,hy⟩ := h.bijective_mapFn.2 z
  refine ⟨q.mapFn y,?_⟩
  rw [Scheme.Hom.mapFn_comp] at hy
  exact hy

end DML.Ramification
