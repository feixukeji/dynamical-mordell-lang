module
public import CurveNormalization

@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta.Geometry

theorem CurveModel.fractions {K : Type} [Field K] {X : Scheme.{0}}
    {π : X ⟶ Sp K} {x : X} (c : CurveModel π x) (z : c.C) (r : c.C.Os z) :
    ∃ a b : X.Os (c.map z), c.map.mapOs z b ≠ 0 ∧
      r * c.map.mapOs z b = c.map.mapOs z a := by
  classical
  have : AlgebraicGeometry.IsIntegral (locus x) := inferInstance
  have := c.birat.isDominant
  obtain ⟨w,hw⟩ := c.birat.bijective_mapFn.surjective (c.C.toFn z r)
  obtain ⟨a',b',hb',he⟩ := IsFractionRing.div_surjective ((locus x).Os (c.j z)) w
  rw [(locus x).algebraMap_fn] at he
  obtain ⟨a,ha⟩ := (incl x).stalkMap_surjective (c.j z) a'
  obtain ⟨b,hb⟩ := (incl x).stalkMap_surjective (c.j z) b'
  change X.Os (c.map z) at a b
  change (incl x).mapOs (c.j z) a = a' at ha
  change (incl x).mapOs (c.j z) b = b' at hb
  have hne : (locus x).toFn (c.j z) b' ≠ 0 :=
    (map_ne_zero_iff _ ((locus x).toFn_injective _)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hb')
  have he' := (div_eq_iff hne).mp he
  have hmap (v : X.Os (c.map z)) :
      c.map.mapOs z v = c.j.mapOs z ((incl x).mapOs (c.j z) v) := by
    change (c.j ≫ incl x).mapOs z v = _
    erw [Scheme.Hom.comp_mapOs]
    rfl
  refine ⟨a,b,?_,?_⟩
  · intro h
    apply hne
    rw [← hb]
    apply c.birat.bijective_mapFn.injective
    rw [c.j.mapFn_toFn, ← hmap, h, map_zero, map_zero]
  · apply c.C.toFn_injective z
    rw [map_mul, hmap, hmap, ha, hb, ← c.j.mapFn_toFn, ← c.j.mapFn_toFn,
      ← hw, ← map_mul, he']

end DML.Ramification
