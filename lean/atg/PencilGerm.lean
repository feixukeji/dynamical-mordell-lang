module
public import ProjectionForms
public import FixedGerm
import OAI.NumberTheory.Transcendence.Geo.Cycle.Family

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory DML.Ramification

private theorem mapOs'_raw {X Y : Scheme.{0}} (f : X ⟶ Y) (x : X) (y : Y)
    (h : f x = y) (s : Y.Raw) : f.mapOs' x y h (s y) = f.rawMap s x := by
  subst y
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem germ_base {K : Type} [Field K] (f : space K ⟶ space K)
    (hf : f ≫ base K = base K) (p : space K) (hfix : f p = p) (c : K) :
    germ f p hfix ((base K).spOs p c) = (base K).spOs p c := by
  unfold germ
  rw [Scheme.Hom.spOs_apply, mapOs'_raw]
  rw [Scheme.Hom.spCoord_def, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, hf]

set_option backward.isDefEq.respectTransparency false in
theorem germ_injective {K : Type} [Field K] (f : space K ⟶ space K)
    [IsDominant f] (p : space K) (hfix : f p = p) :
    Function.Injective (germ f p hfix) := by
  have := integral K
  have := IsProjective.isProper (base K)
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (base K)
  have : QuasiCompact f := inferInstance
  have hin := f.injective_mapOs_of_dominant p
  unfold germ
  have aux {X Y : Scheme.{0}} (g : X ⟶ Y) (x : X) (y : Y) (h : g x = y)
      (hi : Function.Injective (g.mapOs x)) : Function.Injective (g.mapOs' x y h) := by
    subst y
    exact hi
  exact aux f p p hfix hin

set_option backward.isDefEq.respectTransparency false in
theorem linearSection_stalk_add_smul {K : Type} [Field K] (p : space K)
    (a b : Fin 3 → K) (α β : K) :
    linearSection (α • a + β • b) p =
      (base K).spOs p α * linearSection a p + (base K).spOs p β * linearSection b p := by
  classical
  have he : linearSection (α • a + β • b) =
      (base K).spCoord α * linearSection a + (base K).spCoord β * linearSection b := by
    simp only [linearSection, DML.Equations.combination, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, mul_assoc,
      Finset.mul_sum]
  rw [he]
  rfl

end DML.ProjectivePlane
