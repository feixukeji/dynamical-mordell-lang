module

public import SectionForms

/-! A degree-bounded presentation of the pullback on centered
coordinates, with the same denominator for both coordinates. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes

def fieldPull (f : space K ⟶ space K) [IsDominant f] (hf : f ≫ base K = base K) :
    (space K).Fn →ₐ[K] (space K).Fn :=
  ⟨f.mapFn,fun c => by
    change f.mapFn ((base K).spFn c) = (base K).spFn c
    rw [← f.spFn_comp,hf]⟩

namespace PlaneForms
variable {f : space K ⟶ space K} {d : ℕ} (g : PlaneForms f d)
    {p : space K} {u : Axes K} (hc : u.Centered p)
    (hf : f ≫ base K = base K)

def denominator (u : Axes K) : Poly K := u.restrict (g.F u.i)

def numerator (u : Axes K) (j : Fin 2) : Poly K := u.restrict (g.subst (u.translated j))

theorem denominator_degree (u : Axes K) : (g.denominator u).totalDegree ≤ d :=
  (u.degree _).trans (g.homogeneous _).totalDegree_le

theorem numerator_degree (u : Axes K) (j : Fin 2) : (g.numerator u j).totalDegree ≤ d :=
  (u.degree _).trans (by simpa only [mul_one] using
    (g.subst_degree (u.translated_degree j)).totalDegree_le)

include hc

theorem denominator_origin (hfix : f p = p) : constantCoeff (g.denominator u) ≠ 0 := by
  apply (hc.2 _ (g.homogeneous _)).mpr
  rw [g.pull_coord,Pi.mul_apply,IsUnit.mul_iff,f.isUnit_rawMap,hfix]
  exact ⟨g.unit.isUnit.apply p,hc.1⟩

variable [IsDominant f]

theorem coordinate_formula (j : Fin 3) :
    xGen K u.i ^ d * aeval u.coords (u.restrict (g.F j)) =
      (space K).atGen g.unit.val * f.mapFn (xGen K j) :=
  (generic_value hc _ (g.homogeneous _)).symm.trans (g.generic_pull j)

theorem denominator_nonzero : aeval u.coords (g.denominator u) ≠ 0 := by
  have h := g.coordinate_formula hc u.i
  have hn : f.mapFn (xGen K u.i) ≠ 0 := (map_ne_zero_iff _ f.mapFn.injective).mpr hc.gen_ne
  exact right_ne_zero_of_mul (h.trans_ne (mul_ne_zero g.unit_ne hn))

include hf in
theorem coordinate_action (j : Fin 2) :
    fieldPull f hf (u.coords j) = aeval u.coords (g.numerator u j) /
      aeval u.coords (g.denominator u) := by
  have hdiv : aeval u.coords (u.restrict (g.F (u.idx j))) / aeval u.coords (g.denominator u) =
      f.mapFn (xGen K (u.idx j)) / f.mapFn (xGen K u.i) := by
    rw [← mul_div_mul_left _ _ (pow_ne_zero d hc.gen_ne),denominator,
      g.coordinate_formula hc,g.coordinate_formula hc,mul_div_mul_left _ _ g.unit_ne]
  have he : g.numerator u j = u.restrict (g.F (u.idx j)) - C (u.c j) * g.denominator u := by
    simp only [numerator,denominator,translated,subst,map_sub,map_mul,aeval_X,aeval_C,algebraMap_eq]
    simp only [Axes.restrict,aeval_C,algebraMap_eq]
  rw [he,map_sub,map_mul,aeval_C,sub_div,hdiv,mul_div_cancel_right₀ _ (g.denominator_nonzero hc)]
  change fieldPull f hf (xGen K (u.idx j) / xGen K u.i - algebraMap K (space K).Fn (u.c j)) = _
  rw [map_sub,map_div₀,AlgHom.commutes]
  rfl

end PlaneForms

end DML.ProjectivePlane
