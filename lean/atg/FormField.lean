module

public import CenteredAction

/-! Evaluate forms at the generic point. The map is injective on
each homogeneous degree, and homogeneous pullback is compatible with
the induced map of function fields. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes

abbrev formValue (K : Type) [Field K] : Form K →+* (space K).Fn :=
  (space K).atGen.comp PSpace.poly

theorem formValue_C (c : K) : formValue K (C c) = algebraMap K (space K).Fn c := by
  rw [formValue,RingHom.comp_apply,PSpace.poly_C]
  rfl

theorem formValue_X (i : Fin 3) : formValue K (X i) = xGen K i := by
  rw [formValue,RingHom.comp_apply,PSpace.poly_X]

theorem formValue_injective [IsAlgClosed K] [CharZero K] {P Q : Form K} {n : ℕ}
    (hp : P.IsHomogeneous n) (hq : Q.IsHomogeneous n) (he : formValue K P = formValue K Q) :
    P = Q :=
  poly_injective_homogeneous hp hq
    ((PSpace.reg_poly hp).eq_of_atGen_eq (PSpace.reg_poly hq) he)

theorem formValue_ne [IsAlgClosed K] [CharZero K] {P : Form K} {n : ℕ}
    (hp : P.IsHomogeneous n) (hn : P ≠ 0) : formValue K P ≠ 0 :=
  fun he => hn (formValue_injective hp (isHomogeneous_zero _ _ _)
    (he.trans (map_zero _).symm))

theorem Axes.injective [IsAlgClosed K] [CharZero K] {p : space K} {u : Axes K}
    (hc : u.Centered p) : Function.Injective (aeval u.coords : Poly K →ₐ[K] (space K).Fn) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro P he
  have hp := u.homogenize_degree P le_rfl
  have eq : formValue K (u.homogenize P P.totalDegree) = 0 := by
    rw [formValue,RingHom.comp_apply,lift_value hc P le_rfl,he,mul_zero]
  have hz := formValue_injective hp (isHomogeneous_zero _ _ _) (eq.trans (map_zero _).symm)
  rw [← u.restrict_homogenize P P.totalDegree,hz,map_zero]

namespace PlaneForms
variable {f : space K ⟶ space K} {d : ℕ} (g : PlaneForms f d)
    {p : space K} {u : Axes K} (hc : u.Centered p)
    (hf : f ≫ base K = base K)

variable [IsDominant f]
include hf

theorem pull_value {P : Form K} {n : ℕ} (hp : P.IsHomogeneous n) :
    formValue K (g.subst P) =
      (space K).atGen g.unit.val ^ n * fieldPull f hf (formValue K P) := by
  rw [formValue,RingHom.comp_apply,g.pull hf hp,map_mul,map_pow,f.atGen_rawMap]
  rfl

include hc in
theorem pull_homogenize (P : Poly K) {n : ℕ} (hn : P.totalDegree ≤ n) :
    formValue K (g.subst (u.homogenize P n)) =
      (xGen K u.i ^ d * aeval u.coords (g.denominator u))^n *
        fieldPull f hf (aeval u.coords P) := by
  rw [g.pull_value hf (u.homogenize_degree P hn)]
  have e : formValue K (u.homogenize P n) = _ := lift_value hc P hn
  rw [e,map_mul,map_pow,denominator,g.coordinate_formula hc,mul_pow,mul_assoc]
  rfl

end PlaneForms

end DML.ProjectivePlane
