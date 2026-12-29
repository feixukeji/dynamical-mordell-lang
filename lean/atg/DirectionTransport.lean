module

public import InvariantDirection
public import SubstInjective
public import DirectionNonzero
import Mathlib.Tactic.LinearCombination

/-! A polynomial vector field tangent to both pencil equations
is carried to a polynomial multiple of its substitution. The degree
comparison forces the primitive field to be constant or linear. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes

theorem cross_collinear {R : Type} [CommRing R] (x y z : Fin 3 → R)
    (hx : ∑ i, z i * x i = 0) (hy : ∑ i, z i * y i = 0) (i j : Fin 3) :
    tripleCross x y i * z j = tripleCross x y j * z i := by
  rw [Fin.sum_univ_three] at hx hy
  fin_cases i <;> fin_cases j <;> dsimp [tripleCross] <;> first
    | rfl
    | linear_combination y 0 * hx - x 0 * hy
    | linear_combination y 1 * hx - x 1 * hy
    | linear_combination y 2 * hx - x 2 * hy
    | linear_combination x 0 * hy - y 0 * hx
    | linear_combination x 1 * hy - y 1 * hx
    | linear_combination x 2 * hy - y 2 * hx

variable {f : space K ⟶ space K} [IsDominant f] {d : ℕ} {g : PlaneForms f d}
namespace Direction
variable {T : Preserved g} (v : Direction T) [IsAlgClosed K] [CharZero K]
    (hf : f ≫ base K = base K)

include hf

theorem proportional (i j : Fin 3) :
    g.subst (v.D i) * dir v.D (g.F j) = g.subst (v.D j) * dir v.D (g.F i) := by
  let X := fun i => g.subst (gradient T.w.A i)
  let Y := fun i => g.subst (gradient T.w.B i)
  let W := fun i => dir v.D (g.F i)
  have ha : ∑ i, W i * X i = 0 :=
    (dir_aeval v.D g.F T.w.A).symm.trans v.kills_pull.1
  have hb : ∑ i, W i * Y i = 0 :=
    (dir_aeval v.D g.F T.w.B).symm.trans v.kills_pull.2
  have h (k) : tripleCross X Y k = g.subst v.H * g.subst (v.D k) := by
    rw [← map_mul,← v.factors]
    fin_cases k <;> simp [tripleCross,X,Y]
  have e := cross_collinear X Y W ha hb i j
  rw [h,h,mul_assoc,mul_assoc] at e
  exact mul_left_cancel₀ (FormPair.transformed_ne g hf v.hom v.hn) e

variable [IsFinite f] (hd : 1 < d)
include hd

theorem multiplier :
    ∃ L : Form K, L ≠ 0 ∧ (∀ i, dir v.D (g.F i) = L * g.subst (v.D i)) ∧
      L.totalDegree + d*v.m = v.m + (d-1) := by
  have hi := subst_injective f hf g (by omega)
  have he := direction_nonzero g.F hi v.D v.ne
  obtain ⟨L,hL⟩ := primitive_proportional (subst_nonzero g hf v.D v.degree v.ne)
    (primitive_subst g hf v.D v.degree v.ne v.primitive) (v.proportional hf)
  obtain ⟨i,hne⟩ := Function.ne_iff.mp he
  change dir v.D (g.F i) ≠ 0 at hne
  have hn := (hL i).symm.trans_ne hne
  refine ⟨L,left_ne_zero_of_mul hn,hL,?_⟩
  have e := (dir_homogeneous v.D v.degree (g.homogeneous i) (by omega)).totalDegree hne
  rw [hL,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    (g.subst_degree (v.degree i)).totalDegree (right_ne_zero_of_mul hn)] at e
  exact e

theorem degree_le_one : v.m ≤ 1 := by
  obtain ⟨L,_,_,h⟩ := v.multiplier hf hd
  by_contra! hlt
  have hh : d + v.m < d*v.m + 1 := by nlinarith
  omega

theorem linear_multiplier (hm : v.m = 1) :
    ∃ c : K, c ≠ 0 ∧ ∀ i, dir v.D (g.F i) = C c * g.subst (v.D i) := by
  obtain ⟨L,hn,he,h⟩ := v.multiplier hf hd
  rw [hm,mul_one] at h
  have e := totalDegree_eq_zero_iff_eq_C.mp (show L.totalDegree = 0 by omega)
  refine ⟨L.coeff 0,fun hz => hn (e.trans ((congrArg C hz).trans (map_zero _))),?_⟩
  intro i
  rw [← e,he]

end Direction

end DML.ProjectivePlane
