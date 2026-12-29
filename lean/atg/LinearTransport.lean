module

public import PlaneDirections
public import FormBaseFree
public import LinearRows
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Encode the remaining linear field by a matrix. For each nonzero
eigenvector the polynomial map gives a nonzero eigenvector, with
eigenvalue multiplied by d/c. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes
open Matrix
open scoped Matrix

abbrev Triple (K : Type) := Fin 3 → K
abbrev Mat (K : Type) := Matrix (Fin 3) (Fin 3) K

def rowField (M : Mat K) (i : Fin 3) := linForm (fun j => M i j)

def Acts (M : Mat K) (c : K) (F : Fin 3 → Form K) : Prop :=
  ∀ i, dir (rowField M) (F i) = C c * (∑ j, C (M i j) * F j)

theorem row_eval (M : Mat K) (x : Triple K) (i : Fin 3) :
    MvPolynomial.eval x (rowField M i) = (M *ᵥ x) i := eval_linForm _ _

theorem eigen_eval (M : Mat K) {x : Triple K} {μ : K} (he : M *ᵥ x = μ • x)
    {d : ℕ} {P : Form K} (hP : P.IsHomogeneous d) :
    MvPolynomial.eval x (dir (rowField M) P) = (d:K) * μ * MvPolynomial.eval x P := by
  have h := congrArg (MvPolynomial.eval x) hP.sum_X_mul_pderiv
  rw [nsmul_eq_mul,map_mul,map_natCast] at h
  simp only [map_sum,map_mul,eval_X] at h
  simp only [dir,map_sum,map_mul,row_eval,he,Pi.smul_apply,smul_eq_mul]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum,h]
  ring

theorem Acts.eigen {M : Mat K} {c : K} {F : Fin 3 → Form K} (h : Acts M c F)
    (hc : c ≠ 0) {d : ℕ} (hF : ∀ i, (F i).IsHomogeneous d)
    {x : Triple K} {μ : K} (he : M *ᵥ x = μ • x) :
    M *ᵥ (fun i => MvPolynomial.eval x (F i)) =
      ((d:K) / c * μ) • (fun i => MvPolynomial.eval x (F i)) := by
  funext i
  have hh := eigen_eval M he (hF i)
  rw [h i] at hh
  simp only [map_mul,eval_C,map_sum] at hh
  change (∑ j, M i j * MvPolynomial.eval x (F j)) =
    (d:K) / c * μ * MvPolynomial.eval x (F i)
  field_simp
  exact (mul_comm _ c).trans hh

variable {f : space K ⟶ space K} [IsDominant f] {d : ℕ} {g : PlaneForms f d}

theorem matrix_of_linear (h : LinearDirection g) :
    ∃ (M : Mat K) (c : K), M ≠ 0 ∧ c ≠ 0 ∧ Acts M c g.F ∧
      ∃ T : Preserved g, dir (rowField M) T.w.A = 0 ∧ dir (rowField M) T.w.B = 0 ∧
        PrimitiveTriple (rowField M) := by
  obtain ⟨T,v,hm,c,hc,he⟩ := h
  choose R hr using fun i => exists_linear_row (v.D i)
    (show (v.D i).IsHomogeneous 1 by rw [← hm]; exact v.degree i)
  let M : Mat K := Matrix.of R
  have eq : v.D = rowField M := funext hr
  refine ⟨M,c,?_,hc,?_,T,by rw [← eq]; exact v.kills.1,
    by rw [← eq]; exact v.kills.2,by rw [← eq]; exact v.primitive⟩
  · intro hM
    apply v.ne
    rw [eq,hM]
    funext i
    simp [rowField,linForm]
  · intro i
    rw [← eq,he,eq]
    simp only [PlaneForms.subst,rowField,linForm,map_sum,map_mul,aeval_C,algebraMap_eq,aeval_X]

end DML.ProjectivePlane
