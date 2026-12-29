module

public import AffineAxes

/-! Homogenization inverse to the translated restriction map. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence

variable {K F : Type} [Field K] [Field F]

namespace Axes
variable (u : Axes K)

def translated (j : Fin 2) : Form K := X (u.idx j) - C (u.c j) * X u.i

theorem translated_degree (j : Fin 2) : (u.translated j).IsHomogeneous 1 :=
  (isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).C_mul _)

theorem restrict_X : u.restrict (X u.i) = 1 := by
  rw [restrict,aeval_X,var_self]

theorem restrict_translated (j : Fin 2) : u.restrict (u.translated j) = X j := by
  rw [translated,map_sub,map_mul,u.restrict_X,mul_one,restrict,aeval_X,u.var_idx,
    aeval_C,algebraMap_eq,add_sub_cancel_right]

theorem restrict_substitution (P : Poly K) :
    u.restrict (aeval u.translated P) = P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C,algebraMap_eq,restrict,aeval_C,algebraMap_eq]
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | mul_X p j h => rw [map_mul,map_mul,h,aeval_X,u.restrict_translated]

def homogenize (P : Poly K) (n : ℕ) : Form K :=
  ∑ j ∈ Finset.range (P.totalDegree+1),
    X u.i ^ (n-j) * aeval u.translated (homogeneousComponent j P)

theorem homogenize_degree (P : Poly K) {n : ℕ} (hn : P.totalDegree ≤ n) :
    (u.homogenize P n).IsHomogeneous n := by
  apply IsHomogeneous.sum
  intro j hj
  have h : j ≤ n := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hn
  have hh : (homogeneousComponent j P).IsHomogeneous j := homogeneousComponent_mem j P
  have he := (isHomogeneous_X_pow u.i (n-j)).mul (hh.aeval _ u.translated_degree)
  rwa [one_mul,Nat.sub_add_cancel h] at he

theorem restrict_homogenize (P : Poly K) (n : ℕ) :
    u.restrict (u.homogenize P n) = P := by
  simp only [homogenize,map_sum,map_mul,map_pow,u.restrict_X,one_pow,one_mul,
    u.restrict_substitution,sum_homogeneousComponent]

end Axes

end DML.ProjectivePlane
