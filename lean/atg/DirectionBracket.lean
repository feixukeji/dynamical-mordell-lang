module

public import LinearTransport
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open MvPolynomial
open scoped Matrix
variable {K : Type} [Field K]

abbrev dd (x : Triple K) (P : Form K) : Form K := dir (fun i => C (x i)) P

theorem dd_add (x y : Triple K) (P : Form K) :
    dd (x + y) P = dd x P + dd y P := by
  simp only [dd, dir, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem dd_smul (a : K) (x : Triple K) (P : Form K) :
    dd (a • x) P = C a * dd x P := by
  simp only [dd, dir, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

theorem dd_C_mul (x : Triple K) (a : K) (P : Form K) :
    dd x (C a * P) = C a * dd x P := by
  rw [dd, dir_mul, dir_C]
  simp

private theorem dd_row (x : Triple K) (M : Mat K) (i : Fin 3) :
    dd x (rowField M i) = C ((M *ᵥ x) i) := by
  classical
  simp [dd, dir, rowField, linForm, Matrix.mulVec, dotProduct,
    map_sum, map_mul, MvPolynomial.pderiv_X, Pi.single_apply, mul_ite]
  apply Finset.sum_congr rfl
  intro j hj
  exact mul_comm _ _

theorem direction_bracket (M : Mat K) (x : Triple K) (P : Form K) :
    dir (rowField M) (dd x P) =
      dd x (dir (rowField M) P) - dd (M *ᵥ x) P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp [dd, dir]
  | add p q hp hq =>
    simp only [dd, dir_add] at *
    rw [hp, hq]
    ring
  | mul_X p i hp =>
    simp only [dd, dir_mul, dir_X, dir_add, dir_C, dd_row] at *
    rw [hp]
    ring

end DML.ProjectivePlane
