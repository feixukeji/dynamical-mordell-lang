module

public import FormDerivation
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open MvPolynomial AlgebraicGeometry
variable {K : Type} [Field K]

private theorem translate_derivative (v x : Fin 3 → K) (P : Form K) :
    Polynomial.derivative ((aeval (fun i => Polynomial.C (x i) +
      Polynomial.X * Polynomial.C (v i))) P) =
      aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i))
        (dir (fun i => C (v i)) P) := by
  let g : Fin 3 → Polynomial K := fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i)
  change Polynomial.derivative (aeval g P) = aeval g (dir (fun i => C (v i)) P)
  have hg (i : Fin 3) : Polynomial.derivative (g i) = Polynomial.C (v i) := by
    simp [g, Polynomial.derivative_mul]
  induction P using MvPolynomial.induction_on with
  | C c => simp [dir_C]
  | add p q hp hq => rw [map_add, Polynomial.derivative_add, hp, hq, dir_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Polynomial.derivative_mul, hp, hg, dir_mul, dir_X,
      map_add, map_mul, map_mul, aeval_X, aeval_C]
    simp only [Polynomial.algebraMap_eq]
    ring

set_option backward.isDefEq.respectTransparency false in
theorem translate_constant [CharZero K] {v : Fin 3 → K} {P : Form K}
    (h : dir (fun i => C (v i)) P = 0) (x : Fin 3 → K) (t : K) :
    MvPolynomial.eval (fun i => x i + t*v i) P = MvPolynomial.eval x P := by
  let g : Fin 3 → Polynomial K := fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i)
  have hd : Polynomial.derivative (aeval g P) = 0 := by
    rw [translate_derivative v x P, h, map_zero]
  have hc := Polynomial.eq_C_of_derivative_eq_zero hd
  have he (a : K) : Polynomial.eval a (aeval g P) = MvPolynomial.eval (fun i => x i + a*v i) P := by
    change (Polynomial.aeval a) (aeval g P) = _
    rw [MvPolynomial.comp_aeval_apply]
    simp [g, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    have heq : (fun i => x i + v i*a) = (fun i => x i + a*v i) := by
      funext i
      rw [mul_comm (v i)]
    rw [heq]
  have he0 := congrArg (Polynomial.eval (0:K)) hc
  have het := congrArg (Polynomial.eval t) hc
  rw [he, Polynomial.eval_C] at he0 het
  simpa using het.trans he0.symm

theorem translate_homogeneous [CharZero K] {v : Fin 3 → K} {P : Form K} {n : ℕ}
    (h : dir (fun i => C (v i)) P = 0) (hP : P.IsHomogeneous n)
    (x : Fin 3 → K) (s t : K) :
    MvPolynomial.eval (fun i => s*x i + t*v i) P = s^n * MvPolynomial.eval x P := by
  rw [translate_constant h (fun i => s*x i) t]
  exact PSpace.hom_eval_scale hP (MvPolynomial.eval (fun i => s*x i))
    (MvPolynomial.eval x) s (by simp) (by simp)

end DML.ProjectivePlane
