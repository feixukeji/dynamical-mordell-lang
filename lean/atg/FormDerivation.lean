module

public import AffineAxes
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open MvPolynomial

variable {K : Type} [Field K]

def dir (D : Fin 3 → Form K) (P : Form K) : Form K :=
  ∑ i, D i * MvPolynomial.pderiv i P

theorem dir_add (D : Fin 3 → Form K) (P Q : Form K) :
    dir D (P+Q) = dir D P + dir D Q := by
  simp only [dir, map_add, mul_add, Finset.sum_add_distrib]

theorem dir_mul (D : Fin 3 → Form K) (P Q : Form K) :
    dir D (P*Q) = P * dir D Q + Q * dir D P := by
  simp only [dir, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring

@[simp] theorem dir_C (D : Fin 3 → Form K) (c : K) : dir D (C c) = 0 := by
  simp [dir]

@[simp] theorem dir_X (D : Fin 3 → Form K) (i : Fin 3) : dir D (X i) = D i := by
  classical
  simp [dir, MvPolynomial.pderiv_X, Pi.single_apply, mul_ite]

theorem dir_aeval (D F : Fin 3 → Form K) (P : Form K) :
    dir D (MvPolynomial.aeval F P) =
      ∑ i, dir D (F i) * MvPolynomial.aeval F (MvPolynomial.pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp [dir_C]
  | add P Q hp hq =>
    simp only [map_add, dir_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X P i hp =>
    rw [map_mul, MvPolynomial.aeval_X, dir_mul, hp]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.pderiv_X, Fin.sum_univ_three]
    fin_cases i <;> simp <;> ring

theorem dir_homogeneous (D : Fin 3 → Form K) {m n : ℕ}
    (hD : ∀ i, (D i).IsHomogeneous m) {P : Form K}
    (hP : P.IsHomogeneous n) (_hn : 0 < n) :
    (dir D P).IsHomogeneous (m+(n-1)) := by
  classical
  exact MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => (hD i).mul hP.pderiv)

end DML.ProjectivePlane
