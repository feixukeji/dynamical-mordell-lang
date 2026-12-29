module

public import WeightChart
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial

theorem polynomial_chain {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (P : Poly K) (z : Fin 2 → F) :
    D (MvPolynomial.aeval z P) =
      MvPolynomial.aeval z (MvPolynomial.pderiv 0 P) * D (z 0) +
      MvPolynomial.aeval z (MvPolynomial.pderiv 1 P) * D (z 1) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul]
    ring
  | mul_X p i hp =>
    fin_cases i <;>
      simp [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul,
        MvPolynomial.pderiv_X, hp] <;> ring

private theorem sub_exponent_bound (m : Fin 2 →₀ ℕ) (i : Fin 2) (d : ℕ)
    (hi : m i ≠ 0) (hm : m.sum (fun _ n => n) ≤ d) :
    (m - Finsupp.single i 1).sum (fun _ n => n) ≤ d - 1 := by
  classical
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hm ⊢
  fin_cases i <;> simp at * <;> omega

theorem pderiv_degree_bound {K : Type} [Field K] (P : Poly K) (i : Fin 2)
    (d : ℕ) (hd : P.totalDegree ≤ d) : (MvPolynomial.pderiv i P).totalDegree ≤ d-1 := by
  classical
  rw [P.as_sum, map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  rw [MvPolynomial.pderiv_monomial]
  by_cases hi : m i = 0
  · simp [hi]
  · exact (MvPolynomial.totalDegree_monomial_le _ _).trans
      (sub_exponent_bound m i d hi ((MvPolynomial.le_totalDegree hm).trans hd))

theorem rational_matrix_degree {K : Type} [Field K] (P Q : Poly K) (i : Fin 2) (d : ℕ)
    (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d) :
    (Q * MvPolynomial.pderiv i P - P * MvPolynomial.pderiv i Q).totalDegree ≤ 2*d-1 := by
  have h₁ := (MvPolynomial.totalDegree_mul Q (MvPolynomial.pderiv i P)).trans
    (Nat.add_le_add hq (pderiv_degree_bound P i d hp))
  have h₂ := (MvPolynomial.totalDegree_mul P (MvPolynomial.pderiv i Q)).trans
    (Nat.add_le_add hp (pderiv_degree_bound Q i d hq))
  exact (MvPolynomial.totalDegree_sub _ _).trans
    ((max_le h₁ h₂).trans (by omega))

end DML.Eigen
