module

public import PolynomialChain

@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial

private theorem euler_monomial {K : Type} [Field K] (d : ℕ)
    (m : Fin 2 →₀ ℕ) (c : K) :
    C (d : K) * monomial m c - X 0 * pderiv 0 (monomial m c) -
      X 1 * pderiv 1 (monomial m c) =
    monomial m (((d : K) - (m 0 : K) - (m 1 : K)) * c) := by
  have hn (n : ℕ) : n • (monomial m) c = (monomial m) ((n : K) * c) := by
    rw [← Nat.cast_smul_eq_nsmul K, smul_monomial, smul_eq_mul]
  rw [C_mul_monomial, X_mul_pderiv_monomial, X_mul_pderiv_monomial, hn, hn]
  rw [← map_sub, ← map_sub]
  congr 1
  ring

theorem euler_degree {K : Type} [Field K] (P : Poly K) (d : ℕ)
    (hd : P.totalDegree ≤ d) :
    (C (d : K) * P - X 0 * pderiv 0 P - X 1 * pderiv 1 P).totalDegree ≤ d-1 := by
  classical
  rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [euler_monomial]
  have hsum := (le_totalDegree hm).trans hd
  have hsum' : m 0 + m 1 ≤ d := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hsum
    exact hsum
  by_cases he : m 0 + m 1 = d
  · have hc : ((d : K) - (m 0 : K) - (m 1 : K)) * P.coeff m = 0 := by
      rw [← he, Nat.cast_add]
      ring
    rw [hc, map_zero, totalDegree_zero]
    exact Nat.zero_le _
  · apply (totalDegree_monomial_le _ _).trans
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    change m 0 + m 1 ≤ d - 1
    omega

end DML.Eigen
