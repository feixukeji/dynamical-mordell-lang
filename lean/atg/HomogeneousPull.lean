module

public import WeightChart
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial

private def pullMon {K : Type} [Field K] (A : Fin 2 → Poly K) (Q : Poly K)
    (n : ℕ) (m : Fin 2 →₀ ℕ) (c : K) : Poly K :=
  C c * A 0 ^ (m 0) * A 1 ^ (m 1) * Q ^ (n - (m 0 + m 1))

private theorem pullMon_degree {K : Type} [Field K] (A : Fin 2 → Poly K) (Q : Poly K)
    {d n : ℕ} (hA : ∀ i, (A i).totalDegree ≤ d) (hQ : Q.totalDegree ≤ d)
    (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 ≤ n) (c : K) :
    (pullMon A Q n m c).totalDegree ≤ d*n := by
  have h0 := (totalDegree_pow (A 0) (m 0)).trans (Nat.mul_le_mul_left _ (hA 0))
  have h1 := (totalDegree_pow (A 1) (m 1)).trans (Nat.mul_le_mul_left _ (hA 1))
  have h2 := (totalDegree_pow Q (n - (m 0 + m 1))).trans (Nat.mul_le_mul_left _ hQ)
  have h3 := totalDegree_mul (C c * A 0 ^ (m 0) * A 1 ^ (m 1)) (Q ^ (n - (m 0 + m 1)))
  have h4 := totalDegree_mul (C c * A 0 ^ (m 0)) (A 1 ^ (m 1))
  have h5 := totalDegree_mul (C c) (A 0 ^ (m 0))
  rw [totalDegree_C, zero_add] at h5
  unfold pullMon
  have hh : m 0 + m 1 + (n - (m 0 + m 1)) = n := Nat.add_sub_of_le hm
  have he : m 0 * d + m 1 * d + (n - (m 0 + m 1)) * d = d*n := by
    rw [← Nat.add_mul, ← Nat.add_mul, hh, Nat.mul_comm]
  omega

private theorem pullMon_eval {K F : Type} [Field K] [Field F] [Algebra K F]
    (z : Fin 2 → F) (φ : F →ₐ[K] F) (A : Fin 2 → Poly K) (Q : Poly K)
    (hq : aeval z Q ≠ 0) (ha : ∀ i, φ (z i) = aeval z (A i) / aeval z Q)
    (n : ℕ) (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 ≤ n) (c : K) :
    aeval z (pullMon A Q n m c) =
      φ (aeval z (monomial m c)) * (aeval z Q)^n := by
  have he : n = (m 0 + m 1) + (n - (m 0 + m 1)) := (Nat.add_sub_of_le hm).symm
  rw [pullMon, map_mul, map_mul, map_mul, aeval_C, map_pow, map_pow, map_pow,
    aeval_monomial, map_mul, φ.commutes, Finsupp.prod_pow, Fin.prod_univ_two,
    map_mul, map_pow, map_pow, ha 0, ha 1]
  have hp : (aeval z Q)^n = (aeval z Q)^(m 0) * (aeval z Q)^(m 1) *
      (aeval z Q)^(n - (m 0 + m 1)) := by
    conv_lhs => rw [he, pow_add, pow_add]
  rw [hp, div_pow, div_pow]
  field_simp

set_option backward.isDefEq.respectTransparency false in
theorem homogeneous_pull {K F : Type} [Field K] [Field F] [Algebra K F]
    (z : Fin 2 → F) (φ : F →ₐ[K] F) (d : ℕ) (A : Fin 2 → Poly K) (Q : Poly K)
    (hA : ∀ i, (A i).totalDegree ≤ d) (hQ : Q.totalDegree ≤ d)
    (hq : aeval z Q ≠ 0) (ha : ∀ i, φ (z i) = aeval z (A i) / aeval z Q)
    (n : ℕ) (P : Poly K) (hP : P.totalDegree ≤ n) :
    ∃ B : Poly K, B.totalDegree ≤ d*n ∧
      aeval z B = φ (aeval z P) * (aeval z Q)^n := by
  classical
  have hm (m : Fin 2 →₀ ℕ) (h : m ∈ P.support) : m 0 + m 1 ≤ n := by
    have hh := (le_totalDegree h).trans hP
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hh
    exact hh
  let B := ∑ m ∈ P.support, pullMon A Q n m (P.coeff m)
  refine ⟨B,?_,?_⟩
  · exact totalDegree_finsetSum_le fun m hm' => pullMon_degree A Q hA hQ m (hm m hm') _
  · dsimp [B]
    simp only [map_sum]
    calc
      _ = ∑ m ∈ P.support, φ (aeval z (monomial m (P.coeff m))) * (aeval z Q)^n := by
        apply Finset.sum_congr rfl
        intro m hm'
        exact pullMon_eval z φ A Q hq ha n m (hm m hm') _
      _ = _ := by rw [← Finset.sum_mul, ← map_sum, ← map_sum, ← P.as_sum]

end DML.Eigen
