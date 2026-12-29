module

public import ClusterSeries
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Positivity

/-! It suffices to bound the valuation-to-degree ratio on prime
polynomials. Both the value and the total degree add on products. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {V : AddValuation F (WithTop ℤ)}

theorem slope_of_prime {z : Fin 2 → F} {s : ℝ} (hs : 0 < s)
    (hv : ∀ c : K, c ≠ 0 → V (algebraMap K F c) = 0)
    (h : ∀ P : Poly K, Prime P → ∃ j : ℤ, V (aeval z P) = ↑j ∧
      (j:ℝ) ≤ s * P.totalDegree) : SlopeBound K z V s := by
  have all (P : Poly K) (hp : P ≠ 0) : ∃ j : ℤ, V (aeval z P) = ↑j ∧
      (j:ℝ) ≤ s * P.totalDegree := by
    induction P using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact (hp rfl).elim
    | h₂ P hu =>
      obtain ⟨Q,hq⟩ := hu.exists_right_inv
      have hne : Q ≠ 0 := by intro e; rw [e,mul_zero] at hq; exact zero_ne_one hq
      have hdeg := congrArg MvPolynomial.totalDegree hq
      rw [totalDegree_mul_of_isDomain hp hne,totalDegree_one] at hdeg
      have he := totalDegree_eq_zero_iff_eq_C.mp (show P.totalDegree = 0 by omega)
      refine ⟨0,?_,by simpa using mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) P.totalDegree)⟩
      have hc : P.coeff 0 ≠ 0 := by
        intro ec
        exact hp (he.trans (by rw [ec,map_zero]))
      rw [he,aeval_C,hv _ hc]
      rfl
    | h₃ P Q hP hQ ih =>
      obtain ⟨j,hj,hjp⟩ := ih hP
      obtain ⟨k,hk,hkq⟩ := h Q hQ
      refine ⟨k+j,?_,?_⟩
      · rw [map_mul,V.map_mul,hj,hk,WithTop.coe_add]
      rw [totalDegree_mul_of_isDomain hQ.ne_zero hP,Int.cast_add,Nat.cast_add,mul_add]
      exact add_le_add hkq hjp
  intro P hp j hj
  obtain ⟨k,hk,hk'⟩ := all P hp
  rw [hk,WithTop.coe_le_coe] at hj
  exact le_trans (by exact_mod_cast hj : (j:ℝ) ≤ k) hk'

end DML.Eigen
