module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DML.Eigen
open Polynomial

set_option backward.isDefEq.respectTransparency false in
theorem jet_remainder {K : Type} [Field K] (Q B : Polynomial (Polynomial K))
    (h : Q.coeff 0 ≠ 0) (r : ℕ) (hr : (Q.coeff 0).natDegree ≤ r) (N : ℕ) :
    ∃ R A C : Polynomial (Polynomial K),
      B = R + A*Q + Polynomial.X^N*C ∧ ∀ i : ℕ, (R.coeff i).natDegree ≤ r := by
  induction N generalizing B with
  | zero =>
    refine ⟨0,0,B,?_,?_⟩
    · simp
    · intro i
      simp
  | succ N ih =>
    let d := B.coeff 0 % Q.coeff 0
    let a := B.coeff 0 / Q.coeff 0
    let S := B - Polynomial.C d - Polynomial.C a * Q
    have h0 : S.coeff 0 = 0 := by
      change (B - Polynomial.C d - Polynomial.C a * Q).coeff 0 = 0
      simp only [coeff_sub, coeff_C_zero, coeff_C_mul]
      have he := EuclideanDomain.mod_add_div (B.coeff 0) (Q.coeff 0)
      change d + Q.coeff 0 * a = B.coeff 0 at he
      rw [mul_comm (Q.coeff 0) a] at he
      rw [← he]
      ring
    have hS : S = Polynomial.X * S.divX := by
      have he := Polynomial.X_mul_divX_add S
      rw [h0, map_zero, add_zero] at he
      exact he.symm
    obtain ⟨R,A,C,hR,hdeg⟩ := ih S.divX
    have hd : d.natDegree ≤ r := by
      apply Polynomial.natDegree_le_iff_degree_le.mpr
      exact (Polynomial.degree_mod_lt _ h).le.trans
        (Polynomial.degree_le_natDegree.trans (by exact_mod_cast hr))
    refine ⟨Polynomial.C d + Polynomial.X*R, Polynomial.C a + Polynomial.X*A, C, ?_, ?_⟩
    · have he : B = Polynomial.C d + Polynomial.C a * Q + Polynomial.X * S.divX := by
        rw [← hS]
        dsimp [S]
        ring
      rw [he, hR, pow_succ]
      ring
    · intro i
      cases i with
      | zero => simpa using hd
      | succ i => simpa only [coeff_add, coeff_C_succ, coeff_X_mul, zero_add] using hdeg i

end DML.Eigen
