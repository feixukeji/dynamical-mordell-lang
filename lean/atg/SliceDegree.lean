module
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Roots

namespace DML.ProjectivePlane
open Polynomial

public theorem slice_degree {K : Type} [Field K] [Infinite K] (a b : Polynomial K) (m : ℕ)
    (he : ∀ t : K, t ≠ 0 → a.eval t = t^m * b.eval t⁻¹) :
    a.natDegree ≤ m ∧ a.coeff m = b.eval 0 := by
  classical
  let n := b.natDegree
  have hr (t : K) (ht : t ≠ 0) :
      (reflect n b).eval t = t^n * b.eval t⁻¹ := by
    let _ : Invertible (t⁻¹) := invertibleOfNonzero (inv_ne_zero ht)
    have hh := eval₂_reflect_mul_pow (RingHom.id K) (t⁻¹) n b le_rfl
    simp only [invOf_eq_inv, inv_inv, eval₂_id] at hh
    apply (mul_right_cancel₀ (pow_ne_zero n (inv_ne_zero ht)))
    rw [hh]
    simp [ht, mul_comm]
  have hp : X^n * a = X^m * reflect n b := by
    have hx : X * (X^n * a) = X * (X^m * reflect n b) := by
      apply Polynomial.funext
      intro t
      by_cases ht : t = 0
      · simp [ht]
      · simp only [eval_mul, eval_X, eval_pow, hr t ht, he t ht]
        ring
    exact mul_left_cancel₀ (X_ne_zero) hx
  constructor
  · by_cases ha : a = 0
    · simp [ha]
    · have hd := congrArg natDegree hp
      have hright : (X^m * reflect n b).natDegree ≤ m + n :=
        natDegree_mul_le.trans (by simpa [n, natDegree_X_pow] using
          (Nat.add_le_add_left (show (reflect n b).natDegree ≤ n from
            natDegree_reflect_le.trans (by simp [n])) m))
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) ha, natDegree_X_pow] at hd
      omega
  · have hh := congrArg (fun p : Polynomial K => p.coeff (m + n)) hp
    rw [coeff_X_pow_mul] at hh
    rw [show m + n = n + m from Nat.add_comm .., coeff_X_pow_mul] at hh
    simpa [coeff_reflect, revAt_le, n, ← coeff_zero_eq_eval_zero] using hh

end DML.ProjectivePlane
