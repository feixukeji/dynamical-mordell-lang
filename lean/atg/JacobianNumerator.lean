module

public import EulerDegree

/-! In the affine chart (P/R,Q/R) the Jacobian has denominator R³.
Euler cancellation saves one degree in the numerator. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]



def wedge (P Q : Poly K) :=
  pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

def jacNum (P Q R : Poly K) : Poly K :=
  R * wedge P Q - P * wedge R Q - Q * wedge P R

def remainder (d : ℕ) (P : Poly K) :=
  C (d : K) * P - X 0 * pderiv 0 P - X 1 * pderiv 1 P

theorem euler_cancel (d : ℕ) (P Q R : Poly K) :
    C (d : K) * jacNum P Q R =
      remainder d R * wedge P Q - remainder d P * wedge R Q - remainder d Q * wedge P R := by
  unfold remainder jacNum wedge
  ring

theorem wedge_degree {P Q : Poly K} {d : ℕ}
    (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d) :
    (wedge P Q).totalDegree ≤ d-1 + (d-1) := by
  apply (totalDegree_sub _ _).trans
  exact max_le ((totalDegree_mul _ _).trans
    (Nat.add_le_add (pderiv_degree_bound _ _ _ hp) (pderiv_degree_bound _ _ _ hq)))
    ((totalDegree_mul _ _).trans
      (Nat.add_le_add (pderiv_degree_bound _ _ _ hp) (pderiv_degree_bound _ _ _ hq)))

theorem jacNum_degree [CharZero K] {P Q R : Poly K} {d : ℕ} (hd : 0 < d)
    (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d) (hr : R.totalDegree ≤ d) :
    (jacNum P Q R).totalDegree ≤ 3*(d-1) := by
  have h {A B T : Poly K} (ha : A.totalDegree ≤ d) (hb : B.totalDegree ≤ d)
      (ht : T.totalDegree ≤ d) :
      (remainder d A * wedge B T).totalDegree ≤ 3*(d-1) := by
    have e := (totalDegree_mul (remainder d A) (wedge B T)).trans
      (Nat.add_le_add (euler_degree A d ha) (wedge_degree hb ht))
    omega
  have he : jacNum P Q R = C (d:K)⁻¹ * (C (d:K) * jacNum P Q R) := by
    rw [← mul_assoc,← map_mul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'),map_one,one_mul]
  rw [he,euler_cancel]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  exact (totalDegree_sub _ _).trans (max_le
    ((totalDegree_sub _ _).trans (max_le (h hr hp hq) (h hp hr hq))) (h hq hp hr))

theorem quotient_derivative (D : Derivation K F F) (a b : F) (hb : b ≠ 0) :
    b^2 * D (a/b) = b * D a - a * D b := by
  have e := D.leibniz (a/b) b
  rw [div_mul_cancel₀ _ hb,smul_eq_mul,smul_eq_mul] at e
  rw [e]
  field_simp
  ring

end DML.Eigen
