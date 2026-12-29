module

public import JacobianNumerator
public import TerminalJacobian

/-! Compare the old and new Jacobians without assuming the
ramification formula on a resolution. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable {V : AddValuation F (WithTop ℤ)}

variable (D : Fin 2 → Derivation K F F)

theorem jac_quotient (p q r : F) (hr : r ≠ 0) :
    r^3 * jac D (p/r) (q/r) =
      r * jac D p q - p * jac D r q - q * jac D p r := by
  apply mul_left_cancel₀ hr
  rw [← mul_assoc,show r*r^3 = r^4 by ring]
  unfold jac
  rw [mul_sub,show r^4 = r^2*r^2 by ring,mul_mul_mul_comm (r^2) (r^2),
    mul_mul_mul_comm (r^2) (r^2),quotient_derivative _ _ _ hr,quotient_derivative _ _ _ hr,
    quotient_derivative _ _ _ hr,quotient_derivative _ _ _ hr]
  ring

theorem jac_polynomial (z : Fin 2 → F) (P Q : Poly K) :
    jac D (aeval z P) (aeval z Q) = aeval z (wedge P Q) * jac D (z 0) (z 1) := by
  unfold jac wedge
  simp only [polynomial_chain,map_sub,map_mul]
  ring

theorem jacobian_formula (z : Fin 2 → F) (P Q R : Poly K) (hr : aeval z R ≠ 0) :
    (aeval z R)^3 * jac D (aeval z P / aeval z R) (aeval z Q / aeval z R) =
      aeval z (jacNum P Q R) * jac D (z 0) (z 1) := by
  rw [jac_quotient _ _ _ _ hr,jac_polynomial,jac_polynomial,jac_polynomial,jacNum]
  simp only [map_mul,map_sub]
  ring

structure PlaneExpression (z : Fin 2 → F) (V : AddValuation F (WithTop ℤ))
    (φ : F →ₐ[K] F) (d : ℕ) where
  A : Fin 2 → Poly K
  Q : Poly K
  degree : ∀ i, (A i).totalDegree ≤ d
  denom : Q.totalDegree ≤ d
  unitValue : V (aeval z Q) = 0
  action : ∀ i, φ (z i) = aeval z (A i) / aeval z Q

namespace PlaneExpression
variable {z : Fin 2 → F} {φ : F →ₐ[K] F} {d : ℕ} (g : PlaneExpression z V φ d)

theorem denom_ne : aeval z g.Q ≠ 0 :=
  V.ne_top_iff.mp (by rw [g.unitValue]; exact WithTop.coe_ne_top)

def ramification := jacNum (g.A 0) (g.A 1) g.Q

theorem degree_ramification [CharZero K] (hd : 0 < d) :
    g.ramification.totalDegree ≤ 3*(d-1) :=
  jacNum_degree hd (g.degree _) (g.degree _) g.denom

theorem formula :
    (aeval z g.Q)^3 * jac D (φ (z 0)) (φ (z 1)) =
      aeval z g.ramification * jac D (z 0) (z 1) := by
  rw [g.action 0,g.action 1]
  exact jacobian_formula D z _ _ _ g.denom_ne

end PlaneExpression

end DML.Eigen
