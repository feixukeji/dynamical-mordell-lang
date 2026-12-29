module

public import DirectionBracket
public import DirectionalTranslation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open MvPolynomial
variable {K : Type} [Field K] [CharZero K]

theorem single_weight (a : Triple K) (ha : a ≠ 0) {P : Form K} {n : ℕ}
    (hP : P.IsHomogeneous n) (hne : P ≠ 0)
    (h : ∀ x : Triple K, (∑ i, a i * x i) = 0 → dd x P = 0) :
    ∃ c : K, c ≠ 0 ∧ P = C c * (linForm a)^n := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := Function.ne_iff.mp ha
  let v : Triple K := Pi.single j (a j)⁻¹
  have hv : (∑ i, a i * v i) = 1 := by
    simp [v, Pi.single_apply, mul_ite, hj]
  have he (z : Triple K) : eval z P = (∑ i, a i * z i)^n * eval v P := by
    let b := ∑ i, a i * z i
    let w : Triple K := fun i => z i - b * v i
    have hw : (∑ i, a i * w i) = 0 := by
      simp only [w, mul_sub, Finset.sum_sub_distrib]
      have ht : (∑ i, a i * (b * v i)) = b := by
        simp_rw [show ∀ i, a i * (b * v i) = b * (a i * v i) by intro i; ring]
        rw [← Finset.mul_sum, hv, mul_one]
      rw [ht]
      exact sub_self b
    have heq : (fun i => b * v i + 1 * w i) = z := by
      funext i
      simp [w]
    have hh := translate_homogeneous (h w hw) hP v b 1
    rw [heq] at hh
    exact hh
  have hp : P = C (eval v P) * (linForm a)^n := by
    apply MvPolynomial.funext
    intro z
    rw [he z]
    simp only [map_mul, map_pow, eval_C]
    have hl : eval z (linForm a) = ∑ i, a i * z i := by simp [linForm]
    rw [hl, mul_comm]
  refine ⟨eval v P, ?_, hp⟩
  intro hz
  apply hne
  simpa [hz] using hp

end DML.ProjectivePlane
