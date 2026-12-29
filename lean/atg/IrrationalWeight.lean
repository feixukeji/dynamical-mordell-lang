module
public import MonomialValues
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace DML.Eigen

theorem irrational_weight {a b : ℝ} (hb : 0 < b) (h : Irrational (a / b)) :
    Function.Injective (wt (a,b)) := by
  intro m n he
  change (m 0 : ℝ)*a + (m 1 : ℝ)*b = (n 0 : ℝ)*a + (n 1 : ℝ)*b at he
  have h0 : m 0 = n 0 := by
    by_contra hn
    have hd : (m 0 : ℤ) - (n 0 : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
    apply h.ne_rational ((n 1 : ℤ) - (m 1 : ℤ)) ((m 0 : ℤ) - (n 0 : ℤ))
    apply (div_eq_div_iff hb.ne' (by exact_mod_cast hd : ((↑((m 0 : ℤ) - (n 0 : ℤ))) : ℝ) ≠ 0)).mpr
    simp only [Int.cast_sub, Int.cast_natCast]
    linear_combination he
  have h1 : m 1 = n 1 := by
    rw [h0] at he
    have hh := add_left_cancel he
    exact_mod_cast (mul_right_cancel₀ hb.ne' hh)
  apply Finsupp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1

end DML.Eigen
