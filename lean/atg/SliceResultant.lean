module
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace DML.ProjectivePlane

open Polynomial

private theorem aux {K : Type} [Field K] [IsAlgClosed K]
    (a b : Polynomial K) (m : ℕ) (ha : a.natDegree ≤ m)
    (hb : b.natDegree ≤ m) (hi : a.coeff m ≠ 0)
    (h : ∀ t : K, a.eval t ≠ 0 ∨ b.eval t ≠ 0) :
    resultant a b m m ≠ 0 := by
  have hd : a.natDegree = m := le_antisymm ha (le_natDegree_of_ne_zero hi)
  have hc : IsCoprime a b := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K a b).2
    simpa using h
  have hn : resultant a b m b.natDegree ≠ 0 := by
    simpa only [← hd] using (resultant_ne_zero a b hc)
  rw [show m = b.natDegree + (m - b.natDegree) from (Nat.add_sub_of_le hb).symm]
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl]
  exact mul_ne_zero (pow_ne_zero _ (by simpa [Nat.add_sub_of_le hb] using hi)) (by simpa [Nat.add_sub_of_le hb] using hn)

public theorem slice_resultant_ne {K : Type} [Field K] [IsAlgClosed K]
    (a b : Polynomial K) (m : ℕ) (ha : a.natDegree ≤ m) (hb : b.natDegree ≤ m)
    (hi : a.coeff m ≠ 0 ∨ b.coeff m ≠ 0)
    (h : ∀ t : K, a.eval t ≠ 0 ∨ b.eval t ≠ 0) :
    Polynomial.resultant a b m m ≠ 0 := by
  rcases hi with hi | hi
  · exact aux a b m ha hb hi h
  · rw [resultant_comm]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (aux b a m hb ha hi (fun t => (h t).symm))

end DML.ProjectivePlane
