module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DML.Eigen
open Matrix
open scoped Matrix

theorem matrix_nonneg_of_boundary {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℝ) (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (G *ᵥ x))
    (hoff : ∀ i j, i ≠ j → G i j ≤ 0) (t : ι) (x : ι → ℝ)
    (hxt : x t = 0) (hx : ∀ i, i ≠ t → 0 ≤ (G *ᵥ x) i) :
    ∀ i, 0 ≤ x i := by
  classical
  let n : ι → ℝ := fun i => max (-x i) 0
  let a : ι → ℝ := fun i => max (x i) 0
  have hn (i) : 0 ≤ n i := le_max_right _ _
  have ha (i) : 0 ≤ a i := le_max_right _ _
  have hnt : n t = 0 := by simp [n,hxt]
  have hna (i) : n i * a i = 0 := by
    rcases le_total 0 (x i) with h | h
    · simp [n,a,max_eq_right (neg_nonpos.mpr h),max_eq_left h]
    · simp [n,a,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
  have hsplit : x = a - n := by
    funext i
    exact (max_zero_sub_max_neg_zero_eq_self (x i)).symm
  have hnGx : 0 ≤ n ⬝ᵥ (G *ᵥ x) := by
    change 0 ≤ ∑ i, n i * (G *ᵥ x) i
    apply Finset.sum_nonneg
    intro i _
    by_cases hi : i = t
    · subst i
      rw [hnt,zero_mul]
    · exact mul_nonneg (hn i) (hx i hi)
  have hnGa : n ⬝ᵥ (G *ᵥ a) ≤ 0 := by
    change (∑ i, n i * (∑ j, G i j * a j)) ≤ 0
    apply Finset.sum_nonpos
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_nonpos
    intro j _
    by_cases hij : i = j
    · subst j
      rw [← mul_assoc, mul_comm (n i) (G i i), mul_assoc, hna, mul_zero]
    · exact mul_nonpos_of_nonneg_of_nonpos (hn i)
        (mul_nonpos_of_nonpos_of_nonneg (hoff i j hij) (ha j))
  have hn0 : n = 0 := by
    by_contra hn0
    have hh := hpos n hn0
    rw [hsplit, Matrix.mulVec_sub, dotProduct_sub] at hnGx
    linarith
  intro i
  have hi : n i = 0 := congrFun hn0 i
  have hh : -x i ≤ n i := le_max_left _ _
  linarith

end DML.Eigen
