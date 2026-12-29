module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DML.Eigen
open Matrix
open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def realMatrix (T : Matrix ι ι ℤ) : Matrix ι ι ℝ := T.map (Int.castRingHom ℝ)

def gram (T : Matrix ι ι ℤ) : Matrix ι ι ℝ := (realMatrix T)ᵀ * realMatrix T

omit [DecidableEq ι] in
theorem gram_symm (T : Matrix ι ι ℤ) : (gram T)ᵀ = gram T := by
  simp [gram, Matrix.transpose_mul]

omit [DecidableEq ι] in
private theorem realMatrix_mul (T U : Matrix ι ι ℤ) :
    realMatrix (T * U) = realMatrix T * realMatrix U :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

omit [Fintype ι] in
private theorem realMatrix_one : realMatrix (1 : Matrix ι ι ℤ) = 1 := by
  exact Matrix.map_one _ (by simp) (by simp)

theorem gram_pos (T U : Matrix ι ι ℤ) (hUT : U * T = 1) :
    ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (gram T *ᵥ x) := by
  intro x hx
  have hBA : realMatrix U * realMatrix T = 1 := by
    rw [← realMatrix_mul, hUT, realMatrix_one]
  have hAx : realMatrix T *ᵥ x ≠ 0 := by
    intro he
    have hh := congrArg (fun v => realMatrix U *ᵥ v) he
    rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec, Matrix.mulVec_zero] at hh
    exact hx hh
  have hd : x ⬝ᵥ (gram T *ᵥ x) =
      (realMatrix T *ᵥ x) ⬝ᵥ (realMatrix T *ᵥ x) := by
    unfold gram
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hd]
  have hn : 0 ≤ (realMatrix T *ᵥ x) ⬝ᵥ (realMatrix T *ᵥ x) := by
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  exact lt_of_le_of_ne hn (fun h => hAx (dotProduct_self_eq_zero.mp h.symm))

theorem gram_inverse_column (T U : Matrix ι ι ℤ)
    (hTU : T * U = 1) (hUT : U * T = 1) (t : ι) :
    ∃ z : ι → ℤ, gram T *ᵥ (fun i => (z i : ℝ)) = Pi.single t 1 ∧
      z t = ∑ j, U t j * U t j := by
  classical
  let A := realMatrix T
  let B := realMatrix U
  have hAB : A * B = 1 := by rw [← realMatrix_mul, hTU, realMatrix_one]
  have hBA : B * A = 1 := by rw [← realMatrix_mul, hUT, realMatrix_one]
  have hG : gram T * (B * Bᵀ) = 1 := by
    change (Aᵀ * A) * (B * Bᵀ) = 1
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Aᵀ A B, hAB, Matrix.mul_one,
      ← Matrix.transpose_mul, hBA, Matrix.transpose_one]
  let z : ι → ℤ := fun i => (U * Uᵀ) i t
  have hz : (fun i => (z i : ℝ)) = (B * Bᵀ) *ᵥ Pi.single t 1 := by
    rw [Matrix.mulVec_single_one]
    funext i
    simp [z,B,realMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.col]
  refine ⟨z, ?_, ?_⟩
  · rw [hz, Matrix.mulVec_mulVec, hG, Matrix.one_mulVec]
  · simp [z, Matrix.mul_apply, Matrix.transpose_apply]

end DML.Eigen
