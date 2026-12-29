import LineParam

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence

set_option backward.isDefEq.respectTransparency false in
theorem complete_two {K : Type} [Field K] (v : Fin 2 → K) (hv : v ≠ 0) :
    ∃ A : Matrix (Fin 2) (Fin 2) K, IsUnit A.det ∧ A.mulVec ![0,1] = v := by
  classical
  by_cases h : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1
      apply hv
      funext i
      fin_cases i <;> simp_all
    refine ⟨!![1, v 0; 0, v 1], ?_, ?_⟩
    · simpa [Matrix.det_fin_two] using (isUnit_iff_ne_zero.mpr h1)
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨!![0, v 0; 1, v 1], ?_, ?_⟩
    · simpa [Matrix.det_fin_two] using (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr h))
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

set_option backward.isDefEq.respectTransparency false in
theorem transport_two {K : Type} [Field K] (v w : Fin 2 → K)
    (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ A B : Matrix (Fin 2) (Fin 2) K,
      B * A = 1 ∧ A * B = 1 ∧ A.mulVec v = w := by
  classical
  obtain ⟨C,hC,hCv⟩ := complete_two v hv
  obtain ⟨D,hD,hDw⟩ := complete_two w hw
  refine ⟨D*C⁻¹, C*D⁻¹, ?_, ?_, ?_⟩
  · rw [mul_assoc C, ← mul_assoc D⁻¹, Matrix.nonsing_inv_mul D hD,
      one_mul, Matrix.mul_nonsing_inv C hC]
  · rw [mul_assoc D, ← mul_assoc C⁻¹, Matrix.nonsing_inv_mul C hC,
      one_mul, Matrix.mul_nonsing_inv D hD]
  · rw [← hCv, Matrix.mulVec_mulVec, mul_assoc, Matrix.nonsing_inv_mul C hC,
      mul_one, hDw]

end DML.ProjectivePlane
