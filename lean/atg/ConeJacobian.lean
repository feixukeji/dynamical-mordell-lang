module
public import DirectionNonzero
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public noncomputable section
namespace DML.ProjectivePlane

def coneJac {K : Type} [Field K] (F : Fin 3 → Form K) :
    Matrix (Fin 3) (Fin 3) (Form K) :=
  Matrix.of (fun i j => MvPolynomial.pderiv j (F i))

theorem cone_det_ne {K : Type} [Field K] [CharZero K] (F : Fin 3 → Form K)
    (hi : Function.Injective (MvPolynomial.aeval F : Form K →ₐ[K] Form K)) :
    (coneJac F).det ≠ 0 := by
  classical
  intro hz
  obtain ⟨v,hv,hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  apply direction_nonzero F hi v hv
  funext i
  have hh := congrFun hzero i
  simpa [coneJac, Matrix.mulVec, dotProduct, dir, mul_comm] using hh

theorem cone_det_degree {K : Type} [Field K] (F : Fin 3 → Form K)
    {d : ℕ} (h : ∀ i, (F i).IsHomogeneous d) :
    (coneJac F).det.totalDegree ≤ 3 * (d - 1) := by
  classical
  apply MvPolynomial.IsHomogeneous.totalDegree_le
  rw [Matrix.det_apply]
  apply MvPolynomial.IsHomogeneous.sum
  intro σ _
  have hp := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i => coneJac F (σ i) i) (fun _ => d - 1)
    (by intro i _; exact (h (σ i)).pderiv)
  have hp' : (∏ i, coneJac F (σ i) i).IsHomogeneous (3 * (d - 1)) := by
    simpa using hp
  convert hp'.C_mul ((Equiv.Perm.sign σ : ℤ) : K) using 1
  simp [Units.smul_def, zsmul_eq_mul]

end DML.ProjectivePlane
