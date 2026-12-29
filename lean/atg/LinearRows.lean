module
public import VectorCenter
public import FormDerivation
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open MvPolynomial

theorem exists_linear_row {K : Type} [Field K] (P : Form K) (hp : P.IsHomogeneous 1) :
    ∃ a : Fin 3 → K, P = linForm a := by
  classical
  have h : P ∈ Submodule.span K (Set.range (MvPolynomial.X : Fin 3 → Form K)) := by
    rw [← MvPolynomial.homogeneousSubmodule_one_eq_span_X]
    exact hp
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp h
  exact ⟨a, by simpa only [linForm, MvPolynomial.smul_eq_C_mul] using ha.symm⟩

theorem eval_linForm {K : Type} [Field K] (a x : Fin 3 → K) :
    MvPolynomial.eval x (linForm a) = ∑ i, a i * x i := by
  classical
  simp [linForm]

theorem dir_linForm {K : Type} [Field K] (D : Fin 3 → Form K) (a : Fin 3 → K) :
    dir D (linForm a) = ∑ i, MvPolynomial.C (a i) * D i := by
  classical
  simp only [linForm, dir, map_sum, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X]
  simp [Pi.single_apply, mul_comm]

end DML.ProjectivePlane
