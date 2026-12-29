module

public import VectorGerm
public import LinearTransport
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! Test polynomial derivatives on the generalized eigenspaces of
the linear field. No diagonalizability assumption is needed. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open MvPolynomial Matrix
open scoped Matrix

variable {K : Type} [Field K]

def IsValue (M : Mat K) (a : K) : Prop :=
  ∃ x : Triple K, x ≠ 0 ∧ M *ᵥ x = a • x

theorem isValue_of_generalized {M : Mat K} {a : K} {x : Triple K}
    (hx : x ∈ Module.End.maxGenEigenspace M.toLin' a) (hn : x ≠ 0) : IsValue M a := by
  obtain ⟨k,hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
  clear hx
  induction k generalizing x with
  | zero =>
    rw [pow_zero,Module.End.one_apply] at hk
    exact (hn hk).elim
  | succ k ih =>
    rw [pow_succ,Module.End.mul_apply] at hk
    by_cases h : (M.toLin' - a • 1) x = 0
    · refine ⟨x,hn,?_⟩
      exact sub_eq_zero.mp (show M *ᵥ x - a • x = 0 from h)
    exact ih h hk

def annihilator (P : Form K) : Submodule K (Triple K) where
  carrier := {x | dir (fun i => C (x i)) P = 0}
  zero_mem' := by simp [dir]
  add_mem' := by
    intro u v hu hv
    change dir _ _ = _
    simp only [dir,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) (show dir (fun i => C (u i)) P = 0 from hu)
      (show dir (fun i => C (v i)) P = 0 from hv)).trans (zero_add _)
  smul_mem' := by
    intro c u hu
    change dir _ _ = _
    change dir (fun i => C (u i)) P = 0 at hu
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,dir_mul_vector,hu,mul_zero]

theorem annihilator_top [IsAlgClosed K] {P : Form K} (M : Mat K)
    (h : ∀ a : K, IsValue M a → Module.End.maxGenEigenspace M.toLin' a ≤ annihilator P) :
    annihilator P = ⊤ := by
  apply top_unique
  rw [← Module.End.iSup_maxGenEigenspace_eq_top M.toLin']
  refine iSup_le fun a x hx => ?_
  by_cases he : x = 0
  · rw [he]; exact zero_mem _
  exact h a (isValue_of_generalized hx he) hx

theorem homogeneous_vanish [CharZero K] {P : Form K} {d : ℕ} (hd : 0 < d)
    (hp : P.IsHomogeneous d) (h : annihilator P = ⊤) : P = 0 := by
  have hz (i : Fin 3) : pderiv i P = 0 := by
    have he : (Pi.single i 1 : Triple K) ∈ annihilator P := by rw [h]; trivial
    change dir (fun j => C ((Pi.single i 1 : Triple K) j)) P = 0 at he
    simpa [dir,Pi.single_apply,apply_ite,ite_mul] using he
  have he := hp.sum_X_mul_pderiv
  simp only [hz,mul_zero,Finset.sum_const_zero,nsmul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr hd.ne')

end DML.ProjectivePlane
