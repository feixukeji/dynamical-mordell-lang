module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open Matrix Polynomial
open scoped Matrix

private theorem eigen_iff_root {K : Type} [Field K] (M : Matrix (Fin 3) (Fin 3) K)
    (μ : K) :
    (∃ x : Fin 3 → K, x ≠ 0 ∧ M *ᵥ x = μ • x) ↔ M.charpoly.IsRoot μ := by
  have hs : Matrix.scalar (Fin 3) μ = μ • (1 : Matrix (Fin 3) (Fin 3) K) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar_apply, h,
      smul_eq_mul]
  have he (x : Fin 3 → K) :
      (Matrix.scalar (Fin 3) μ - M) *ᵥ x = 0 ↔ M *ᵥ x = μ • x := by
    rw [Matrix.sub_mulVec, hs, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
    exact eq_comm
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  exact ⟨fun ⟨x,hx,heq⟩ => ⟨x,hx,(he x).mpr heq⟩,
    fun ⟨x,hx,heq⟩ => ⟨x,hx,(he x).mp heq⟩⟩

theorem nonzero_eigenvalue {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (M : Matrix (Fin 3) (Fin 3) K) (hM : M^3 ≠ 0) :
    ∃ μ : K, μ ≠ 0 ∧ ∃ x : Fin 3 → K, x ≠ 0 ∧ M *ᵥ x = μ • x := by
  classical
  by_contra! h
  have hroot (a : K) (ha : a ∈ M.charpoly.roots) : a = 0 := by
    have hh := (Polynomial.mem_roots M.charpoly_monic.ne_zero).mp ha
    obtain ⟨x,hx,he⟩ := (eigen_iff_root M a).mpr hh
    by_contra hn
    exact h a hn x hx he
  have hcard : M.charpoly.roots.card = 3 := by
    rw [← (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim]
    decide
  have hr : M.charpoly.roots = Multiset.replicate 3 0 := by
    calc
      M.charpoly.roots = Multiset.replicate M.charpoly.roots.card 0 :=
        Multiset.eq_replicate_card.mpr hroot
      _ = _ := by rw [hcard]
  have hp : M.charpoly = Polynomial.X ^ 3 := by
    have hh := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
      M.charpoly_monic ((IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots.symm)
    rw [hr] at hh
    simpa [pow_succ, mul_assoc] using hh.symm
  apply hM
  have hh := Matrix.aeval_self_charpoly M
  rw [hp,map_pow,Polynomial.aeval_X] at hh
  exact hh

theorem eigenvalues_finite_card {K : Type} [Field K]
    (M : Matrix (Fin 3) (Fin 3) K) :
    {μ : K | ∃ x : Fin 3 → K, x ≠ 0 ∧ M *ᵥ x = μ • x}.Finite ∧
      {μ : K | ∃ x : Fin 3 → K, x ≠ 0 ∧ M *ᵥ x = μ • x}.ncard ≤ 3 := by
  classical
  have hs : {μ : K | ∃ x : Fin 3 → K, x ≠ 0 ∧ M *ᵥ x = μ • x} =
      (M.charpoly.roots.toFinset : Set K) := by
    ext μ
    simp only [Set.mem_ofPred_eq, Multiset.mem_toFinset, Finset.mem_coe]
    exact (eigen_iff_root M μ).trans (Polynomial.mem_roots M.charpoly_monic.ne_zero).symm
  rw [hs]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans_eq (by rw [Matrix.charpoly_natDegree_eq_dim]; decide))

end DML.ProjectivePlane
