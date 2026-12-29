module

public import ClusterSeries
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Module

set_option backward.isDefEq.respectTransparency false in
theorem series_not_constant {K F : Type} [Field K] [Field F] [Algebra K F]
    {z : Fin 2 → F} {V : AddValuation F (WithTop ℤ)} {k n : ℕ}
    (h : HasSeries K z V k n 2)
    (hi : Function.Injective (aeval z : Poly K →ₐ[K] F)) :
    ∃ P Q : Poly K, P.totalDegree ≤ k ∧ Q.totalDegree ≤ k ∧
      ↑(n:ℤ) ≤ V (aeval z P) ∧ ↑(n:ℤ) ≤ V (aeval z Q) ∧ Q ≠ 0 ∧
      aeval z P / aeval z Q ∉ (⊥ : IntermediateField K F) := by
  classical
  obtain ⟨W,hd,hW⟩ := h
  let b := Module.finBasis K W
  let i : Fin (Module.finrank K W) := ⟨0,by omega⟩
  let j : Fin (Module.finrank K W) := ⟨1,by omega⟩
  have hij : i ≠ j := by intro hh; have := congrArg Fin.val hh; dsimp [i,j] at this; omega
  let p := b i
  let q := b j
  have hq : q ≠ 0 := b.ne_zero j
  have hpq (c : K) : c • q ≠ p := by
    intro hh
    have he := congrArg (fun w : W => b.repr w i) hh
    simp [p,q, hij.symm] at he
  let E : W →ₗ[K] F := (aeval z : Poly K →ₐ[K] F).toLinearMap.comp
    ((assemble K (k+1)).comp W.subtype)
  have hE : Function.Injective E := hi.comp ((assemble_injective K _).comp Subtype.val_injective)
  let P := assemble K (k+1) (p : Triangle (k+1) → K)
  let Q := assemble K (k+1) (q : Triangle (k+1) → K)
  have hQ : Q ≠ 0 := by
    intro hh
    apply hq
    apply Subtype.ext
    apply assemble_injective K (k+1)
    simpa only [Q, map_zero, Submodule.coe_zero] using hh
  have hEQ : E q ≠ 0 := by
    intro hh
    apply hq
    exact hE (hh.trans E.map_zero.symm)
  refine ⟨P,Q,?_,?_,hW _ p.property,hW _ q.property,hQ,?_⟩
  · simpa [P] using assemble_totalDegree K (k+1) (p : Triangle (k+1) → K)
  · simpa [Q] using assemble_totalDegree K (k+1) (q : Triangle (k+1) → K)
  · intro hh
    obtain ⟨c,hc⟩ := IntermediateField.mem_bot.mp hh
    have he : E p = algebraMap K F c * E q := ((eq_div_iff hEQ).mp hc).symm
    apply hpq c
    apply hE
    rw [map_smul]
    rw [he, Algebra.smul_def]

end DML.Eigen
