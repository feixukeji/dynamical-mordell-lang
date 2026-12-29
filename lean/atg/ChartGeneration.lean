module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public noncomputable section
namespace DML.Eigen

theorem rational_expression {K F : Type} [Field K] [Field F] [Algebra K F]
    (z : Fin 2 → F) (h : IntermediateField.adjoin K {z 0,z 1} = ⊤) (r : F) :
    ∃ P Q : MvPolynomial (Fin 2) K, r = MvPolynomial.aeval z P / MvPolynomial.aeval z Q := by
  have hz : Set.range z = {z 0,z 1} := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · intro hx
      rcases (Set.mem_insert_iff.mp hx) with hx | hx
      · exact ⟨0,hx.symm⟩
      · exact ⟨1,(Set.mem_singleton_iff.mp hx).symm⟩
  apply (IntermediateField.mem_adjoin_range_iff K z r).mp
  rw [hz,h]
  exact IntermediateField.mem_top

end DML.Eigen
