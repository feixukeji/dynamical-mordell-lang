module

public import ExceptionalOrder
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public noncomputable section
namespace DML.Eigen

theorem exceptional_fractions {K F : Type} [Field K] [Field F] [Algebra K F]
    (x y : F) (hy : y ≠ 0) (h : IntermediateField.adjoin K ({x,y} : Set F) = ⊤) :
    ∀ a : F, ∃ P Q : Polynomial (Polynomial K),
      a = evaluateChart (K := K) (x/y) y P / evaluateChart (K := K) (x/y) y Q := by
  classical
  let φ := evaluateChart (K := K) (x/y) y
  let S : IntermediateField K F :=
    { carrier := {a | ∃ P Q, φ Q ≠ 0 ∧ a = φ P / φ Q}
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro a b ⟨P,Q,hQ,rfl⟩ ⟨R,S,hS,rfl⟩
        refine ⟨P*S + Q*R, Q*S, by simpa using mul_ne_zero hQ hS, ?_⟩
        simp only [map_add,map_mul]
        exact div_add_div _ _ hQ hS
      mul_mem' := by
        rintro a b ⟨P,Q,hQ,rfl⟩ ⟨R,S,hS,rfl⟩
        refine ⟨P*R,Q*S,by simpa using mul_ne_zero hQ hS,?_⟩
        simp only [map_mul]
        exact div_mul_div_comm _ _ _ _
      inv_mem' := by
        rintro a ⟨P,Q,hQ,rfl⟩
        by_cases hP : φ P = 0
        · exact ⟨0,1,by simp,by simp [hP]⟩
        · exact ⟨Q,P,hP,by rw [inv_div]⟩
      algebraMap_mem' := by
        intro c
        refine ⟨Polynomial.C (Polynomial.C c), 1, by simp, ?_⟩
        simp [φ,evaluateChart] }
  have hx : x ∈ S := by
    have hy' : y ∈ S := by
      exact ⟨Polynomial.X,1,by simp,by simp [φ,evaluateChart]⟩
    have hr : x / y ∈ S := by
      exact ⟨Polynomial.C Polynomial.X,1,by simp,by simp [φ,evaluateChart]⟩
    have := S.mul_mem hr hy'
    simpa [hy] using this
  have hy' : y ∈ S := ⟨Polynomial.X,1,by simp,by simp [φ,evaluateChart]⟩
  have ht : (⊤ : IntermediateField K F) ≤ S := by
    rw [← h]
    exact IntermediateField.adjoin_le_iff.mpr (by simpa using Set.pair_subset hx hy')
  intro a
  obtain ⟨P,Q,_,he⟩ := ht (show a ∈ (⊤ : IntermediateField K F) from trivial)
  exact ⟨P,Q,he⟩

end DML.Eigen
