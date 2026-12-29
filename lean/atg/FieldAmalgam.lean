import GeomIntegralDescent

noncomputable section
namespace DML.Product

set_option linter.style.haveILetI false in
theorem field_amalgam {F K E : Type} [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra F E] :
    ∃ (M : Type) (_ : Field M) (_ : Algebra F M),
      Nonempty (K →ₐ[F] M) ∧ Nonempty (E →ₐ[F] M) := by
  classical
  let T := TensorProduct F K E
  have : Nontrivial T := inferInstance
  obtain ⟨m,hm⟩ := Ideal.exists_maximal T
  letI : m.IsMaximal := hm
  let M := T ⧸ m
  letI : Field M := Ideal.Quotient.field m
  let t : T →ₐ[F] M := Ideal.Quotient.mkₐ F m
  exact ⟨M,inferInstance,inferInstance,⟨t.comp Algebra.TensorProduct.includeLeft⟩,
    ⟨t.comp Algebra.TensorProduct.includeRight⟩⟩

end DML.Product
