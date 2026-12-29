module
public import GeneratedClosure

@[expose] public noncomputable section
namespace DML.ProjectivePlane

theorem fg_subfield {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F]
    [Algebra K F] [Algebra.IsAlgebraic K F] (fg : (⊤ : IntermediateField ℚ K).FG) :
    ∃ E : IntermediateField ℚ F, E.FG ∧ Algebra.IsAlgebraic E F := by
  classical
  have he : algebraMap ℚ F = (algebraMap K F).comp (algebraMap ℚ K) :=
    Subsingleton.elim _ _
  let _ : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq
    (fun x => DFunLike.congr_fun he x)
  let φ : K →ₐ[ℚ] F := IsScalarTower.toAlgHom ℚ K F
  refine ⟨φ.fieldRange, ?_, ?_⟩
  · obtain ⟨t, ht, he⟩ := IntermediateField.fg_def.mp fg
    apply IntermediateField.fg_def.mpr
    refine ⟨φ '' t, ht.image _, ?_⟩
    rw [← IntermediateField.adjoin_map, he, ← AlgHom.fieldRange_eq_map]
  · let _ : Algebra K φ.fieldRange := φ.equivFieldRange.toRingHom.toAlgebra
    have : IsScalarTower K ↥φ.fieldRange F := IsScalarTower.of_algebraMap_eq
      (fun _ => rfl)
    exact Algebra.IsAlgebraic.extendScalars
      (show Function.Injective (algebraMap K ↥φ.fieldRange) from φ.equivFieldRange.injective)

end DML.ProjectivePlane
