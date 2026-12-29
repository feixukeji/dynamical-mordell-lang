module

public import LineTowerOver

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem descend_line_over_fg {F K : Type} [Field F] [CharZero F] [Field K]
    [Algebra F K] [CharZero K] (hF : (⊤ : IntermediateField ℚ F).FG)
    (f : source K ⟶ source K) (hf : f ≫ lineBase K = lineBase K) :
    ∃ (E : IntermediateField F K) (_ : (⊤ : IntermediateField ℚ E).FG) (g : source E ⟶ source E),
      g ≫ lineBase E = lineBase E ∧
      f ≫ prod.map (Sp.map (algebraMap E K)) (𝟙 (PSpace (Fin 2))) =
        prod.map (Sp.map (algebraMap E K)) (𝟙 (PSpace (Fin 2))) ≫ g := by
  obtain ⟨E,hE,g,hg,he⟩ := descend_line_over (F := F) f hf
  have : Algebra.EssFiniteType ℚ F := IntermediateField.fg_top_iff.mp hF
  have : Algebra.EssFiniteType F E := IntermediateField.essFiniteType_iff.mpr hE
  have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq fun q => by simp
  have hE' : (⊤ : IntermediateField ℚ E).FG :=
    IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.comp ℚ F E)
  exact ⟨E,hE',g,hg,he⟩

end DML.ProjectivePlane
