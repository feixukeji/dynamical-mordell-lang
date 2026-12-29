module

public import LineTower

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter
open OAI.NumberTheory.Transcendence.Spread

theorem descend_line_over {F K : Type} [Field F] [Field K] [Algebra F K]
    (f : source K ⟶ source K) (hf : f ≫ lineBase K = lineBase K) :
    ∃ (E : IntermediateField F K) (_ : E.FG) (g : source E ⟶ source E),
      g ≫ lineBase E = lineBase E ∧
      f ≫ prod.map (Sp.map (algebraMap E K)) (𝟙 (PSpace (Fin 2))) =
        prod.map (Sp.map (algebraMap E K)) (𝟙 (PSpace (Fin 2))) ≫ g := by
  classical
  let S := (RingTower.alg F K).spec
  let f' : (lineTower S).obj ⊤ ⟶ (lineTower S).obj ⊤ := f
  have hf' : f' ≫ lineForget S ⊤ = lineForget S ⊤ := hf
  have : IsLocallyNoetherian (S.obj ⊤) := inferInstanceAs (IsLocallyNoetherian (Sp K))
  obtain ⟨i,hi,g,hg,he⟩ := (line_descends S f' hf').exists_stage
  lift i to Finset K using hi
  let E := IntermediateField.adjoin F (i : Set K)
  exact ⟨E, IntermediateField.fg_adjoin_of_finite i.finite_toSet, g, hg, he.symm⟩

end DML.ProjectivePlane
