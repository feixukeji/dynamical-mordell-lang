module

public import LineCoordinates
public import LineParam

/-! An equation for a given coordinate line, first checked at closed points. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open scoped Matrix

set_option backward.isDefEq.respectTransparency false in
theorem exists_equation_relMat {K : Type} [Field K] [IsAlgClosed K]
    (A : Matrix (Fin 3) (Fin 2) Γ(Sp K, ⊤)) (h : PSpace.MatInj A) :
    ∃ t : (space K).Raw, (hyperplane K).Reg t ∧
      ∀ p : space K, IsClosed {p} →
        (¬ IsUnit (t p) ↔ p ∈ Set.range (PSpace.relMat A h).hom) := by
  classical
  let b : (Sp K).pt K := ⟨𝟙 _⟩
  let B : Matrix (Fin 3) (Fin 2) K := A.map b.evalTop
  obtain ⟨c, hc, hs⟩ := DML.Equations.dependent (by decide : 2 < 3) B.transpose
  have hcol : ∀ j : Fin 2, ∑ i, c i * B i j = 0 := hs
  have he := annihilates_mulVec_of_columns hcol
  let t := DML.Equations.combination (base K) (PSpace.relX (Sp K)) c
  refine ⟨t, DML.Equations.reg_combination _ _ (PSpace.reg_relX _) _, ?_⟩
  exact combination_relMat_iff A h c hc he

end DML.ProjectivePlane
