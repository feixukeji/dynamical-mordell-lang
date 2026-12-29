import ChainDefect
import PlanePencilReduction
import FullCycles
import DefectChange
import RateCriterion

/-! On the algebraic closure of a finitely generated field, a failure
forces some maximal cycle to lose order already at one step. The
order is tested on the original endomorphism. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function

open DML.Extension IsLocalRing

variable (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))

include hf hd hp

theorem algebraic_order_defect {E : Type} [Field E] [CharZero E]
    [Algebra E K] [Algebra.IsAlgebraic E K] (fg : (⊤ : IntermediateField ℚ E).FG)
    (bad : ¬ SchemeDML f) : OrderDefect f d := by
  obtain ⟨L,hL,_⟩ := fg_subfield (F := K) fg
  have chain := plane_chain_failure L hL f hf bad
  obtain ⟨_,_,_,⟨x,hx,hi⟩,_⟩ := closed_obstruction f hf
    (fun h => bad (FieldDML.to_scheme _ _ _ h))
  exact chain.order_defect hf hd hp hx hi

end DML.ProjectivePlane
