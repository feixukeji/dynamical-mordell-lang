module

public import AlgebraicTests
public import RationalTests

/-! Northcott tests over all finitely generated fields of characteristic zero.
No choice of transcendence basis or height package on the field is required. -/
@[expose] public noncomputable section
namespace DML.Specialization
open IntermediateField

variable {K : Type} [Field K] [CharZero K] (L : Type) [Field L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] [IsAlgClosed L]

theorem generated_tests (hK : (⊤ : IntermediateField ℚ K).FG) : Nonempty (Tests K L) := by
  suffices Nonempty (Tests (⊤ : IntermediateField ℚ K) L) by
    obtain ⟨s⟩ := this
    exact ⟨s.restrict (topEquiv.symm.toAlgHom.toRingHom)⟩
  refine induction_on_adjoin_fg (fun E : IntermediateField ℚ K => Nonempty (Tests E L)) ?_ ?_ ⊤ hK
  · exact ⟨(Tests.numberField (algebraMap ℚ L)).restrict (botEquiv ℚ K).toAlgHom.toRingHom⟩
  intro E x hE
  obtain ⟨s⟩ := hE
  change Nonempty (Tests (↥E⟮x⟯) L)
  by_cases h : IsAlgebraic E x
  · exact ⟨s.algebraic (adjoin.powerBasis h.isIntegral)⟩
  · exact ⟨s.rational.restrict (RatFunc.algEquivOfTranscendental x h).symm.toAlgHom.toRingHom⟩

theorem exists_tests (hK : (⊤ : IntermediateField ℚ K).FG) :
    Nonempty (Tests K (AlgebraicClosure ℚ)) :=
  generated_tests (AlgebraicClosure ℚ) hK

end DML.Specialization
