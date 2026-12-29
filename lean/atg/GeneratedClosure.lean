module

public import PrimeTransport
public import Mathlib.FieldTheory.FinTrdeg

/-! For two fields of the same finite absolute transcendence degree,
every embedding is algebraic. This allows a fixed geometric model to
be reused for finite extensions and different choices of embeddings. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]

theorem generated_extension (K E : Type) [Field K] [CharZero K] [Field E] [CharZero E]
    [Algebra K E] [FiniteDimensional K E] (h : (⊤ : IntermediateField ℚ K).FG) :
    (⊤ : IntermediateField ℚ E).FG := by
  have := IntermediateField.fg_top_iff.mp h
  have := Algebra.EssFiniteType.of_finiteType K E
  exact IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.comp ℚ K E)

theorem algebraic_trdeg (K E : Type) [Field K] [CharZero K] [Field E] [CharZero E]
    [Algebra K E] [Algebra.IsAlgebraic K E] :
    Algebra.trdeg ℚ E = Algebra.trdeg ℚ K := by
  rw [← trdeg_add_eq ℚ K (A := E),trdeg_eq_zero (R := K) (A := E),add_zero]

theorem same_trdeg_algebraic [Algebra K L] (hK : (⊤ : IntermediateField ℚ K).FG)
    (h : Algebra.trdeg ℚ K = Algebra.trdeg ℚ L) : Algebra.IsAlgebraic K L := by
  have := IntermediateField.fg_top_iff.mp hK
  have h₀ := trdeg_lt_aleph0 ℚ K
  have he := (trdeg_add_eq ℚ K (A := L)).trans h.symm
  have h₁ := (Cardinal.add_lt_aleph0_iff.mp (he.trans_lt h₀)).2
  have ht := congrArg Cardinal.toNat he
  rw [Cardinal.toNat_add h₀ h₁] at ht
  exact trdeg_eq_zero_iff.mp ((Cardinal.toNat_eq_zero.mp
    (show (Algebra.trdeg K L).toNat = 0 by omega)).resolve_right h₁.not_ge)

end DML.Ramification
