module

public import FullSplittingFamily
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem sections_cover_over_algClosed {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {P : Scheme.{0}} (t : P ⟶ Sp Ω) [IsFinite t] {r : ℕ}
    (v : Fin r → (Sp Ω ⟶ P)) (hv : ∀ i, v i ≫ t = 𝟙 _)
    (hinj : Function.Injective v)
    (hr : t.finrank (IsLocalRing.closedPoint Ω) = r) :
    Function.Surjective (fun i => v i (IsLocalRing.closedPoint Ω)) := by
  classical
  have := t.finite_of_isFinite_field
  let _ := Fintype.ofFinite P
  have hi : Function.Injective (fun i => v i (IsLocalRing.closedPoint Ω)) := by
    intro i j h
    apply hinj
    have he : (⟨v i⟩ : P.pt Ω) = ⟨v j⟩ := by
      apply Scheme.pt.rational_ext t
      · apply Scheme.pt.ext
        change v i ≫ t = Sp.map (RingHom.id Ω)
        simpa using hv i
      · apply Scheme.pt.ext
        change v j ≫ t = Sp.map (RingHom.id Ω)
        simpa using hv j
      · exact h
    exact congrArg Scheme.pt.hom he
  have hc : Fintype.card P ≤ r := by
    have hh := t.finrank_field (IsLocalRing.closedPoint Ω)
    rw [hr] at hh
    have hl : (Fintype.card P : ℕ∞) ≤ ∑ x : P, Module.length (P.Os x) (P.Os x) := by
      calc
        _ = ∑ _ : P, (1 : ℕ∞) := by simp
        _ ≤ _ := Finset.sum_le_sum fun x _ => Order.one_le_iff_pos.mpr Module.length_pos
    rw [← hh] at hl
    exact ENat.natCast_le_natCast.mp hl
  exact ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hi, le_antisymm (Fintype.card_le_of_injective _ hi) (by simpa using hc)⟩).2

end DML.Ramification
