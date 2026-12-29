import CurveNormalization

noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta.Geometry

namespace DML.Ramification

/-- Regularity of a square at a smooth curve point implies regularity of
    its square root. -/
theorem curve_square_regular {k : Type} [Field k] {C : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral C] {π : C ⟶ Sp k} (h : SmoothN π 1)
    (p : C) (z : C.functionField) (a : C.presheaf.stalk p)
    (ha : algebraMap (C.presheaf.stalk p) C.functionField a = z^2) :
    ∃ b : C.presheaf.stalk p, algebraMap (C.presheaf.stalk p) C.functionField b = z := by
  have : ValuationRing (C.presheaf.stalk p) := curve_valuation h p
  have : IsIntegrallyClosed (C.presheaf.stalk p) := inferInstance
  apply IsIntegrallyClosed.isIntegral_iff.mp
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [← ha]
  exact isIntegral_algebraMap

end DML.Ramification

namespace DML.Ramification

/-- A rational function regular at every point other than the marked point. -/
def RegularAway {C : Scheme.{0}} [AlgebraicGeometry.IsIntegral C]
    (p : C) (z : C.functionField) : Prop :=
  ∀ q : C, q ≠ p → ∃ a : C.presheaf.stalk q,
    algebraMap (C.presheaf.stalk q) C.functionField a = z

theorem regularAway_square {k : Type} [Field k] {C : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral C] {π : C ⟶ Sp k} (h : SmoothN π 1)
    (p : C) {z : C.functionField} (hz : RegularAway p (z^2)) :
    RegularAway p z := by
  intro q hq
  obtain ⟨a, ha⟩ := hz q hq
  exact curve_square_regular h q z a ha

end DML.Ramification
