module

public import FractionOrder
public import DivisorChart

/-! Check the exceptional order of a rational expression by comparing
the lowest powers in its numerator and denominator. -/
@[expose] public noncomputable section
namespace DML.Eigen

variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {W : AddValuation F (WithTop ℤ)} {x y : F}

def FractionTest (K : Type) [Field K] [Algebra K F] (x y r : F) (d : ℕ) : Prop :=
  ∃ A B : Polynomial (Polynomial K), A ≠ 0 ∧ B ≠ 0 ∧
    r = evaluateChart (x/y) y A / evaluateChart (x/y) y B ∧
    d + B.natTrailingDegree ≤ A.natTrailingDegree

theorem DivisorChart.fraction_iff (E : DivisorChart K W x y) {r : F} (hr : r ≠ 0)
    (d : ℕ) : FractionTest K x y r d ↔ ↑(d:ℤ) ≤ W r := by
  have eq (A B : Polynomial (Polynomial K)) (ha : A ≠ 0) (hb : B ≠ 0)
      (he : r = evaluateChart (x/y) y A / evaluateChart (x/y) y B) :
      d + B.natTrailingDegree ≤ A.natTrailingDegree ↔ ↑(d:ℤ) ≤ W r := by
    rw [he,W.map_div,value_evaluateChart W _ _ E.hy E.direction A ha,
      value_evaluateChart W _ _ E.hy E.direction B hb,
      ← WithTop.LinearOrderedAddCommGroup.coe_sub,WithTop.coe_le_coe,le_sub_iff_add_le]
    exact_mod_cast Iff.rfl
  constructor
  · rintro ⟨A,B,ha,hb,he,h⟩
    exact (eq A B ha hb he).mp h
  intro h
  obtain ⟨A,B,he⟩ := exceptional_fractions x y E.parameter_ne E.gen r
  have ha : A ≠ 0 := fun e => hr (by rw [he,e,map_zero,zero_div])
  have hb : B ≠ 0 := fun e => hr (by rw [he,e,map_zero,div_zero])
  exact ⟨A,B,ha,hb,he,(eq A B ha hb he).mpr h⟩

theorem DivisorChart.first (E : DivisorChart K W x y) : W x = 1 := by
  have h : W (x/y * y) = 1 := by rw [W.map_mul,E.parameter_value,E.hy,zero_add]
  rwa [div_mul_cancel₀ _ E.parameter_ne] at h

end DML.Eigen
