module

public import SurfaceColength
public import DivisorChart

/-! The filtration by integral valuation ideals. On a smooth surface
a centred valuation has finite colength in every degree. -/
@[expose] public noncomputable section
namespace DML.Ramification
open IsLocalRing
open scoped ENat
variable {R : Type} [CommRing R]

structure NonnegativeOrder (R : Type) [CommRing R] where
  v : AddValuation R (WithTop ℤ)
  nn : ∀ x, 0 ≤ v x

namespace NonnegativeOrder
variable (V : NonnegativeOrder R)

def cut (n : ℕ) : Ideal R where
  carrier := {x | ↑(n:ℤ) ≤ V.v x}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => (le_min hx hy).trans (V.v.map_add x y)
  smul_mem' r x hx := by
    change ↑(n:ℤ) ≤ V.v (r*x)
    rw [V.v.map_mul]
    exact le_trans hx (le_add_of_nonneg_left (V.nn r))

theorem mem_cut (n : ℕ) (x : R) : x ∈ V.cut n ↔ ↑(n:ℤ) ≤ V.v x := Iff.rfl

def cost (n : ℕ) : ℕ∞ := Module.length R (R ⧸ V.cut n)

theorem pow_le_cut (n : ℕ) : V.cut 1 ^ n ≤ V.cut n := by
  induction n with
  | zero =>
    intro x _
    rw [mem_cut,Nat.cast_zero,WithTop.coe_zero]
    exact V.nn x
  | succ n ih =>
    rw [pow_succ]
    apply Ideal.mul_le.mpr
    intro x hx y hy
    rw [mem_cut,V.v.map_mul,Nat.cast_succ,WithTop.coe_add]
    exact add_le_add (ih hx) hy

theorem cost_finite [IsRegularLocalRing R] [IsDomain R] (h : embeddingDim R = 2)
    (hc : maximalIdeal R ≤ V.cut 1) (n : ℕ) : V.cost n ≠ ⊤ := by
  obtain ⟨x,y,hx,hy,hne,he⟩ := regular_pair h
  have hle : (Ideal.span {x})^n ⊔ (Ideal.span {y})^n ≤ V.cut n := by
    rw [he] at hc
    exact (sup_le (Ideal.pow_right_mono (le_sup_left.trans hc) _)
      (Ideal.pow_right_mono (le_sup_right.trans hc) _)).trans (V.pow_le_cut n)
  have ht : V.cost n ≤ (n:ℕ∞) * (n*1) := by
    have hh := length_box hx hy hne n n
    rw [← he,(Module.length_eq_one_iff (R := R) (M := R ⧸ maximalIdeal R)).mpr
      (isSimpleModule_iff_isCoatom.mpr Ideal.IsMaximal.out)] at hh
    rw [cost,← hh,Module.length_quotient,Module.length_quotient]
    exact Order.coheight_anti hle
  exact ne_top_of_le_ne_top (by rw [mul_one,← Nat.cast_mul]; exact ENat.natCast_ne_top _) ht

end NonnegativeOrder

end DML.Ramification
