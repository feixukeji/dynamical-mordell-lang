module

public import PrimeOrder
public import Mathlib.RingTheory.OrderOfVanishing.Basic

/-! Lengths of rectangular parameter ideals. This gives a quadratic
lower bound without assuming a Hilbert polynomial for local rings. -/
@[expose] public noncomputable section
namespace DML.Ramification
open IsLocalRing
open scoped ENat nonZeroDivisors Pointwise

variable {R : Type} [CommRing R]

theorem principal_power_length {a : R} (ha : a ∈ R⁰) (n : ℕ) :
    Module.length R (R ⧸ (Ideal.span {a})^n) =
      n * Module.length R (R ⧸ Ideal.span {a}) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',show Ideal.span {a} * (Ideal.span {a})^n = a • (Ideal.span {a})^n from
      Submodule.ideal_span_singleton_smul ..,Nat.cast_succ,add_mul,one_mul,← ih]
    exact Module.length_eq_add_of_exact _ _ (Ideal.mulQuot_injective _ ha)
      (Ideal.quotOfMul_surjective _) (Ideal.exact_mulQuot_quotOfMul _)

theorem length_mod_sum (I J : Ideal R) :
    Module.length R (R ⧸ (I ⊔ J)) =
      Module.length (R ⧸ I) ((R ⧸ I) ⧸ J.map (Ideal.Quotient.mk I)) := by
  rw [← (DoubleQuot.quotQuotEquivQuotSupₐ R I J).toLinearEquiv.length_eq]
  let A := R ⧸ I
  let B := A ⧸ J.map (Ideal.Quotient.mkₐ R I)
  have : IsScalarTower R A B := by
    constructor
    intro r a b
    obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective b
    exact congrArg (Ideal.Quotient.mk _) (smul_assoc r a c)
  exact Module.length_eq_of_surjective (M := B) (R := A) (S := R) Ideal.Quotient.mk_surjective

theorem length_pow_right (I : Ideal R) (y : R) (hy : Ideal.Quotient.mk I y ∈ (R ⧸ I)⁰)
    (n : ℕ) :
    Module.length R (R ⧸ (I ⊔ (Ideal.span {y})^n)) =
      n * Module.length R (R ⧸ (I ⊔ Ideal.span {y})) := by
  rw [length_mod_sum,length_mod_sum I (Ideal.span {y}),Ideal.map_pow,Ideal.map_span,
    Set.image_singleton,principal_power_length hy]

theorem length_box [IsDomain R] {x y : R} (hx : Prime x) (hy : Prime y)
    (hne : ¬ x ∣ y) (m n : ℕ) :
    Module.length R (R ⧸ ((Ideal.span {x})^m ⊔ (Ideal.span {y})^n)) =
      n * (m * Module.length R (R ⧸ (Ideal.span {x} ⊔ Ideal.span {y}))) := by
  have hn : ¬ y ∣ x := fun h => hne ((hy.irreducible.dvd_symm hx.irreducible) h)
  have aux {u v : R} (h : Prime u) (k : ¬u ∣ v) (i : ℕ) :
      Ideal.Quotient.mk ((Ideal.span {u})^i) v ∈ (R ⧸ (Ideal.span {u})^i)⁰ := by
    rw [mem_nonZeroDivisors_iff]
    suffices ∀ a, Ideal.Quotient.mk ((Ideal.span {u})^i) v * a = 0 → a = 0 from
      ⟨this,fun a ha => this a (by rwa [mul_comm])⟩
    intro a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem,
      Ideal.span_singleton_pow,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
    exact h.pow_dvd_of_dvd_mul_left i k
  have hv := aux hy hn 1
  rw [pow_one] at hv
  rw [length_pow_right _ _ (aux hx hne m),sup_comm,length_pow_right _ _ hv,sup_comm]

end DML.Ramification
