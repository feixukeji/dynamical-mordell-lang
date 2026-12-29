module

public import FiniteExceptional
public import OAI.NumberTheory.Vojta.Geometry.Birational.PoleCriterion

/-! Work with the two regularity conditions for a rational trivialization.
Orders are computed in the DVRs of the surface. -/
@[expose] public noncomputable section
namespace DML.Picard
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry DML.Ramification
open scoped nonZeroDivisors

variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] {x : X}

def LocalUnit (x : X) (a : X.Fn) : Prop := ∃ u : (X.Os x)ˣ, X.toFn x u.val = a

theorem LocalUnit.of_unit {a : X.Os x} (h : IsUnit a) : LocalUnit x (X.toFn x a) :=
  ⟨h.unit,rfl⟩

theorem LocalUnit.one (x : X) : LocalUnit x 1 := ⟨1,map_one _⟩

theorem LocalUnit.mul {a b : X.Fn} (h : LocalUnit x a) (k : LocalUnit x b) :
    LocalUnit x (a*b) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨u*v,map_mul ..⟩

theorem LocalUnit.inv {a : X.Fn} (h : LocalUnit x a) : LocalUnit x a⁻¹ := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨u⁻¹,(inv_eq_of_mul_eq_one_right (by rw [← map_mul,u.mul_inv,map_one])).symm⟩

theorem LocalUnit.zpow {a : X.Fn} (h : LocalUnit x a) (n : ℤ) :
    LocalUnit x (a^n) := by
  have hp (m : ℕ) : LocalUnit x (a^m) := by
    induction m with
    | zero => rw [pow_zero]; exact one x
    | succ m ih => rw [pow_succ]; exact ih.mul h
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast,zpow_natCast]; exact hp _
  | negSucc m => rw [zpow_negSucc]; exact (hp _).inv

theorem local_strip [IsDiscreteValuationRing (X.Os x)] {t : X.Os x} (ht : Irreducible t)
    {a : X.Fn} (ha : a ≠ 0) : ∃ n : ℤ, LocalUnit x (a / X.toFn x t ^ n) := by
  obtain ⟨b,c,hc,e⟩ := IsFractionRing.div_surjective (X.Os x) a
  rw [X.algebraMap_fn] at e
  have hb : b ≠ 0 := fun h => ha (e.symm.trans (by rw [h,map_zero,zero_div]))
  obtain ⟨m,hm⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb ht
  obtain ⟨n,hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (mem_nonZeroDivisors_iff_ne_zero.mp hc) ht
  obtain ⟨u,rfl⟩ := hm.symm
  obtain ⟨v,rfl⟩ := hn.symm
  have hne : X.toFn x t ≠ 0 := (map_ne_zero_iff _ (X.toFn_injective x)).mpr ht.ne_zero
  refine ⟨(m:ℤ)-n,?_⟩
  rw [← e,map_mul,map_mul,map_pow,map_pow,zpow_sub₀ hne,zpow_natCast,zpow_natCast,
    mul_div_mul_comm, mul_div_cancel_left₀ _ (div_ne_zero (pow_ne_zero _ hne) (pow_ne_zero _ hne)),
    div_eq_mul_inv]
  exact (LocalUnit.of_unit u.isUnit).mul (LocalUnit.of_unit v.isUnit).inv

theorem localUnit_iff {L : X.Line} {a : X.Fn} (ha : a ≠ 0) :
    LocalUnit x (L.coeff x * a) ↔ L.Regular x a ∧ (L⁻¹).Regular x a⁻¹ := by
  rw [Regular,Regular,coeff_inv,← mul_inv]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h.inv
    obtain ⟨u,hu⟩ := h
    exact ⟨⟨u.val,hu⟩,⟨v.val,hv⟩⟩
  rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
  have he : u * v = 1 := X.toFn_injective x (by
    rw [map_mul,map_one,hu,hv,mul_inv_cancel₀ (mul_ne_zero (L.coeff_ne_zero x) ha)])
  exact ⟨(IsUnit.of_mul_eq_one v he).unit,hu⟩

end DML.Picard
