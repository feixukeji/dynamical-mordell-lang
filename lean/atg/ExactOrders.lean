module

public import ParameterOrder

/-! Exact maximal-ideal orders and the elementary operations
needed to iterate a local polynomial at a smooth surface point. -/
@[expose] public noncomputable section
namespace DML.Ramification
open IsLocalRing
section
variable {R : Type} [CommRing R] [IsLocalRing R] {x y a b : R} {n m : ℕ}

def ExactOrder (a : R) (n : ℕ) : Prop :=
  a ∈ maximalIdeal R ^ n ∧ a ∉ maximalIdeal R ^ (n+1)

theorem ExactOrder.unit_mul (ha : ExactOrder a n) (hb : IsUnit b) :
    ExactOrder (b*a) n :=
  ⟨Ideal.mul_mem_left _ _ ha.1,fun h => ha.2 ((Ideal.unit_mul_mem_iff_mem _ hb).mp h)⟩

theorem ExactOrder.mul_unit (ha : ExactOrder a n) (hb : IsUnit b) :
    ExactOrder (a*b) n := by rw [mul_comm]; exact ha.unit_mul hb

theorem ExactOrder.of_sub (ha : ExactOrder a n) (hb : b-a ∈ maximalIdeal R ^ (n+1)) :
    ExactOrder b n := by
  constructor
  · exact (sub_add_cancel b a) ▸ add_mem (Ideal.pow_le_pow_right (Nat.le_succ _) hb) ha.1
  intro h
  exact ha.2 (by simpa using sub_mem h hb)

theorem ExactOrder.add (ha : ExactOrder a n) (hb : b ∈ maximalIdeal R ^ (n+1)) :
    ExactOrder (a+b) n := ha.of_sub (by simpa)

theorem powers_product (ha : a ∈ maximalIdeal R ^ n) (hb : b ∈ maximalIdeal R ^ m) :
    a*b ∈ maximalIdeal R ^ (n+m) := by rw [pow_add]; exact Ideal.mul_mem_mul ha hb

theorem powers_raise (ha : a ∈ maximalIdeal R ^ n) (k : ℕ) :
    a^k ∈ maximalIdeal R ^ (n*k) := by rw [pow_mul]; exact Ideal.pow_mem_pow ha k

end

variable {R : Type} [CommRing R] [IsDomain R] [IsRegularLocalRing R] {a b : R} {n m : ℕ} (hd : embeddingDim R = 2)
include hd

theorem ExactOrder.pow (ha : ExactOrder a n) (k : ℕ) :
    ExactOrder (a^k) (n*k) := ⟨powers_raise ha.1 k,surface_power_order hd ha.2 k⟩

theorem ExactOrder.mul (ha : ExactOrder a n) (hb : ExactOrder b m) :
    ExactOrder (a*b) (n+m) := by
  obtain ⟨u,v,hu,_,hne,he⟩ := regular_pair hd
  have hm : u ∈ maximalIdeal R := he.ge (Ideal.mem_sup_left (Ideal.subset_span rfl))
  have h := (exists_initial he ha.1 ha.2).mul (exists_initial he hb.1 hb.2) hm
  exact ⟨powers_product ha.1 hb.1,h.exact_order he hu hne⟩

end DML.Ramification
