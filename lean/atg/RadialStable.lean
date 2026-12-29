module

public import BinaryInitial
public import PrimeOrder

/-! A stable ideal contains every homogeneous initial term of its
elements. Lift one congruence at a time, then use Krull intersection
in the quotient. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open IsLocalRing DML.Ramification

variable {K R : Type} [Field K] [CommRing R] [IsLocalRing R]

namespace Radial
variable {ι : K →+* R} {x y : R} {D : R → R} (r : Radial ι x y D)

omit [IsLocalRing R] in
theorem sub_rule (h : Leibniz D) (a b : R) : D (a-b) = D a - D b := by
  apply eq_sub_iff_add_eq.mpr
  rw [← h.add,sub_add_cancel]

include r

theorem stable_jet [IsNoetherianRing R] [CharZero K] (I : Ideal R) [I.IsPrime]
    (hi : ∀ a ∈ I, D a ∈ I) {n : ℕ} {w : R} (hw : D w = (n:R)*w)
    (h₀ : w ∈ I ⊔ maximalIdeal R ^ (n+1)) : w ∈ I := by
  have lift (k : ℕ) (hk : n < k) (ha : w ∈ I ⊔ maximalIdeal R ^ k) :
      w ∈ I ⊔ maximalIdeal R ^ (k+1) := by
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp ha
    have eq : D a + D b = (n:R)*w := by rw [← r.rule.add,hab,hw]
    have h : ((n:R) - k) * w ∈ I ⊔ maximalIdeal R ^ (k+1) := by
      rw [show ((n:R)-k) * w = (D a - k*a) + (D b - k*b) by
        rw [← add_sub_add_comm,← mul_add,hab,eq,sub_mul]]
      exact add_mem (Ideal.mem_sup_left (sub_mem (hi a ha) (I.mul_mem_left _ ha)))
        (Ideal.mem_sup_right (r.order k hb))
    have hu : IsUnit ((n:R) - k) := by
      have hne : (n:K) - k ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hk.ne)
      simpa using (isUnit_iff_ne_zero.mpr hne).map ι
    exact (Ideal.unit_mul_mem_iff_mem _ hu).mp h
  have hpow (k : ℕ) (hk : n+1 ≤ k) : w ∈ I ⊔ maximalIdeal R ^ k := by
    induction k,hk using Nat.le_induction with
    | base => exact h₀
    | succ k h ih => exact lift k h ih
  let π := Ideal.Quotient.mk I
  have : IsLocalRing (R ⧸ I) := .of_surjective' π Ideal.Quotient.mk_surjective
  have hz : π w ∈ ⨅ k : ℕ, maximalIdeal (R ⧸ I) ^ k := by
    apply Ideal.mem_iInf.mpr
    intro k
    obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp (hpow (n+1+k) (by omega))
    have he : π a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    rw [← e,map_add,he,zero_add]
    have hh := Ideal.mem_map_of_mem π (Ideal.pow_le_pow_right
      (show k ≤ n+1+k by omega) hb)
    rwa [Ideal.map_pow,map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective] at hh
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top] at hz
  exact Ideal.Quotient.eq_zero_iff_mem.mp hz

end Radial

end DML.ProjectivePlane
