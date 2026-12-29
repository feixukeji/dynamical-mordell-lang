module

public import FiniteExceptional

/-! Cancellation by one regular parameter in powers of the maximal ideal. -/
@[expose] public noncomputable section
namespace DML.Ramification
open IsLocalRing

variable {R : Type} [CommRing R] [IsLocalRing R]
    {x y : R} (hx : Prime x) (hy : Prime y) (hne : ¬ x ∣ y)
    (he : maximalIdeal R = Ideal.span {x} ⊔ Ideal.span {y})

include he in
theorem parameter_split (n : ℕ) {a : R} (ha : a ∈ maximalIdeal R ^ (n+1)) :
    ∃ b c : R, b ∈ maximalIdeal R ^ n ∧ a = x*b + c*y^(n+1) := by
  let m := maximalIdeal R
  have hy' : Ideal.span {y} ≤ m := by
    change Ideal.span {y} ≤ maximalIdeal R
    rw [he]
    exact le_sup_right
  have hs (k : ℕ) : m^(k+1) ≤ Ideal.span {x} * m^k ⊔ Ideal.span {y^(k+1)} := by
    induction k with
    | zero => simp [m, he]
    | succ k ih =>
      calc
        m^(k+1+1) = m^(k+1)*m := pow_succ ..
        _ ≤ (Ideal.span {x} * m^k ⊔ Ideal.span {y^(k+1)}) * m :=
          mul_le_mul_left ih _
        _ = Ideal.span {x} * m^(k+1) ⊔
              (Ideal.span {y^(k+1)} * Ideal.span {x} ⊔
               Ideal.span {y^(k+1)} * Ideal.span {y}) := by
          rw [Ideal.sup_mul, mul_assoc, ← pow_succ]
          rw [show m = Ideal.span {x} ⊔ Ideal.span {y} from he, Ideal.mul_sup]
        _ ≤ Ideal.span {x} * m^(k+1) ⊔ Ideal.span {y^(k+1+1)} := by
          refine sup_le le_sup_left (sup_le ?_ ?_)
          · rw [mul_comm]
            exact (mul_le_mul_right (by
              rw [← Ideal.span_singleton_pow]
              exact pow_le_pow_left' hy' _) _).trans le_sup_left
          · rw [Ideal.span_singleton_mul_span_singleton, ← pow_succ]
            exact le_sup_right
  obtain ⟨u,hu,v,hv, huv⟩ := (Submodule.mem_sup.mp (hs n ha))
  obtain ⟨b,hb,heq⟩ := Ideal.mem_span_singleton_mul.mp hu
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp hv
  exact ⟨b,c,hb, by rw [← huv, ← heq, hc]; ring⟩

variable [IsDomain R]

include hx hne he in
theorem cancel_parameter (n : ℕ) {a : R} (ha : x*a ∈ maximalIdeal R ^ (n+1)) :
    a ∈ maximalIdeal R ^ n := by
  obtain ⟨b,c,hb,hbc⟩ := parameter_split he n ha
  have hd : x ∣ c * y^(n+1) := by
    refine ⟨a-b, ?_⟩
    linear_combination -hbc
  have hc : x ∣ c := (hx.dvd_mul.mp hd).resolve_right
    (fun h => hne (hx.dvd_of_dvd_pow h))
  obtain ⟨d,hd⟩ := hc
  have hab : a = b + d*y^(n+1) := by
    apply mul_left_cancel₀ hx.ne_zero
    rw [hbc, hd]
    ring
  rw [hab]
  apply Ideal.add_mem _ hb
  apply Ideal.mul_mem_left
  have hy' : y ∈ maximalIdeal R := by
    rw [he]
    exact Ideal.mem_sup_right (Ideal.subset_span (by simp))
  exact (Ideal.pow_le_pow_right (Nat.le_succ n)) (Ideal.pow_mem_pow hy' _)

omit [IsDomain R] in
include hx hne he in
theorem pure_power_order (n : ℕ) {u : R} (hu : IsUnit u) :
    u*y^n ∉ Ideal.span {x} ⊔ maximalIdeal R ^ (n+1) := by
  intro h
  obtain ⟨v,hv,w,hw,hvw⟩ := Submodule.mem_sup.mp h
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp hv
  obtain ⟨b,c,hb,hbc⟩ := parameter_split he n hw
  have hdiv : x ∣ (u - c*y)*y^n := by
    refine ⟨d+b, ?_⟩
    rw [hd,hbc] at hvw
    rw [pow_succ] at hvw
    linear_combination -hvw
  have hd' : x ∣ u - c*y := (hx.dvd_mul.mp hdiv).resolve_right
    (fun h => hne (hx.dvd_of_dvd_pow h))
  have hx' : x ∈ maximalIdeal R := by
    rw [he]
    exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
  have hy' : y ∈ maximalIdeal R := by
    rw [he]
    exact Ideal.mem_sup_right (Ideal.subset_span (by simp))
  obtain ⟨d,hd⟩ := hd'
  have hsub : u - c*y ∈ maximalIdeal R := hd ▸ Ideal.mul_mem_right d _ hx'
  have hu' : u ∈ maximalIdeal R := by
    have := (maximalIdeal R).add_mem hsub ((maximalIdeal R).mul_mem_left c hy')
    simpa using this
  exact (notMem_maximalIdeal.mpr hu) hu'

end DML.Ramification
