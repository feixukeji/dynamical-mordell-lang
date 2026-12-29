module

public import EulerOrder

/-! Transfer of orders via the Jacobian. The induction uses ideal
powers, so it also works when a pulled-back equation is zero. -/
@[expose] public noncomputable section
namespace DML.Ramification
open IsLocalRing

variable {R B : Type} [CommRing R] [CommRing B]

theorem remove_jacobian [IsDomain B] (P : Ideal B) (t : ℕ) (J : B)
    (hj : Ideal.span {J} = P ^ t) (hne : J ≠ 0) (n : ℕ)
    {x : B} (h : J * x ∈ P ^ (t+n)) : x ∈ P^n := by
  rw [pow_add,← hj,Ideal.mem_span_singleton_mul] at h
  obtain ⟨z,hz,e⟩ := h
  exact mul_left_cancel₀ hne e ▸ hz

variable [IsLocalRing R] [IsDomain B] [IsLocalRing B]

theorem pullback_order {r : ℕ} (z : Fin r → R)
    (gen : maximalIdeal R = Ideal.span (Set.range z))
    (nat : ∀ n : ℕ, 0 < n → IsUnit (n : R))
    (D : Fin r → R → R) (hD : ∀ i, Leibniz (D i)) (c : R) (hc : IsUnit c)
    (he : ∀ i, euler z D (z i) = c * z i)
    (φ : R →+* B) (J : B) (hne : J ≠ 0) (t : ℕ)
    (hj : Ideal.span {J} = maximalIdeal B ^ t)
    (D' : Fin r → B → B) (hD' : ∀ i, Leibniz (D' i))
    (chain : ∀ i a, D' i (φ a) = J * φ (D i a)) (m : ℕ) (x : R)
    (h : φ x ∈ maximalIdeal B ^ (m * (t+1) + 1)) : x ∈ maximalIdeal R ^ (m+1) := by
  let I := maximalIdeal R
  let P := maximalIdeal B
  have hz (i) : z i ∈ I := gen.ge (Ideal.subset_span (Set.mem_range_self _))
  have hm (a) : euler z D a ∈ I :=
    Submodule.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hz i)
  have rule := euler_rule z D hD
  have first : ∀ a ∈ I, euler z D a - c * a ∈ I^2 := fun _ ha =>
    euler_first z rule I gen hm c he ha
  induction m generalizing x with
  | zero =>
    simp only [Nat.zero_mul,zero_add,pow_one] at h ⊢
    exact mem_nonunits_iff.mpr (fun hu => (mem_nonunits_iff.mp h) (hu.map φ))
  | succ m ih =>
    have hx := ih x (Ideal.pow_le_pow_right (by rw [Nat.succ_mul]; omega) h)
    have hd (i) : D i x ∈ I^(m+1) := by
      apply ih
      apply remove_jacobian P t J hj hne
      rw [← chain,show t + (m * (t+1) + 1) = (m+1)*(t+1) by rw [Nat.succ_mul]; omega]
      exact (hD' i).powers P _ h
    have hE : euler z D x ∈ I^(m+1+1) := by
      rw [pow_succ']
      exact euler_mem z D hz hd
    have hsub := euler_order rule I c first hm (m+1) hx
    have hu := (nat (m+1) (by omega)).mul hc
    apply (Ideal.unit_mul_mem_iff_mem _ hu).mp
    simpa only [sub_sub_cancel] using sub_mem hE hsub

end DML.Ramification
