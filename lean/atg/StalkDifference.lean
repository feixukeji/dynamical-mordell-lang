module

public import DML.Padic
public import Mathlib.RingTheory.LocalRing.Quotient

/-! §12.4 via the finite infinitesimal neighborhoods. If two local
endomorphisms agree modulo m^(e+1), their additive difference raises the
m-adic filtration by e. A delay of m steps per difference is harmless at
points admitting arbitrarily deep predecessors. -/
@[expose] public noncomputable section
namespace DML.Stalk
open Function IsLocalRing
open scoped fwdDiff

variable {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]

theorem maps_power (f : R →+* S) [IsLocalHom f] (j : ℕ) {a : R}
    (ha : a ∈ maximalIdeal R ^ j) : f a ∈ maximalIdeal S ^ j := by
  have h : Ideal.map f (maximalIdeal R) ≤ maximalIdeal S :=
    ((local_hom_TFAE f).out 1 3).mp ‹IsLocalHom f›
  have hm := Ideal.mem_map_of_mem f ha
  rw [Ideal.map_pow] at hm
  exact Ideal.pow_right_mono h j hm

omit [IsLocalRing R] in
theorem local_power (f : R →+* R) [IsLocalHom f] (n : ℕ) : IsLocalHom (f^n) := by
  induction n with
  | zero => exact ⟨fun _ h => h⟩
  | succ n ih =>
    rw [pow_succ']
    exact RingHom.isLocalHom_comp f (f^n)

theorem raise_order (f g : R →+* R) [IsLocalHom f] [IsLocalHom g]
    {e : ℕ} (h : ∀ x, f x - g x ∈ maximalIdeal R ^ (1+e)) (j : ℕ) {x : R}
    (hx : x ∈ maximalIdeal R ^ j) : f x - g x ∈ maximalIdeal R ^ (j+e) := by
  induction j generalizing x with
  | zero => exact Ideal.pow_le_pow_right (by omega : 0 + e ≤ 1 + e) (h x)
  | succ j ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [map_mul,map_mul,show f a * f b - g a * g b =
        (f a - g a) * f b + g a * (f b - g b) by ring]
      apply Ideal.add_mem
      · rw [show j + 1 + e = j + e + 1 by omega,pow_succ]
        have hb' := maps_power f 1 (a := b) (by simpa using hb)
        rw [pow_one] at hb'
        exact Ideal.mul_mem_mul (ih ha) hb'
      · rw [Nat.add_assoc,pow_add]
        exact Ideal.mul_mem_mul (maps_power g j ha) (h b)
    · intro a b ha hb
      rw [map_add,map_add,add_sub_add_comm]
      exact Ideal.add_mem _ ha hb

variable (f : R →+* R) [IsLocalHom f]

theorem delayed_pair (e : ℕ) [IsNoetherianRing R] [Finite (ResidueField R)] :
    ∃ m q : ℕ, 0 < q ∧ ∀ r, (f^(q+m)) r - (f^m) r ∈ maximalIdeal R ^ (1+e) := by
  let I := maximalIdeal R ^ (1+e)
  let π := Ideal.Quotient.mk I
  have hd (a) (ha : a ∈ I) : (π.comp f) a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (maps_power f (1+e) ha)
  let g := Ideal.Quotient.lift I (π.comp f) hd
  have he (n : ℕ) (a : R) : π ((f^n) a) = (⇑g)^[n] (π a) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',iterate_succ_apply',← ih]
      rfl
  obtain ⟨m,q,hq,eq⟩ := repeat_pair (not_injective_infinite_finite (fun n : ℕ => (⇑g)^[n]))
  refine ⟨m,q,hq,fun r => Ideal.Quotient.eq.mp ?_⟩
  exact (he _ r).trans ((congrFun eq (π r)).trans (he _ r).symm)

omit [IsLocalRing R] [IsLocalHom f] in
def step (q : ℕ) (r : R) := (f^q) r - r

theorem delayed_order {m q e : ℕ}
    (h : ∀ r, (f^(q+m)) r - (f^m) r ∈ maximalIdeal R ^ (1+e)) (r : R) (j : ℕ) :
    (f^(m*j)) ((step f q)^[j] r) ∈ maximalIdeal R ^ (e*j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := local_power f (q+m)
    have := local_power f m
    have he := raise_order _ _ h (e*j) ih
    rw [iterate_succ_apply',step,map_sub,Nat.mul_succ,Nat.mul_succ]
    simp only [RingHom.coe_pow,← iterate_add_apply] at he ⊢
    convert he using 2 <;> congr 1 <;> omega

omit [IsLocalRing R] [IsLocalHom f] in
theorem forward_difference {A : Type*} [AddCommGroup A] (e : R →+ A)
    (q : ℕ) (r : R) (j n : ℕ) :
    (Δ_[1]^[j] (fun i : ℕ => e ((f^(q*i)) r))) n =
      e ((f^(q*n)) ((step f q)^[j] r)) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply',fwdDiff,ih,ih,iterate_succ_apply',step,map_sub,map_sub,
      Nat.mul_succ,pow_add]
    rfl

end DML.Stalk
