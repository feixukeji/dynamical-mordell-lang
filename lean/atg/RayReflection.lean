module
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

@[expose] public noncomputable section
namespace DML.Ramification
open IsLocalRing

set_option backward.isDefEq.respectTransparency false in
theorem ray_reflection {R U : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [UniqueFactorizationMonoid R] [CommRing U] [IsDomain U]
    [IsDiscreteValuationRing U] (ψ : R →+* U) [IsLocalHom ψ] (a : R)
    (_ha : ψ a ≠ 0)
    (h : ∀ q : R, Prime q → q ∣ a → ψ q ∉ maximalIdeal U ^ 2) (n : ℕ)
    (hn : ψ a ∈ maximalIdeal U ^ n) : a ∈ maximalIdeal R ^ n := by
  classical
  suffices aux : ∀ x : R, ∀ n : ℕ,
      (∀ q : R, Prime q → q ∣ x → ψ q ∉ maximalIdeal U ^ 2) →
      ψ x ∈ maximalIdeal U ^ n → x ∈ maximalIdeal R ^ n from aux a n h hn
  intro x
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro n _ _; exact zero_mem _
  | h₂ x hx =>
    intro n _ hn
    cases n with
    | zero => simp
    | succ n =>
      have hm : ψ x ∈ maximalIdeal U := Ideal.pow_le_self (by omega : n+1 ≠ 0) hn
      exact ((mem_nonunits_iff.mp hm) (hx.map ψ)).elim
  | h₃ x q hx hq ih =>
    intro n hh hn
    cases n with
    | zero => simp
    | succ n =>
      have hqnot : ψ q ∉ maximalIdeal U ^ 2 := hh q hq (dvd_mul_right q x)
      have hqu : ¬ IsUnit (ψ q) := fun hu => hq.not_isUnit (IsLocalHom.map_nonunit q hu)
      have hqi : Irreducible (ψ q) := by
        refine ⟨hqu, ?_⟩
        intro b c he
        by_contra! hbc
        apply hqnot
        rw [he, pow_two]
        exact Ideal.mul_mem_mul (mem_nonunits_iff.mpr hbc.1) (mem_nonunits_iff.mpr hbc.2)
      have hm : ψ x ∈ maximalIdeal U ^ n := by
        rw [hqi.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hn ⊢
        rw [map_mul, pow_succ'] at hn
        exact (mul_dvd_mul_iff_left hqi.ne_zero).mp hn
      rw [pow_succ']
      exact Ideal.mul_mem_mul (mem_nonunits_iff.mpr hq.not_isUnit)
        (ih n (fun r hr hrx => hh r hr (dvd_mul_of_dvd_right hrx q)) hm)

end DML.Ramification
