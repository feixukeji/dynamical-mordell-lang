module

public import RayReflection
public import DvrBound

/-! A local order bound controls how many nonunit factors can
occur in a chosen presentation of every prime divisor. -/
@[expose] public noncomputable section
namespace DML.Ramification
open IsLocalRing

theorem bounded_factors {R I : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [UniqueFactorizationMonoid R] (v : I → R) {a : R} {d : ℕ}
    (ha : a ∉ maximalIdeal R^(d+1))
    (hf : ∀ q : R, Prime q → q ∣ a → ∃ i : I, Associated q (v i)) :
    ∃ (n : ℕ) (r : Fin n → I), n ≤ d ∧ Associated a (∏ j, v (r j)) := by
  classical
  induction a using UniqueFactorizationMonoid.induction_on_prime generalizing d with
  | h₁ => exact (ha (zero_mem _)).elim
  | h₂ a h =>
    exact ⟨0,Fin.elim0,Nat.zero_le _,by simpa using associated_one_iff_isUnit.mpr h⟩
  | h₃ a q hn hq ih =>
    obtain ⟨i,hi⟩ := hf q hq (dvd_mul_right ..)
    have hm := mem_nonunits_iff.mpr hq.not_isUnit
    cases d with
    | zero =>
      rw [pow_one] at ha
      exact (ha (Ideal.mul_mem_right _ _ hm)).elim
    | succ d =>
      have hb : a ∉ maximalIdeal R^(d+1) := by
        intro h
        apply ha
        rw [pow_succ']
        exact Ideal.mul_mem_mul hm h
      obtain ⟨n,r,hne,hr⟩ := ih hb fun p hp hpa => hf p hp (dvd_mul_of_dvd_right hpa _)
      refine ⟨n+1,Fin.cons i r,Nat.succ_le_succ hne,?_⟩
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      exact hi.mul_mul hr

end DML.Ramification
