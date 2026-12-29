module

public import ExceptionalOrder
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

@[expose] public noncomputable section
namespace DML.Eigen

def exceptionalPrime (K : Type) [Field K] : Ideal (Polynomial (Polynomial K)) :=
  Ideal.span {Polynomial.X}

theorem exceptionalPrime_isPrime (K : Type) [Field K] : (exceptionalPrime K).IsPrime := by
  exact (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X

theorem exceptionalPrime_height (K : Type) [Field K] : (exceptionalPrime K).height = 1 := by
  exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr Polynomial.X_ne_zero) Polynomial.not_isUnit_X

theorem evaluateChart_pos_iff {K F : Type} [Field K] [Field F] [Algebra K F]
    (V : AddValuation F (WithTop ℤ)) (u r : F) (hu : V u = 1)
    (hr : ∀ P : Polynomial K, P ≠ 0 → V (Polynomial.aeval r P) = 0)
    (f : Polynomial (Polynomial K)) :
    0 < V (evaluateChart (K := K) r u f) ↔ f ∈ exceptionalPrime K := by
  classical
  by_cases hf : f = 0
  · subst f
    simp
  rw [value_evaluateChart V u r hu hr f hf]
  have h : 0 < f.natTrailingDegree ↔ Polynomial.X ∣ f := by
    rw [Polynomial.X_dvd_iff]
    constructor
    · intro hn
      by_contra hc
      have he := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc)
      omega
    · intro hc
      by_contra! hn
      have he : f.natTrailingDegree = 0 := Nat.eq_zero_of_le_zero hn
      have hnz := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hf
      rw [he, hc] at hnz
      exact hnz rfl
  change (0 : WithTop ℤ) < ↑(f.natTrailingDegree : ℤ) ↔ f ∈ Ideal.span {Polynomial.X}
  rw [Ideal.mem_span_singleton, ← h]
  exact_mod_cast (Iff.rfl : 0 < f.natTrailingDegree ↔ 0 < f.natTrailingDegree)

end DML.Eigen
