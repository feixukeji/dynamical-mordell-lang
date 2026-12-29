module

public import ExceptionalOrder

@[expose] public noncomputable section
namespace DML.Eigen

theorem trailing_order (K : Type) [Field K] :
    ∃ v : AddValuation (Polynomial (Polynomial K)) (WithTop ℤ),
      ∀ P, P ≠ 0 → v P = ↑(P.natTrailingDegree : ℤ) := by
  classical
  let f : Polynomial (Polynomial K) → WithTop ℤ :=
    fun p => if p = 0 then ⊤ else ↑(p.natTrailingDegree : ℤ)
  have hf (p : Polynomial (Polynomial K)) (hp : p ≠ 0) :
      f p = ↑(p.natTrailingDegree : ℤ) := by simp [f, hp]
  have h0 : f 0 = ⊤ := by simp [f]
  have h1 : f 1 = 0 := by simp [f]
  have ha : ∀ p q, min (f p) (f q) ≤ f (p + q) := by
    intro p q
    by_cases hp : p = 0
    · simp [hp, h0]
    by_cases hq : q = 0
    · simp [hq, h0]
    by_cases hs : p + q = 0
    · simp [hs, h0]
    rw [hf p hp, hf q hq, hf _ hs]
    have hn : min p.natTrailingDegree q.natTrailingDegree ≤
        (p + q).natTrailingDegree := by
      apply Polynomial.le_natTrailingDegree hs
      intro i hi
      rw [Polynomial.coeff_add,
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hi (min_le_left _ _)),
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hi (min_le_right _ _)),
        add_zero]
    exact_mod_cast hn
  have hm : ∀ p q, f (p * q) = f p + f q := by
    intro p q
    by_cases hp : p = 0
    · simp [hp, h0]
    by_cases hq : q = 0
    · simp [hq, h0]
    rw [hf _ (mul_ne_zero hp hq), hf p hp, hf q hq,
      Polynomial.natTrailingDegree_mul hp hq]
    simp
  exact ⟨AddValuation.of f h0 h1 ha hm, hf⟩

end DML.Eigen
