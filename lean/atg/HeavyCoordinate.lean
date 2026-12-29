module

public import MonomialValues
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DML.Eigen

private theorem force_exponents (a b : ℝ) (ha : 0 < a) (hab : b < a)
    (m n d : ℕ) (hdeg : m+n ≤ d) (hwt : (d : ℝ)*a ≤ (m : ℝ)*a + (n : ℝ)*b) :
    m = d ∧ n = 0 := by
  have hd : (m : ℝ) + n ≤ d := by exact_mod_cast hdeg
  have hn : n = 0 := by
    by_contra hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h₁ := mul_pos hn' (sub_pos.mpr hab)
    have h₂ := mul_nonneg (sub_nonneg.mpr hd) ha.le
    nlinarith only [hwt,h₁,h₂]
  subst n
  simp only [Nat.cast_zero,zero_mul,add_zero] at hwt hd
  have hm : (m : ℝ) = d := by
    apply (mul_right_cancel₀ ha.ne')
    exact le_antisymm (mul_le_mul_of_nonneg_right hd ha.le) hwt
  exact ⟨by exact_mod_cast hm, rfl⟩

theorem heavy_coordinate {K : Type} [Field K] (w : ℝ × ℝ) (j : Fin 2)
    (hj : 0 < (![w.1,w.2] : Fin 2 → ℝ) j)
    (hmax : ∀ k : Fin 2, k ≠ j → (![w.1,w.2] : Fin 2 → ℝ) k < ![w.1,w.2] j)
    (d : ℕ) (P : MvPolynomial (Fin 2) K) (hp : P ≠ 0)
    (hdeg : P.totalDegree ≤ d) (hwt : (d : ℝ) * (![w.1,w.2] : Fin 2 → ℝ) j ≤ weight w P hp) :
    ∃ c : K, c ≠ 0 ∧ P = MvPolynomial.C c * MvPolynomial.X j ^ d := by
  classical
  have hs (m : Fin 2 →₀ ℕ) (hm : m ∈ P.support) : m = Finsupp.single j d := by
    have hsum := (MvPolynomial.le_totalDegree hm).trans hdeg
    have hsum' : m 0 + m 1 ≤ d := by
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hsum
      exact hsum
    have hw : (d : ℝ) * (![w.1,w.2] : Fin 2 → ℝ) j ≤ wt w m :=
      hwt.trans (Finset.inf'_le (wt w) hm)
    fin_cases j
    · have ha : 0 < w.1 := hj
      have hab : w.2 < w.1 := hmax 1 (by decide)
      obtain ⟨h0,h1⟩ := force_exponents _ _ ha hab (m 0) (m 1) d hsum' hw
      ext i
      fin_cases i <;> simp [h0,h1]
    · have ha : 0 < w.2 := hj
      have hab : w.1 < w.2 := hmax 0 (by decide)
      have hw' : (d : ℝ)*w.2 ≤ (m 1 : ℝ)*w.2 + (m 0 : ℝ)*w.1 := by
        simpa [wt,add_comm] using hw
      obtain ⟨h1,h0⟩ := force_exponents _ _ ha hab (m 1) (m 0) d
        (by omega) hw'
      ext i
      fin_cases i <;> simp [h0,h1]
  obtain ⟨m,hm⟩ := MvPolynomial.support_nonempty.mpr hp
  have hc : P.coeff (Finsupp.single j d) ≠ 0 := by
    rw [← hs m hm]
    exact MvPolynomial.mem_support_iff.mp hm
  refine ⟨P.coeff (Finsupp.single j d),hc,?_⟩
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  exact MvPolynomial.eq_monomial_of_support_subset_singleton hs

end DML.Eigen
