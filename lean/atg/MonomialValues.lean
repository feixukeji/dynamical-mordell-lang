module

public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public noncomputable section
namespace DML.Eigen

def wt (w : ℝ × ℝ) (m : Fin 2 →₀ ℕ) : ℝ :=
  (m 0 : ℝ) * w.1 + (m 1 : ℝ) * w.2

def weight (w : ℝ × ℝ) {K : Type} [Field K] (P : MvPolynomial (Fin 2) K) (hP : P ≠ 0) : ℝ :=
  P.support.inf' (MvPolynomial.support_nonempty.mpr hP) (wt w)

private theorem value_sum {F ι : Type} [Field F] [DecidableEq ι]
    (v : AddValuation F (WithTop ℝ)) (s : Finset ι) (hs : s.Nonempty)
    (a : ι → F) (w : ι → ℝ) (hw : Function.Injective w)
    (ha : ∀ i ∈ s, v (a i) = ↑(w i)) :
    v (∑ i ∈ s, a i) = ↑(s.inf' hs w) := by
  classical
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' hs w
  have hlt : (↑(w i) : WithTop ℝ) < v (∑ j ∈ s.erase i, a j) := by
    apply v.map_lt_sum' (WithTop.coe_lt_top _)
    intro j hj
    have hj' := (Finset.mem_erase.mp hj)
    rw [ha j hj'.2, WithTop.coe_lt_coe]
    exact lt_of_le_of_ne (he ▸ Finset.inf'_le w hj'.2) (fun h => hj'.1 (hw h.symm))
  rw [← Finset.sum_erase_add _ _ hi, v.map_add_eq_of_lt_right]
  · rw [ha i hi, he]
  · rw [ha i hi]
    exact hlt

private theorem monomial_value {K F : Type} [Field K] [Field F] [Algebra K F]
    (v : AddValuation F (WithTop ℝ)) (hv : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 0)
    (z : Fin 2 → F) (w : ℝ × ℝ) (h0 : v (z 0) = ↑w.1) (h1 : v (z 1) = ↑w.2)
    (m : Fin 2 →₀ ℕ) (c : K) (hc : c ≠ 0) :
    v (MvPolynomial.aeval z (MvPolynomial.monomial m c)) = ↑(wt w m) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_monomial, v.map_mul, hv c hc,
    Finsupp.prod_pow, Fin.prod_univ_two, v.map_mul, v.map_pow, v.map_pow, h0, h1]
  rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add]
  simp [wt, nsmul_eq_mul]

theorem monomial_values {K F : Type} [Field K] [Field F] [Algebra K F]
    (v : AddValuation F (WithTop ℝ)) (hv : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 0)
    (z : Fin 2 → F) (w : ℝ × ℝ) (hz₀ : v (z 0) = ↑w.1) (hz₁ : v (z 1) = ↑w.2)
    (hw : Function.Injective (wt w)) (P : MvPolynomial (Fin 2) K) (hP : P ≠ 0) :
    v (MvPolynomial.aeval z P) = ↑(P.support.inf' (MvPolynomial.support_nonempty.mpr hP) (wt w)) := by
  classical
  conv_lhs => arg 2; arg 2; rw [P.as_sum]
  simp only [map_sum]
  exact value_sum v P.support _ _ (wt w) hw fun m hm =>
    monomial_value v hv z w hz₀ hz₁ m _ (MvPolynomial.mem_support_iff.mp hm)

end DML.Eigen
