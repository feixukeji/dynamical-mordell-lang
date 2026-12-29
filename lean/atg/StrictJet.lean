module

public import BlowupJet
public import WeightChart
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial

def jetSub (K : Type) [Field K] (i j : Fin 2) : Polynomial (Polynomial K) :=
  if j = i then Polynomial.X else Polynomial.X * Polynomial.C Polynomial.X

private def transverse (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private theorem jetSub_monomial {K : Type} [Field K] (i : Fin 2) (m : Fin 2 →₀ ℕ) (c : K) :
    MvPolynomial.aeval (jetSub K i) (MvPolynomial.monomial m c) =
      Polynomial.monomial (m 0 + m 1) (Polynomial.monomial (m (transverse i)) c) := by
  classical
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_two]
  fin_cases i <;> simp [jetSub, transverse, ← Polynomial.C_mul_X_pow_eq_monomial, pow_add, mul_pow] <;> ring

private theorem jetSub_coeff {K : Type} [Field K] (i : Fin 2) (P : Poly K) (n b : ℕ) :
    ((MvPolynomial.aeval (jetSub K i) P).coeff n).coeff b =
      ∑ m ∈ P.support, if m 0 + m 1 = n ∧ m (transverse i) = b then P.coeff m else 0 := by
  classical
  have he : ((MvPolynomial.aeval (jetSub K i) P).coeff n).coeff b =
      ((MvPolynomial.aeval (jetSub K i)
        (∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m))).coeff n).coeff b := by
    rw [← P.as_sum]
  rw [he]
  simp only [map_sum, jetSub_monomial, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases h : m 0 + m 1 = n
  · simp [Polynomial.coeff_monomial, h]
  · simp [Polynomial.coeff_monomial, h]

theorem strict_jet {K : Type} [Field K] (P : Poly K) (r : ℕ)
    (h0 : jet K r P = 0) (h1 : jet K (r+1) P ≠ 0) (i : Fin 2) :
    ∃ Q : Polynomial (Polynomial K), MvPolynomial.aeval (jetSub K i) P = Polynomial.X^r * Q ∧
      Q.coeff 0 ≠ 0 ∧ (Q.coeff 0).natDegree ≤ r := by
  classical
  have hlow (m : Fin 2 →₀ ℕ) (hm : m ∈ P.support) : r ≤ m 0 + m 1 := by
    by_contra! hh
    let t : Triangle r := ⟨⟨m 0,by omega⟩,⟨m 1,by change m 1 < r - m 0; omega⟩⟩
    have ht : triangleExponent t = m := by
      ext j
      fin_cases j <;> simp [triangleExponent,t,Finsupp.add_apply]
    have hz := congrFun h0 t
    change P.coeff (triangleExponent t) = 0 at hz
    exact (MvPolynomial.mem_support_iff.mp hm) (ht ▸ hz)
  have hdvd : Polynomial.X^r ∣ MvPolynomial.aeval (jetSub K i) P := by
    rw [P.as_sum, map_sum]
    apply Finset.dvd_sum
    intro m hm
    rw [jetSub_monomial]
    exact (pow_dvd_pow Polynomial.X (hlow m hm)).trans
      (by rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm]; exact dvd_mul_right _ _)
  obtain ⟨Q,hQ⟩ := hdvd
  have hcoeff : Q.coeff 0 = (MvPolynomial.aeval (jetSub K i) P).coeff r := by
    rw [hQ, Polynomial.coeff_X_pow_mul']
    simp
  refine ⟨Q,hQ,?_,?_⟩
  · rw [hcoeff]
    intro hz
    apply h1
    ext t
    change P.coeff (triangleExponent t) = 0
    let m := triangleExponent t
    by_cases hm : m ∈ P.support
    · have hmdeg : m 0 + m 1 = r := by
        have hlo := hlow m hm
        have hhi : m 0 + m 1 < r+1 := by
          simpa [m,triangleExponent,Finsupp.add_apply] using
            (show t.1.val + t.2.val < r+1 by have := t.1.isLt; have := t.2.isLt; omega)
        omega
      have hh := congrArg (fun f : Polynomial K => f.coeff (m (transverse i))) hz
      rw [jetSub_coeff] at hh
      have hu : ∀ n : Fin 2 →₀ ℕ, n 0 + n 1 = r →
          n (transverse i) = m (transverse i) → n = m := by
        intro n hn hn'
        ext j
        fin_cases i <;> fin_cases j <;> simp [transverse] at hn' ⊢ <;> omega
      have : P.coeff m = 0 := by
        have hh' : (∑ n ∈ P.support, if n = m then P.coeff n else 0) = 0 := by
          calc
            _ = ∑ n ∈ P.support, if n 0 + n 1 = r ∧ n (transverse i) = m (transverse i)
                  then P.coeff n else 0 := by
              apply Finset.sum_congr rfl
              intro n hn
              have hc : (n 0 + n 1 = r ∧ n (transverse i) = m (transverse i)) ↔ n = m :=
                ⟨fun h => hu n h.1 h.2, fun h => by subst n; exact ⟨hmdeg,rfl⟩⟩
              simp only [hc]
            _ = 0 := hh
        simpa [hm] using hh'
      exact this
    · exact not_ne_iff.mp (mt MvPolynomial.mem_support_iff.mpr hm)
  · rw [hcoeff]
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro b hb
    rw [jetSub_coeff]
    apply Finset.sum_eq_zero
    intro m hm
    split_ifs with h
    · have : m (transverse i) ≤ m 0 + m 1 := by
        fin_cases i <;> simp [transverse]
      omega
    · rfl

end DML.Eigen
