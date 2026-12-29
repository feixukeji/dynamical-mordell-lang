module

public import StrictJet
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial

private def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private def liftMon {K : Type} [Field K] (r a b : ℕ) (i : Fin 2) (c : K) : Poly K :=
  C c * X i ^ (r+a-b) * X (other i) ^ b

private theorem liftMon_jet {K : Type} [Field K] (r a b : ℕ) (i : Fin 2) (c : K)
    (hb : b ≤ r) : jet K r (liftMon r a b i c) = 0 := by
  classical
  have he : liftMon r a b i c =
      monomial (Finsupp.single i (r+a-b) + Finsupp.single (other i) b) c := by
    simp [liftMon, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial]
  rw [he]
  ext t
  change (monomial _ c).coeff (triangleExponent t) = 0
  rw [coeff_monomial]
  split_ifs with h
  · exfalso
    have hh := congrArg (fun m : Fin 2 →₀ ℕ => m 0 + m 1) h
    have ht : (triangleExponent t) 0 + (triangleExponent t) 1 < r := by
      simpa [triangleExponent, Finsupp.add_apply] using
        (show t.1.val + t.2.val < r by have := t.1.isLt; have := t.2.isLt; omega)
    fin_cases i <;> simp [other, Finsupp.add_apply] at hh <;> omega
  · rfl

private theorem liftMon_eval {K : Type} [Field K] (r a b : ℕ) (i : Fin 2) (c : K)
    (hb : b ≤ r) :
    MvPolynomial.aeval (jetSub K i) (liftMon r a b i c) =
      Polynomial.X^r * (Polynomial.C (Polynomial.monomial b c) * Polynomial.X^a) := by
  classical
  have he : (Polynomial.X : Polynomial (Polynomial K))^(r+a-b) * Polynomial.X^b =
      Polynomial.X^r * Polynomial.X^a := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  fin_cases i <;>
    simp [liftMon, jetSub, other, ← Polynomial.C_mul_X_pow_eq_monomial,
      map_mul, map_pow, mul_pow] <;>
    calc
      _ = (Polynomial.X^(r+a-b) * Polynomial.X^b) *
          (Polynomial.C (Polynomial.C c) * Polynomial.C Polynomial.X ^ b) := by ring
      _ = _ := by rw [he]; ring

theorem strict_lift {K : Type} [Field K] (r : ℕ) (i : Fin 2)
    (R : Polynomial (Polynomial K)) (h : ∀ n, (R.coeff n).natDegree ≤ r) :
    ∃ P : Poly K, jet K r P = 0 ∧ MvPolynomial.aeval (jetSub K i) P = Polynomial.X^r * R := by
  classical
  let P : Poly K := ∑ a ∈ R.support, ∑ b ∈ (R.coeff a).support,
    liftMon r a b i ((R.coeff a).coeff b)
  have hb (a b : ℕ) (hb : b ∈ (R.coeff a).support) : b ≤ r :=
    (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hb)).trans (h a)
  refine ⟨P, ?_, ?_⟩
  · dsimp [P]
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro a ha
    rw [map_sum]
    exact Finset.sum_eq_zero fun b hb' => liftMon_jet r a b i _ (hb a b hb')
  · calc
      MvPolynomial.aeval (jetSub K i) P =
          ∑ a ∈ R.support, Polynomial.X^r * (Polynomial.C (R.coeff a) * Polynomial.X^a) := by
        dsimp [P]
        simp only [map_sum]
        apply Finset.sum_congr rfl
        intro a ha
        calc
          _ = ∑ b ∈ (R.coeff a).support, Polynomial.X^r *
              (Polynomial.C (Polynomial.monomial b ((R.coeff a).coeff b)) * Polynomial.X^a) := by
            apply Finset.sum_congr rfl
            intro b hb'
            exact liftMon_eval r a b i _ (hb a b hb')
          _ = _ := by
            have ha' : Polynomial.C (R.coeff a) =
                ∑ b ∈ (R.coeff a).support,
                  Polynomial.C (Polynomial.monomial b ((R.coeff a).coeff b)) := by
              rw [← map_sum]
              congr 1
              exact (R.coeff a).as_sum_support_C_mul_X_pow.trans
                (Finset.sum_congr rfl fun b _ => Polynomial.C_mul_X_pow_eq_monomial)
            rw [ha']
            simp only [Finset.mul_sum, Finset.sum_mul]

      _ = _ := by
        rw [← Finset.mul_sum, ← R.as_sum_support_C_mul_X_pow]

end DML.Eigen
