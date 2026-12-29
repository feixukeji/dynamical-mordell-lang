module

public import TowerColength
public import PairColength
public import PairPowers
public import ValuationPair
public import PowerRigidity
public import BoundedSlope

/-! A Bézout estimate without intersection theory. Compare the
valuation filtration with every power of the ideal of two coprime
polynomials of the same degree, then let the power tend to infinity. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable {V : AddValuation F (WithTop ℤ)}
open Module
variable {x y a b : F} {β A : ℕ}
    (E : DivisorChart K V x y) (S : PointTower K V (x/y) y a b β A)

include E S

theorem valuative_bezout (P Q : Poly K) (e N : ℕ)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hp : P.totalDegree = e) (hq : Q.totalDegree = e)
    (hc : IsRelPrime P Q) (h₁ : ↑(N:ℤ) ≤ V (aeval ![a,b] P))
    (h₂ : ↑(N:ℤ) ≤ V (aeval ![a,b] Q)) : N^2 ≤ β*e^2 := by
  have hn := S.nonnegative E
  have hz (i : Fin 2) : 0 ≤ V (![a,b] i) := by fin_cases i; exact hn.1; exact hn.2
  let I := Ideal.span {P,Q}
  obtain ⟨hfin,hbound⟩ := pair_colength P Q e hP hQ hp hq hc
  apply square_bound
  intro n
  obtain ⟨_,hr⟩ := pair_powers (K := K) P Q n
  let L := (Ideal.Quotient.mkₐ K (I^n)).toLinearMap
  have hlow := S.cost E (n*N) L (fun R hR => valuation_pair _ V E.trivial hz P Q N h₁ h₂
    n R (Ideal.Quotient.eq_zero_iff_mem.mp hR))
  have hle := hr.trans (Nat.mul_le_mul_left (n*(n+1)) hbound)
  exact hlow.trans (by
    rw [mul_comm 2 β,mul_assoc]
    exact Nat.mul_le_mul_left β hle)

theorem unique_excess_prime {s : ℝ} (hs : 0 < s) (hsq : s^2 = β)
    (P Q : Poly K) (hp : Prime P) (hq : Prime Q) (hne : ¬ P ∣ Q)
    {i j : ℤ} (hi : V (aeval ![a,b] P) = ↑i) (hj : V (aeval ![a,b] Q) = ↑j)
    (hbig : s * P.totalDegree < (i:ℝ)) : (j:ℝ) ≤ s * Q.totalDegree := by
  by_contra! h
  obtain ⟨N,hN,hN',hs'⟩ := over_degree hs hsq (prime_degree_pos hp)
    (prime_degree_pos hq) hbig h
  have hrel := prime_relprime hp hne
  apply hs'.not_ge
  apply valuative_bezout E S (P^Q.totalDegree) (Q^P.totalDegree) _ N
    (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)
    ((poly_degree_pow _ hp.ne_zero _).trans (Nat.mul_comm ..)) (poly_degree_pow _ hq.ne_zero _)
    hrel.pow_left.pow_right
  · rw [map_pow,V.map_pow,hi,← WithTop.coe_nsmul,nsmul_eq_mul,WithTop.coe_le_coe]
    exact hN
  · rw [map_pow,V.map_pow,hj,← WithTop.coe_nsmul,nsmul_eq_mul,WithTop.coe_le_coe]
    exact hN'

end DML.Eigen
