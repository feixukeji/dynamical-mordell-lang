module
public import WeightChart
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace DML.Eigen

theorem power_rigidity {s : ℝ} (hs : 0 < s) {d e k r : ℕ}
    (he : 0 < e) (hdeg : k*e+r ≤ d*e) {i j : ℤ}
    (hi : s*e < (i : ℝ)) (hj : (j : ℝ) ≤ s*r)
    (hval : (k : ℤ)*i+j = (d : ℤ)*i) : k = d ∧ r = 0 := by
  have hkd : k ≤ d := Nat.le_of_mul_le_mul_right
    (show k*e ≤ d*e by omega) he
  have hv : (k : ℝ) * i + j = (d : ℝ) * i := by exact_mod_cast hval
  have hdg : (k : ℝ)*(e : ℝ)+(r : ℝ) ≤ (d : ℝ)*e := by exact_mod_cast hdeg
  have hdk : d = k := by
    by_contra hn
    have hpos : 0 < (d : ℝ) - k := by
      apply sub_pos.mpr
      exact_mod_cast (lt_of_le_of_ne hkd (Ne.symm hn))
    have hh := mul_lt_mul_of_pos_left hi hpos
    have hh' : s * (r : ℝ) ≤ s * (((d : ℝ) - k) * e) := by
      apply mul_le_mul_of_nonneg_left _ hs.le
      linarith
    nlinarith
  subst d
  exact ⟨rfl, by omega⟩

theorem poly_degree_pow {K : Type} [Field K] (P : Poly K) (hp : P ≠ 0) (n : ℕ) :
    (P^n).totalDegree = n*P.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero _ hp) hp, ih,
      Nat.succ_mul]

theorem prime_degree_pos {K : Type} [Field K] {P : Poly K} (hp : Prime P) :
    0 < P.totalDegree := by
  by_contra! h
  have he : P.totalDegree = 0 := Nat.eq_zero_of_le_zero h
  have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp he
  have hc0 : P.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hc
    exact hp.ne_zero hc
  apply hp.not_isUnit
  rw [hc]
  exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C

theorem prime_relprime {K : Type} [Field K] {P Q : Poly K}
    (hp : Prime P) (hn : ¬ P ∣ Q) : IsRelPrime P Q :=
  hp.irreducible.isRelPrime_iff_not_dvd.mpr hn

end DML.Eigen
