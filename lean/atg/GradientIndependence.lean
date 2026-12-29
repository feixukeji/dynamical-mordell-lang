module

public import FormDerivation
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open MvPolynomial

def tripleCross {R : Type} [CommRing R] (x y : Fin 3 → R) : Fin 3 → R :=
  ![x 1*y 2-x 2*y 1, x 2*y 0-x 0*y 2, x 0*y 1-x 1*y 0]

def gradient {K : Type} [Field K] (P : Form K) : Fin 3 → Form K :=
  fun i => pderiv i P

private theorem cross_minor {R : Type} [CommRing R] (x y : Fin 3 → R)
    (h : tripleCross x y = 0) (i j : Fin 3) : x i * y j = x j * y i := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  change x 1*y 2-x 2*y 1 = 0 at h0
  change x 2*y 0-x 0*y 2 = 0 at h1
  change x 0*y 1-x 1*y 0 = 0 at h2
  fin_cases i <;> fin_cases j <;> dsimp <;> first
    | rfl
    | linear_combination h0
    | linear_combination -h0
    | linear_combination h1
    | linear_combination -h1
    | linear_combination h2
    | linear_combination -h2

set_option backward.isDefEq.respectTransparency false in
theorem gradient_cross_ne_zero {K : Type} [Field K] [CharZero K]
    {P Q : Form K} {m : ℕ} (hm : 0 < m)
    (hP : P.IsHomogeneous m) (hQ : Q.IsHomogeneous m)
    (hp : P ≠ 0) (_hq : Q ≠ 0) (hc : IsRelPrime P Q) :
    tripleCross (gradient P) (gradient Q) ≠ 0 := by
  intro h
  have hmin (i j : Fin 3) : pderiv i P * pderiv j Q = pderiv j P * pderiv i Q :=
    cross_minor _ _ h i j
  have he (j : Fin 3) : P * pderiv j Q = Q * pderiv j P := by
    have hh : (∑ i, X i * pderiv i P) * pderiv j Q =
        (∑ i, X i * pderiv i Q) * pderiv j P := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_assoc, hmin i j, mul_assoc]
      ring
    rw [hP.sum_X_mul_pderiv, hQ.sum_X_mul_pderiv] at hh
    simp only [nsmul_eq_mul, mul_assoc] at hh
    exact mul_left_cancel₀ (show (m : Form K) ≠ 0 from Nat.cast_ne_zero.mpr hm.ne') hh
  have hd (j : Fin 3) : pderiv j P = 0 := by
    by_contra hn
    have hdiv : P ∣ pderiv j P := hc.dvd_of_dvd_mul_left (by
      rw [← he j]
      exact dvd_mul_right _ _)
    have hh := totalDegree_le_of_dvd_of_isDomain hdiv hn
    rw [hP.totalDegree hp, (hP.pderiv (i := j)).totalDegree hn] at hh
    omega
  have hh := hP.sum_X_mul_pderiv
  simp only [hd, mul_zero, Finset.sum_const_zero] at hh
  have hm' : (m : Form K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [nsmul_eq_mul] at hh
  exact hp ((mul_eq_zero.mp hh.symm).resolve_left hm')

theorem gradient_cross_homogeneous {K : Type} [Field K]
    {P Q : Form K} {m : ℕ} (hP : P.IsHomogeneous m) (hQ : Q.IsHomogeneous m)
    (i : Fin 3) :
    (tripleCross (gradient P) (gradient Q) i).IsHomogeneous ((m-1)+(m-1)) := by
  fin_cases i <;> exact ((hP.pderiv).mul hQ.pderiv).sub ((hP.pderiv).mul hQ.pderiv)

end DML.ProjectivePlane
