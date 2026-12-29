module

public import PrimeDegreeBound

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open MvPolynomial

private theorem degree_power {K : Type} [Field K] (A : Form K) (ha : A ≠ 0) (n : ℕ) :
    (A^n).totalDegree = n * A.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ ha) ha, ih]
    simp [Nat.succ_mul]

theorem four_factors {K : Type} [Field K] {A B C T J : Form K} {d : ℕ}
    (hj : J ≠ 0) (hd : J.totalDegree ≤ 3*(d-1))
    (ha : 0 < A.totalDegree) (hb : 0 < B.totalDegree)
    (hc : 0 < C.totalDegree) (ht : 0 < T.totalDegree)
    (ab : IsRelPrime A B) (ac : IsRelPrime A C) (at' : IsRelPrime A T)
    (bc : IsRelPrime B C) (bt : IsRelPrime B T) (ct : IsRelPrime C T)
    (da : A^(d-1) ∣ J) (db : B^(d-1) ∣ J) (dc : C^(d-1) ∣ J) (dt : T ∣ J) :
    False := by
  have ha0 : A ≠ 0 := fun h => by simp [h] at ha
  have hb0 : B ≠ 0 := fun h => by simp [h] at hb
  have hc0 : C ≠ 0 := fun h => by simp [h] at hc
  have ht0 : T ≠ 0 := fun h => by simp [h] at ht
  have hab : IsRelPrime (A^(d-1)) (B^(d-1)) := ab.pow_left.pow_right
  have hac : IsRelPrime (A^(d-1)) (C^(d-1)) := ac.pow_left.pow_right
  have hbc : IsRelPrime (B^(d-1)) (C^(d-1)) := bc.pow_left.pow_right
  have hat : IsRelPrime (A^(d-1)) T := at'.pow_left
  have hbt : IsRelPrime (B^(d-1)) T := bt.pow_left
  have hct : IsRelPrime (C^(d-1)) T := ct.pow_left
  have hdiv := ((hat.mul_left hbt).mul_left hct).mul_dvd
    (((hac.mul_left hbc).mul_dvd (hab.mul_dvd da db) dc)) dt
  have hh := totalDegree_le_of_dvd_of_isDomain hdiv hj
  rw [totalDegree_mul_of_isDomain (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha0)
    (pow_ne_zero _ hb0)) (pow_ne_zero _ hc0)) ht0,
    totalDegree_mul_of_isDomain (mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ hb0))
      (pow_ne_zero _ hc0), totalDegree_mul_of_isDomain (pow_ne_zero _ ha0) (pow_ne_zero _ hb0),
    degree_power _ ha0, degree_power _ hb0, degree_power _ hc0] at hh
  have h1 : d-1 ≤ (d-1)*A.totalDegree := Nat.le_mul_of_pos_right _ ha
  have h2 : d-1 ≤ (d-1)*B.totalDegree := Nat.le_mul_of_pos_right _ hb
  have h3 : d-1 ≤ (d-1)*C.totalDegree := Nat.le_mul_of_pos_right _ hc
  omega

end DML.ProjectivePlane
