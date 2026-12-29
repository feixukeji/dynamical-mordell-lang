module

public import AffineAxes
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open Polynomial Finset

def binaryEval {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (p : Polynomial K) (e : ℕ) (x y : R) : R :=
  ∑ k ∈ Finset.range (e+1), algebraMap K R (p.coeff k) * x^k * y^(e-k)

theorem binaryEval_map {K R S : Type} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) (p : Polynomial K) (e : ℕ) (x y : R) :
    f (binaryEval p e x y) = binaryEval p e (f x) (f y) := by
  simp only [binaryEval, map_sum, map_mul, map_pow, f.commutes]

theorem binaryEval_zero {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (p : Polynomial K) (e : ℕ) (x : R) :
    binaryEval p e x 0 = algebraMap K R (p.coeff e) * x^e := by
  classical
  unfold binaryEval
  rw [Finset.sum_eq_single e]
  · simp
  · intro k hk hke
    have : e-k ≠ 0 := by have := Finset.mem_range.mp hk; omega
    rw [zero_pow this, mul_zero]
  · simp

theorem binaryEval_zero_leading {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (p : Polynomial K) (x : R) :
    binaryEval p p.natDegree x 0 = algebraMap K R p.leadingCoeff * x^p.natDegree := by
  rw [binaryEval_zero, Polynomial.coeff_natDegree]

set_option backward.isDefEq.respectTransparency false in
theorem binaryEval_field {K F : Type} [Field K] [Field F] [Algebra K F]
    (p : Polynomial K) (e : ℕ) (hp : p.natDegree ≤ e) (x y : F) (hy : y ≠ 0) :
    binaryEval p e x y = y^e * Polynomial.aeval (x/y) p := by
  unfold binaryEval
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ e := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [Algebra.smul_def, div_pow]
  have he : y^k * y^(e-k) = y^e := by rw [← pow_add, Nat.add_sub_of_le hk']
  field_simp
  rw [← he]
  ring

theorem binaryEval_homogeneous {K : Type} [Field K] {ι : Type}
    (p : Polynomial K) (e n : ℕ) (P Q : MvPolynomial ι K)
    (hP : P.IsHomogeneous n) (hQ : Q.IsHomogeneous n) :
    (binaryEval p e P Q).IsHomogeneous (n*e) := by
  classical
  unfold binaryEval
  apply MvPolynomial.IsHomogeneous.sum
  intro k hk
  have hk' : k ≤ e := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have he : n*k + n*(e-k) = n*e := by rw [← Nat.mul_add, Nat.add_sub_of_le hk']
  change (MvPolynomial.C (p.coeff k) * P^k * Q^(e-k)).IsHomogeneous (n*e)
  simpa only [mul_assoc, he] using (((hP.pow k).mul (hQ.pow (e-k))).C_mul (p.coeff k))

set_option backward.isDefEq.respectTransparency false in
theorem binaryEval_not_both_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (p q : Polynomial K) (hp : p ≠ 0) (hq : q ≠ 0) (hc : IsCoprime p q)
    (x y : F) (hxy : x ≠ 0 ∨ y ≠ 0) :
    ¬ (binaryEval p (max p.natDegree q.natDegree) x y = 0 ∧
       binaryEval q (max p.natDegree q.natDegree) x y = 0) := by
  intro h
  by_cases hy : y = 0
  · subst y
    have hx : x ≠ 0 := hxy.resolve_right (by simp)
    rcases le_total p.natDegree q.natDegree with hle | hle
    · rw [max_eq_right hle, binaryEval_zero_leading] at h
      exact (mul_ne_zero ((map_ne_zero (algebraMap K F)).mpr
        (Polynomial.leadingCoeff_ne_zero.mpr hq)) (pow_ne_zero _ hx)) h.2
    · rw [max_eq_left hle, binaryEval_zero_leading] at h
      exact (mul_ne_zero ((map_ne_zero (algebraMap K F)).mpr
        (Polynomial.leadingCoeff_ne_zero.mpr hp)) (pow_ne_zero _ hx)) h.1
  · rw [binaryEval_field p _ (le_max_left ..) x y hy,
        binaryEval_field q _ (le_max_right ..) x y hy] at h
    have hp' := (mul_eq_zero.mp h.1).resolve_left (pow_ne_zero _ hy)
    have hq' := (mul_eq_zero.mp h.2).resolve_left (pow_ne_zero _ hy)
    obtain ⟨a,b,hab⟩ := hc.map (Polynomial.aeval (x/y) : Polynomial K →ₐ[K] F).toRingHom
    change a * Polynomial.aeval (x/y) p + b * Polynomial.aeval (x/y) q = 1 at hab
    rw [hp', hq', mul_zero, mul_zero, zero_add] at hab
    exact zero_ne_one hab

end DML.ProjectivePlane
