import ZeroCycleChange
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Algebra.Polynomial.Monic

noncomputable section
namespace DML.ProjectivePlane
open Polynomial Function

private def critPoly (d : ℕ) : ℕ → Polynomial ℤ
  | 0 => 0
  | n+1 => 1 + X * (critPoly d n)^d

private theorem critPoly_monic (d n : ℕ) (hd : 0 < d) : (critPoly d (n+1)).Monic := by
  induction n with
  | zero => simp [critPoly, zero_pow hd.ne']
  | succ n ih =>
    change (1 + X * (critPoly d (n+1))^d).Monic
    apply (monic_X.mul (ih.pow d)).add_of_right
    rw [degree_one, degree_mul, degree_X, degree_pow, degree_eq_natDegree ih.ne_zero]
    simp
    positivity

private theorem critPoly_eval {K : Type} [Field K] (c : K) (d n : ℕ) :
    (aeval c) (critPoly d n) = (fun x : K => 1 + c*x^d)^[n] 0 := by
  induction n with
  | zero => simp [critPoly]
  | succ n ih =>
    rw [critPoly, map_add, map_one, map_mul, aeval_X, map_pow, ih, iterate_succ_apply']

theorem critical_integer {K : Type} [Field K] [CharZero K] (c : K) (d : ℕ)
    (hd : 1 < d) (h : ∃ n : ℕ, 0 < n ∧ (fun x : K => 1+c*x^d)^[n] 0 = 0) :
    IsIntegral ℤ c ∧ IsIntegral ℤ c⁻¹ := by
  classical
  obtain ⟨n,hn,hroot⟩ := h
  have hn2 : 2 ≤ n := by
    by_contra hh
    have : n = 1 := by omega
    rw [this, iterate_one] at hroot
    simp [show d ≠ 0 by omega] at hroot
  obtain ⟨k,rfl⟩ : ∃ k, n = (k+1)+1 := ⟨n-2,by omega⟩
  have he : (aeval c) (critPoly d ((k+1)+1)) = 0 := (critPoly_eval c d _).trans hroot
  have hc : IsIntegral ℤ c := ⟨critPoly d ((k+1)+1), critPoly_monic d (k+1) (by omega), he⟩
  have hp (n : ℕ) : IsIntegral ℤ ((aeval c) (critPoly d n)) := by
    induction n with
    | zero => simpa [critPoly] using (isIntegral_zero : IsIntegral ℤ (0 : K))
    | succ n ih =>
      rw [critPoly, map_add, map_one, map_mul, aeval_X, map_pow]
      exact isIntegral_one.add (hc.mul (ih.pow d))
  have he' : 1 + c * ((aeval c) (critPoly d (k+1)))^d = 0 := by
    simpa only [critPoly, map_add, map_one, map_mul, aeval_X, map_pow] using he
  have hc0 : c ≠ 0 := by
    intro hh
    rw [hh, zero_mul, add_zero] at he'
    exact one_ne_zero he'
  have hinv : c⁻¹ = -((aeval c) (critPoly d (k+1)))^d := by
    apply (mul_left_cancel₀ hc0)
    rw [mul_inv_cancel₀ hc0]
    linear_combination he'
  exact ⟨hc, hinv ▸ ((hp (k+1)).pow d).neg⟩

theorem critical_rational {K : Type} [Field K] [CharZero K] (r : ℚ) (d : ℕ)
    (hd : 1 < d)
    (h : ∃ n : ℕ, 0 < n ∧
      (fun x : K => 1 + (algebraMap ℚ K r)*x^d)^[n] 0 = 0) :
    algebraMap ℚ K r = -1 := by
  classical
  obtain ⟨hc,hci⟩ := critical_integer (algebraMap ℚ K r) d hd h
  have hr : IsIntegral ℤ r :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := K)).mp hc
  have hri : IsIntegral ℤ r⁻¹ := by
    apply (isIntegral_algebraMap_iff (A := ℚ) (B := K)).mp
    simpa using hci
  obtain ⟨n,hn,hroot⟩ := h
  have hsc : Semiconj (algebraMap ℚ K) (fun x : ℚ => 1+r*x^d)
      (fun x : K => 1+algebraMap ℚ K r*x^d) := fun x => by simp
  have hq : (fun x : ℚ => 1+r*x^d)^[n] 0 = 0 := by
    apply (map_eq_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mp
    rw [(hsc.iterate_right n) 0, map_zero, hroot]
  have hr0 : r ≠ 0 := by
    intro hh
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [hh, iterate_succ_apply'] at hq
  have hr1 : r ≠ 1 := by
    intro hh
    subst r
    have hnon (k : ℕ) : 0 ≤ (fun x : ℚ => 1+1*x^d)^[k] 0 := by
      induction k with
      | zero => simp
      | succ k ih => rw [iterate_succ_apply']; positivity
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [iterate_succ_apply'] at hq
    have : 0 < 1 + (fun x : ℚ => 1+1*x^d)^[k] 0 ^ d := by
      have := hnon k
      positivity
    change 1 + 1 * (((fun x : ℚ => 1+1*x^d)^[k] 0)^d) = 0 at hq
    rw [one_mul] at hq
    linarith
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hr
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hri
  have hab : a*b = 1 := by
    apply (IsFractionRing.injective ℤ ℚ)
    rw [map_mul, map_one, ha, hb, mul_inv_cancel₀ hr0]
  rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one b hab) with h1 | h1
  · subst a
    have : r = 1 := by simpa using ha.symm
    exact (hr1 this).elim
  · have : r = -1 := by simpa [h1] using ha.symm
    simp [this]

end DML.ProjectivePlane
