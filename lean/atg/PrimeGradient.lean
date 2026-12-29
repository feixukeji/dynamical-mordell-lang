module

public import PrimitivePullback
public import FormDerivation
public import GradientIndependence

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open MvPolynomial

theorem prime_gradient {K : Type} [Field K] [CharZero K] {P : Form K} {m : ℕ}
    (hp : P.IsHomogeneous m) (hm : 0 < m) (h : Prime P) :
    PrimitiveTriple (gradient P) := by
  classical
  intro r hr
  have hm' : IsUnit (m : Form K) := by
    have hc : IsUnit (m : K) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne')
    simpa using hc.map (C : K →+* Form K)
  have hd : r ∣ P := by
    have hs : r ∣ ∑ i, X i * pderiv i P := by
      apply Finset.dvd_sum
      intro i hi
      exact dvd_mul_of_dvd_right (hr i) _
    rw [hp.sum_X_mul_pderiv, nsmul_eq_mul] at hs
    exact (hm'.dvd_mul_left).mp hs
  obtain ⟨q, hq⟩ := hd
  rcases h.irreducible.isUnit_or_isUnit hq with hu | hu
  · exact hu
  · have hd' : P ∣ r := by
      rw [hq]
      obtain ⟨u, rfl⟩ := hu
      exact ⟨↑(u⁻¹), by simp [mul_assoc]⟩
    have hz (i : Fin 3) : pderiv i P = 0 := by
      by_contra hn
      have hh := totalDegree_le_of_dvd_of_isDomain (hd'.trans (hr i)) hn
      change P.totalDegree ≤ (pderiv i P).totalDegree at hh
      rw [hp.totalDegree h.ne_zero, (hp.pderiv (i := i)).totalDegree hn] at hh
      omega
    have hh := hp.sum_X_mul_pderiv
    simp only [hz, mul_zero, Finset.sum_const_zero, nsmul_eq_mul] at hh
    have hm0 : (m : Form K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    exact False.elim (h.ne_zero ((mul_eq_zero.mp hh.symm).resolve_left hm0))

end DML.ProjectivePlane
