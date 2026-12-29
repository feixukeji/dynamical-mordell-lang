module
public import DvrBound
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public noncomputable section
namespace DML.Ramification
open IsLocalRing IsDiscreteValuationRing Polynomial

theorem order_adjoin_power {K R : Type} [Field K] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra K R] {t : R} (ht : Irreducible t)
    {h : ℕ} (hh : 0 < h) {x : R} (hx : x ≠ 0)
    (ha : x ∈ Algebra.adjoin K ({t^h} : Set R)) :
    h ∣ (addVal R x).toNat := by
  classical
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨P,hP⟩ := ha
  have hPn : P ≠ 0 := fun he => hx (by simpa [he] using hP.symm)
  let n := P.natTrailingDegree
  have hdvd : (X : Polynomial K)^n ∣ P := by
    apply X_pow_dvd_iff.mpr
    intro d hd
    by_contra hn
    exact (not_le_of_gt hd) (natTrailingDegree_le_of_ne_zero hn)
  obtain ⟨Q,hQ⟩ := hdvd
  have hQ0 : Q.coeff 0 ≠ 0 := by
    have hn : P.coeff n ≠ 0 := coeff_natTrailingDegree_ne_zero.mpr hPn
    have hc : ((X : Polynomial K)^n * Q).coeff n = Q.coeff 0 := by
      simpa using coeff_X_pow_mul Q n 0
    rw [hQ, hc] at hn
    exact hn
  have htmem : t^h ∈ maximalIdeal R :=
    mem_nonunits_iff.mpr ((isUnit_pow_iff (by omega : h ≠ 0)).not.mpr ht.not_isUnit)
  have hunit : IsUnit (aeval (t^h) Q) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    have he := congrArg (aeval (t^h) : Polynomial K →ₐ[K] R) Q.X_mul_divX_add
    simp only [map_add, map_mul, aeval_X, aeval_C] at he
    rw [← he, map_add, map_mul]
    have ht0 : residue R (t^h) = 0 := (residue_eq_zero_iff _).mpr htmem
    rw [ht0, zero_mul, zero_add]
    exact (map_ne_zero ( (residue R).comp (algebraMap K R))).mpr hQ0
  have hv : addVal R x = (↑(h*n) : ℕ∞) := by
    change aeval (t^h) P = x at hP
    rw [← hP, hQ, map_mul, map_pow, aeval_X, ← pow_mul, addVal_mul,
      (addVal_eq_zero_iff.mpr hunit), add_zero, ht.addVal_pow]
  rw [hv, ENat.toNat_natCast]
  exact dvd_mul_right h n

theorem order_near_power {K R : Type} [Field K] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra K R] {t : R} (ht : Irreducible t)
    {h : ℕ} (hh : 0 < h) {x : R} (hx : x ≠ 0)
    (ha : ∃ y ∈ Algebra.adjoin K ({t^h} : Set R),
      x - y ∈ maximalIdeal R ^ ((addVal R x).toNat + 1)) :
    h ∣ (addVal R x).toNat := by
  classical
  obtain ⟨y,hy,he⟩ := ha
  let n := (addVal R x).toNat
  have hxv : addVal R x = (n : ℕ∞) :=
    (ENat.natCast_toNat (mt addVal_eq_top_iff.mp hx)).symm
  have hxy : (n+1 : ℕ∞) ≤ addVal R (x-y) := (val_pow_mem _ _).mp he
  have hyv : addVal R y = addVal R x := by
    have hlt : addVal R x < addVal R (x-y) := by
      rw [hxv]
      exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) hxy
    have heq := (addVal R).map_sub_eq_of_lt_left hlt
    -- Replace x - (x-y) with y.
    simpa using heq
  have hyn : y ≠ 0 := by
    intro hy0
    apply hx
    apply addVal_eq_top_iff.mp
    rw [← hyv, hy0]
    exact (addVal R).map_zero
  simpa only [hyv] using order_adjoin_power ht hh hyn hy

end DML.Ramification
