module

public import DvrBound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace DML.Ramification
open IsLocalRing

private theorem power_linear {R : Type} [CommRing R] (I : Ideal R)
    (x b t : R) (n d : ℕ) (hx : x - t ∈ I) (hb : b - t ∈ I)
    (he : x - b ∈ I^n) :
    (x^d - b^d) - (x-b) * ((d:R) * t^(d-1)) ∈ I^(n+1) := by
  classical
  let S := ∑ i ∈ Finset.range d, x^i * b^(d-1-i)
  have hs : S - (d:R) * t^(d-1) ∈ I := by
    apply Ideal.Quotient.eq.mp
    have hx' := Ideal.Quotient.eq.mpr hx
    have hb' := Ideal.Quotient.eq.mpr hb
    dsimp [S]
    simp only [map_sum, map_mul, map_pow, map_natCast]
    rw [hx', hb', geom_sum₂_self]
  have hh := Ideal.mul_mem_mul he hs
  rw [← pow_succ] at hh
  have hs' : (x^d - b^d) = S * (x-b) := (geom_sum₂_mul x b d).symm
  rw [hs']
  convert hh using 1; ring

private theorem inverse_step {R : Type} [CommRing R] (I : Ideal R)
    (x b t v y : R) (n d : ℕ) (hn : 0 < n) (hx : x-t ∈ I)
    (hb : x-b ∈ I^n) (hy : x^d-y ∈ I^(n+1))
    (hv : v * ((d:R)*t^(d-1)) = 1) :
    x - (b + (y-b^d)*v) ∈ I^(n+1) := by
  have hb' : b-t ∈ I := by
    have hh := (Ideal.pow_le_self (I := I) hn.ne') hb
    convert I.sub_mem hx hh using 1; ring
  have he := power_linear I x b t n d hx hb' hb
  have he' := (I^(n+1)).neg_mem he
  have hh := (I^(n+1)).add_mem ((I^(n+1)).mul_mem_left v he')
    ((I^(n+1)).mul_mem_left v hy)
  convert hh using 1
  linear_combination -(x-b) * hv

theorem unit_root_near {K R : Type} [Field K] [CharZero K] [CommRing R]
    [IsLocalRing R] [Algebra K R] (B : Subalgebra K R) {x : R} {d n : ℕ}
    (hd : 0 < d) {c : K} (hc : c ≠ 0)
    (hx : x - algebraMap K R c ∈ maximalIdeal R)
    (h : ∃ y ∈ B, x^d - y ∈ maximalIdeal R ^ n) :
    ∃ y ∈ B, x-y ∈ maximalIdeal R ^ n := by
  classical
  induction n with
  | zero => exact ⟨0, B.zero_mem, by simp⟩
  | succ n ih =>
    cases n with
    | zero => exact ⟨algebraMap K R c, B.algebraMap_mem c, by simpa using hx⟩
    | succ n =>
      obtain ⟨y,hy,hy'⟩ := h
      obtain ⟨b,hb,hb'⟩ := ih ⟨y,hy,(Ideal.pow_le_pow_right (by omega : n+1 ≤ n+1+1)) hy'⟩
      let q := (d:K)*c^(d-1)
      have hq : q ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (pow_ne_zero _ hc)
      let v := algebraMap K R q⁻¹
      have hv : v * ((d:R)*(algebraMap K R c)^(d-1)) = 1 := by
        change algebraMap K R q⁻¹ * _ = _
        rw [← map_natCast (algebraMap K R), ← map_pow, ← map_mul, ← map_mul]
        change algebraMap K R (q⁻¹ * q) = 1
        rw [inv_mul_cancel₀ hq, map_one]
      exact ⟨b + (y-b^d)*v, B.add_mem hb (B.mul_mem (B.sub_mem hy (B.pow_mem hb _))
        (B.algebraMap_mem _)), inverse_step (maximalIdeal R) x b (algebraMap K R c) v y
          (n+1) d (by omega) hx hb' hy' hv⟩

private theorem root_step {R : Type} [CommRing R] (I : Ideal R)
    (x b t v : R) (n d : ℕ) (hn : 0 < n) (hb : b-t ∈ I)
    (hx : x-b^d ∈ I^n) (hv : v * ((d:R)*t^(d-1)) = 1) :
    let b' := b + (x-b^d)*v
    b'-t ∈ I ∧ x-b'^d ∈ I^(n+1) := by
  dsimp
  have he : (x-b^d)*v ∈ I^n := (I^n).mul_mem_right _ hx
  have he' := (Ideal.pow_le_self (I := I) hn.ne') he
  have hb' : b + (x-b^d)*v - t ∈ I := by
    convert I.add_mem hb he' using 1; ring
  refine ⟨hb', ?_⟩
  have hdiff : b + (x-b^d)*v - b ∈ I^n := by
    simpa only [add_sub_cancel_left] using he
  have hh := (power_linear I (b + (x-b^d)*v) b t n d hb' hb hdiff)
  have hh' := (I^(n+1)).neg_mem hh
  convert hh' using 1
  linear_combination -(x-b^d) * hv

theorem root_approx {K R : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [CommRing R] [IsLocalRing R] [Algebra K R]
    (hr : ∀ x : R, ∃ c : K, x - algebraMap K R c ∈ maximalIdeal R)
    {x : R} (hx : IsUnit x) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ∃ y : R, IsUnit y ∧ x-y^d ∈ maximalIdeal R ^ n := by
  classical
  obtain ⟨c,hc⟩ := hr x
  have hc0 : c ≠ 0 := by
    intro hh
    rw [hh, map_zero, sub_zero] at hc
    exact (notMem_maximalIdeal.mpr hx) hc
  obtain ⟨r,hr'⟩ := IsAlgClosed.exists_pow_nat_eq c hd
  have hr0 : r ≠ 0 := by
    intro hh
    apply hc0
    rw [← hr', hh, zero_pow hd.ne']
  let t := algebraMap K R r
  have ht : IsUnit t := (isUnit_iff_ne_zero.mpr hr0).map (algebraMap K R)
  let q := (d:K)*r^(d-1)
  have hq : q ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (pow_ne_zero _ hr0)
  let v := algebraMap K R q⁻¹
  have hv : v * ((d:R)*t^(d-1)) = 1 := by
    change algebraMap K R q⁻¹ * _ = _
    rw [← map_natCast (algebraMap K R), ← map_pow, ← map_mul, ← map_mul]
    change algebraMap K R (q⁻¹*q) = 1
    rw [inv_mul_cancel₀ hq, map_one]
  have aux (m : ℕ) : ∃ b : R, b-t ∈ maximalIdeal R ∧ x-b^d ∈ maximalIdeal R^(m+1) := by
    induction m with
    | zero =>
      refine ⟨t, by simp, ?_⟩
      simpa [t, ← map_pow, hr'] using hc
    | succ m ih =>
      obtain ⟨b,hb,hb'⟩ := ih
      obtain ⟨hh,hh'⟩ := root_step (maximalIdeal R) x b t v (m+1) d (by omega) hb hb' hv
      exact ⟨_,hh,hh'⟩
  cases n with
  | zero => exact ⟨1,isUnit_one,by simp⟩
  | succ n =>
    obtain ⟨b,hb,hb'⟩ := aux n
    have hu : IsUnit b := by
      apply residue_ne_zero_iff_isUnit b |>.mp
      have he : residue R b = residue R t := sub_eq_zero.mp (by
        rw [← map_sub]
        exact (residue_eq_zero_iff _).mpr hb)
      rw [he]
      exact (residue_ne_zero_iff_isUnit t).mpr ht
    exact ⟨b,hu,hb'⟩

end DML.Ramification
