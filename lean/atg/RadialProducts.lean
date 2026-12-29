module

public import RadialOrder

/-! If every prime factor cuts out a line, logarithmic differentiation
along the Euler operator is regular. Its residue counts the factors. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open IsLocalRing DML.Ramification

variable {K R : Type} [Field K] [CommRing R] [IsLocalRing R]

namespace Radial
variable {ι : K →+* R} {x y : R} {D : R → R} (r : Radial ι x y D)
include r

theorem log_prime {q : R} (hq : Prime q) {w : R} (hw : D w = w)
    (hs : w ∉ maximalIdeal R ^ 2) (hd : q ∣ w) :
    ∃ a : R, D q = q * a ∧ a - 1 ∈ maximalIdeal R := by
  obtain ⟨u,rfl⟩ := hd
  have hu : IsUnit u := by
    by_contra hn
    rw [pow_two] at hs
    exact hs (Ideal.mul_mem_mul (mem_nonunits_iff.mpr hq.not_isUnit)
      (mem_nonunits_iff.mpr hn))
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  refine ⟨1 - v * D u,?_,?_⟩
  · apply hu.mul_right_cancel
    rw [r.rule.mul] at hw
    linear_combination hw + q * D u * hv
  · rw [sub_right_comm,sub_self,zero_sub]
    exact neg_mem (Ideal.mul_mem_left _ _ (r.maps u))

theorem log_count [IsDomain R] [UniqueFactorizationMonoid R] (s : R) (hs : s ≠ 0)
    (h : ∀ q : R, Prime q → q ∣ s → ∃ w, D w = w ∧ w ∉ maximalIdeal R ^ 2 ∧ q ∣ w) :
    ∃ (n : ℕ) (a : R), D s = s * a ∧ a - n ∈ maximalIdeal R ∧ (n = 0 → IsUnit s) := by
  induction s using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hs rfl).elim
  | h₂ s hu =>
    obtain ⟨v,hv⟩ := hu.exists_right_inv
    refine ⟨0,v * D s,by rw [← mul_assoc,hv,one_mul],?_,fun _ => hu⟩
    rw [Nat.cast_zero,sub_zero]
    exact Ideal.mul_mem_left _ _ (r.maps s)
  | h₃ s q hn hq ih =>
    obtain ⟨w,hw,hws,hwq⟩ := h q hq (dvd_mul_right ..)
    obtain ⟨a,ha,ham⟩ := r.log_prime hq hw hws hwq
    obtain ⟨n,b,hb,hbm,_⟩ := ih hn (fun l hl he => h l hl (dvd_mul_of_dvd_right he _))
    refine ⟨n+1,b+a,?_,?_,by simp⟩
    · rw [r.rule.mul,ha,hb]; ring
    · rw [Nat.cast_succ,add_sub_add_comm]
      exact add_mem hbm ham

theorem log_unit [CharZero K] [IsDomain R] [UniqueFactorizationMonoid R]
    (s : R) (hs : s ≠ 0) (hn : ¬ IsUnit s)
    (h : ∀ q : R, Prime q → q ∣ s → ∃ w, D w = w ∧ w ∉ maximalIdeal R ^ 2 ∧ q ∣ w) :
    ∃ a : R, D s = s * a ∧ IsUnit a := by
  obtain ⟨n,a,ha,hm,h₀⟩ := r.log_count s hs h
  refine ⟨a,ha,notMem_maximalIdeal.mp fun he => ?_⟩
  have hu : IsUnit (n:R) := by
    simpa using (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (mt h₀ hn) : (n:K) ≠ 0)).map ι
  exact notMem_maximalIdeal.mpr hu (by simpa using sub_mem he hm)

end Radial

end DML.ProjectivePlane
