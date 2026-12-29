module

public import DvrBound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace DML.Ramification

theorem ratio_power {S R : Type} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [CommRing R] [IsDomain R] [IsLocalRing R] (G : S →+* R) [IsLocalHom G]
    {a b : S} {x y r u v : R} {d : ℕ}
    (h : x = r*y) (hy : y ≠ 0) (hu : IsUnit u) (hv : IsUnit v)
    (h1 : x^d = G a * u) (h2 : G b = y^d * v) :
    ∃ c : S, r^d = G c * (u*v) := by
  classical
  have hdiv : G b ∣ G a := by
    apply hu.dvd_mul_right.mp
    rw [← h1, h, mul_pow, h2]
    refine ⟨r^d * (↑(hv.unit⁻¹) : R), ?_⟩
    calc
      r^d * y^d = (y^d * r^d) * 1 := by ring
      _ = y^d * v * (r^d * (↑(hv.unit⁻¹) : R)) := by
        rw [← hv.mul_val_inv]
        ring
  have hb0 : G b ≠ 0 := h2.symm ▸ mul_ne_zero (pow_ne_zero _ hy) hv.ne_zero
  have hba : b ∣ a := by
    rcases ValuationRing.dvd_total b a with hba | hab
    · exact hba
    obtain ⟨t,ht⟩ := hab
    obtain ⟨w,hw⟩ := hdiv
    have ha0 : G a ≠ 0 := by
      intro ha
      apply hb0
      rw [ht, map_mul, ha, zero_mul]
    have he : G t * w = 1 := by
      apply mul_left_cancel₀ ha0
      rw [mul_one, ← mul_assoc, ← map_mul, ← ht, hw]
    have ht' : IsUnit t := IsUnit.of_map G t (IsUnit.of_mul_eq_one _ he)
    refine ⟨↑(ht'.unit⁻¹), ?_⟩
    rw [ht, mul_assoc, ht'.mul_val_inv, mul_one]
  obtain ⟨c,hc⟩ := hba
  refine ⟨c, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero d hy)
  calc
    y^d * r^d = x^d := by rw [h, mul_pow, mul_comm]
    _ = G a * u := h1
    _ = y^d * (G c * (u*v)) := by rw [hc, map_mul, h2]; ring

end DML.Ramification
