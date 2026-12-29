module

public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DML.ProjectivePlane

theorem rank_one_factors {R : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (w x y z : R) (h : w*z = x*y) :
    ∃ a b c d : R, w = a*c ∧ x = a*d ∧ y = b*c ∧ z = b*d := by
  classical
  by_cases hw : w = 0
  · have hxy : x*y = 0 := by rw [← h, hw, zero_mul]
    rcases mul_eq_zero.mp hxy with hx | hy
    · exact ⟨0, 1, y, z, by simp [hw], by simp [hx], by simp, by simp⟩
    · exact ⟨x, z, 0, 1, by simp [hw], by simp, by simp [hy], by simp⟩
  obtain ⟨c, d, a, hcd, ha, hd⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors w hw x
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (ha.trans_ne hw)
  have he : c*z = d*y := by
    apply mul_left_cancel₀ ha0
    calc
      a * (c*z) = w*z := by rw [← ha]; ring
      _ = x*y := h
      _ = a * (d*y) := by rw [← hd]; ring
  have hc : c ∣ y := hcd.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_right _ _)
  obtain ⟨b, hb⟩ := hc
  have hz : z = b*d := by
    apply mul_left_cancel₀ (show c ≠ 0 from fun hc => by simp [hc] at ha; exact hw ha.symm)
    rw [he, hb]
    ring
  exact ⟨a, b, c, d, by rw [← ha, mul_comm], by rw [← hd, mul_comm],
    by rw [hb, mul_comm], hz⟩

end DML.ProjectivePlane
