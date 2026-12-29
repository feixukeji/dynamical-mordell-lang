module

public import DualExceptional
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! On a surface with the indicated intersection data, an excessive
ratio forces every component of the pullback to be the same prime. -/
@[expose] public noncomputable section
namespace DML.Eigen
open Matrix
open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {C : Type} {B : ExceptionalForm ι} {Z : ι → ℝ} {t : ι}
    (dual : B.G *ᵥ Z = Pi.single t 1)
    (V : C → ι → ℝ) (deg : C → ℝ)
    (pos : ∀ a, 0 < deg a) (inc : ∀ a i, 0 ≤ (B.G *ᵥ V a) i)
    (bez : ∀ a b, a ≠ b → B.pair (V a) (V b) ≤ deg a * deg b)
    {s : ℝ} (hs : 0 < s) (hb : s^2 = Z t)

include dual pos inc bez hs hb

theorem unique_excess {a : C} (ha : s * deg a < V a t) (b : C) (hne : a ≠ b) :
    V b t < s * deg b := by
  by_contra! h
  have h₁ := B.bezout_lower dual _ _ (inc a) (inc b)
  have h₂ := mul_le_mul_of_nonneg_left (bez a b hne) (B.beta_positive dual).le
  have h₃ := mul_lt_mul_of_pos_right ha ((mul_pos hs (pos b)).trans_le h)
  have h₄ := mul_le_mul_of_nonneg_left h (mul_pos hs (pos a)).le
  rw [← hb] at h₁ h₂
  linarith

theorem curve_bound (a : C) (S : Finset C) (e : C → ℝ) (d : ℝ)
    (he : ∀ b ∈ S, 0 < e b) (hnot : ∃ b ∈ S, a ≠ b)
    (hd : ∑ b ∈ S, e b * deg b = d * deg a)
    (hv : ∑ b ∈ S, e b * V b t = d * V a t) :
    V a t ≤ s * deg a := by
  by_contra! ha
  have less (b : C) (h : b ∈ S) (hne : a ≠ b) :
      deg a * (e b * V b t) < V a t * (e b * deg b) := by
    have h₁ := unique_excess dual V deg pos inc bez hs hb ha b hne
    have h₂ := mul_lt_mul_of_pos_left h₁ (pos a)
    have h₃ := mul_lt_mul_of_pos_right ha (pos b)
    apply lt_of_eq_of_lt (show deg a * (e b * V b t) = e b * (deg a * V b t) by ring)
    rw [mul_left_comm (V a t) (e b)]
    exact mul_lt_mul_of_pos_left (by linarith) (he b h)
  have h : (∑ b ∈ S, deg a * (e b * V b t)) < ∑ b ∈ S, V a t * (e b * deg b) := by
    apply Finset.sum_lt_sum
    · intro b h
      rcases eq_or_ne a b with rfl|hne
      · exact le_of_eq (by ring)
      exact (less b h hne).le
    · obtain ⟨b,hb',hne⟩ := hnot
      exact ⟨b,hb',less b hb' hne⟩
  rw [← Finset.mul_sum,← Finset.mul_sum,hd,hv] at h
  exact (lt_irrefl _) (h.trans_eq (by ring))

omit dual pos inc bez hs hb [Fintype ι] [DecidableEq ι] in
theorem saturated_components {a : C} (h : ∀ b, V b t ≤ s * deg b)
    (ha : V a t = s * deg a) (S : Finset C) (e : C → ℝ) (d : ℝ)
    (he : ∀ b ∈ S, 0 < e b)
    (hd : ∑ b ∈ S, e b * deg b = d * deg a)
    (hv : ∑ b ∈ S, e b * V b t = d * V a t) :
    ∀ b ∈ S, V b t = s * deg b := by
  intro b hb'
  apply le_antisymm (h b)
  by_contra! hlt
  have hh : (∑ b ∈ S, e b * V b t) < ∑ b ∈ S, e b * (s * deg b) :=
    Finset.sum_lt_sum (fun b h' => mul_le_mul_of_nonneg_left (h b) (he b h').le)
      ⟨b,hb',mul_lt_mul_of_pos_left hlt (he _ hb')⟩
  simp_rw [mul_left_comm _ s (deg _)] at hh
  rw [hv,← Finset.mul_sum,hd,ha] at hh
  exact (lt_irrefl _) (hh.trans_eq (by ring))

end DML.Eigen
