module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! The fast-run contradiction in §13.2 for λ > δ. One fixed
three-height inequality suffices once the backward ratios exist. -/
@[expose] public section
namespace DML.Height
open Filter
open scoped Topology

/-- A bounded defect cannot grow by a fixed factor > 1. -/
theorem defect_nonpos (v : ℕ → ℝ) {a M : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hbound : ∀ i, v i ≤ M) (hrec : ∀ i, v i ≤ a*v (i+1)) : v 0 ≤ 0 := by
  have he (i : ℕ) : v 0 ≤ a^i * v i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left (hrec i) (pow_nonneg ha _))
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one ha ha').mul_const M
  rw [zero_mul] at ht
  exact ge_of_tendsto' ht (fun i => (he i).trans
    (mul_le_mul_of_nonneg_left (hbound i) (pow_nonneg ha _)))

/-- With λ > δ it suffices to use γ = L−1 and α = Δ/γ.
This avoids a choice of quadratic roots or a limsup over the step size. -/
theorem ratio_contraction (u : ℕ → ℝ) {D L B : ℝ} (hD : 0 < D)
    (hL : D+1 < L) (hu : ∀ i, 0 ≤ u i) (hb : ∀ i, u i ≤ B)
    (hrec : ∀ i, L*u (i+1) ≤ u i + D*u (i+2)) :
    (L-1)*u 1 ≤ u 0 := by
  let g := L-1
  let a := D/g
  have hg : D < g := by unfold g; linarith
  have hg0 := hD.trans hg
  have ha : 0 ≤ a := (div_pos hD hg0).le
  have ha' : a < 1 := (div_lt_one hg0).mpr hg
  have hag : a * g = D := div_mul_cancel₀ _ hg0.ne'
  let v := fun i => g * u (i+1) - u i
  have hv (i) : v i ≤ g*B :=
    (sub_le_self _ (hu i)).trans (mul_le_mul_of_nonneg_left (hb _) hg0.le)
  have hr (i) : v i ≤ a * v (i+1) := by
    unfold v
    rw [mul_sub,← mul_assoc,hag]
    have h := mul_le_mul_of_nonneg_right ha'.le (hu (i+1))
    unfold g
    linarith [hrec i]
  exact sub_nonpos.mp (defect_nonpos v ha ha' hv hr)

theorem exclude_bounded_ratios (u : ℕ → ℝ) {D L B c : ℝ} (hD : 0 < D)
    (hL : D+1 < L) (hc : 0 < c) (hu : ∀ i, 0 ≤ u i) (hb : ∀ i, u i ≤ B)
    (hlower : ∀ i : ℕ, c ≤ D^i * u i)
    (hrec : ∀ᶠ i in atTop, L*u (i+1) ≤ u i + D*u (i+2)) : False := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hrec
  have step (i : ℕ) : (L-1)*u (N+i+1) ≤ u (N+i) := by
    apply ratio_contraction (fun j => u (N+i+j)) hD hL
      (fun _ => hu _) (fun _ => hb _)
    intro j
    simpa only [Nat.add_assoc] using hN (N+i+j) (by omega)
  have decay (i : ℕ) : (L-1)^i * u (N+i) ≤ u N := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,mul_assoc,← Nat.add_assoc]
      exact (mul_le_mul_of_nonneg_left (step i) (pow_nonneg (by linarith) _)).trans ih
  have hg : 0 < L-1 := by linarith
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_pos hD hg).le ((div_lt_one hg).mpr (by linarith : D < L-1))).mul_const (D^N * u N)
  rw [zero_mul] at ht
  apply (not_le.mpr hc)
  apply ge_of_tendsto' ht
  intro i
  apply (hlower (N+i)).trans
  rw [pow_add,div_pow,div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos hg i)).mpr
  calc
    _ = D^i * (D^N * ((L-1)^i * u (N+i))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (decay i) (pow_nonneg hD.le _)) (pow_nonneg hD.le _)

/-- Application to degrees and cover multiplicities. The inequality
Dᵢ ≥ 1 only enters through the uniform lower bound on Dᵢ/mᵢ. -/
theorem exclude_degree_chain (d m : ℕ → ℝ) {D L B C : ℝ}
    (hD : 0 < D) (hL : D+1 < L) (hC : 0 < C)
    (hd : ∀ i, 1 ≤ d i) (hm : ∀ i, 0 < m i)
    (hcap : ∀ i : ℕ, m i ≤ C * D^i) (hfast : ∀ i, d i / m i ≤ B)
    (hrec : ∀ᶠ i in atTop, L*(d (i+1)/m (i+1)) ≤
      d i / m i + D*(d (i+2)/m (i+2))) : False := by
  apply exclude_bounded_ratios (fun i => d i / m i) hD hL (inv_pos.mpr hC)
    (fun i => div_nonneg (zero_le_one.trans (hd i)) (hm i).le) hfast _ hrec
  intro i
  rw [← mul_div_assoc,le_div_iff₀ (hm _), inv_mul_le_iff₀ hC]
  exact (hcap i).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (pow_nonneg hD.le _) (hd i)) hC.le)

end DML.Height
