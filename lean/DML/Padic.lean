module

public import DML.Interpolation
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Algebra.Basic

/-! The p-adic size estimate in Lemma 4.2 and its return-time consequence. -/
@[expose] public section
namespace DML.Newton
open Filter Function
open scoped fwdDiff Topology

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]

include p in
theorem norm_nat (n : ℕ) : ‖(n : K)‖ = ‖(n : ℚ_[p])‖ := by
  simpa using norm_algebraMap' K (n : ℚ_[p])

theorem factorial_norm (n : ℕ) :
    ‖(n.factorial : K)‖ = ‖(p : ℚ_[p])‖ ^ multiplicity p n.factorial := by
  rw [norm_nat (p := p), Padic.norm_eq_zpow_neg_valuation
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), Padic.valuation_natCast,
    zpow_neg, zpow_natCast, Padic.norm_p, inv_pow]

theorem normalized_decay (hp : 2 < p) (u : ℕ → K)
    (h : ∀ j : ℕ, ‖(Δ_[1]^[j] u) 0‖ ≤ ‖(p : ℚ_[p])‖ ^ j) :
    Tendsto (coeff u) atTop (𝓝 0) := by
  let r := ‖(p : ℚ_[p])‖
  have hr : 0 < r := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (by omega))
  have h1 : r < 1 := Padic.norm_p_lt_one
  have ht : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact (eventually_ge_atTop (b*2)).mono fun n hn => (Nat.le_div_iff_mul_le (by decide)).mpr hn
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le h1).comp ht)
  filter_upwards [eventually_gt_atTop 0] with j hj
  have h2 : 2 * multiplicity p j.factorial < j :=
    (Nat.mul_le_mul_right _ (show 2 ≤ p-1 by omega)).trans_lt
      (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hj.ne')
  change ‖coeff u j‖ ≤ r ^ (j/2)
  rw [coeff,norm_div,factorial_norm (p := p)]
  apply (div_le_div_of_nonneg_right (h j) (pow_nonneg hr.le _)).trans
  rw [div_eq_mul_inv,← pow_sub₀ r hr.ne' (show multiplicity p j.factorial ≤ j by omega)]
  exact pow_le_pow_of_le_one hr.le h1.le (by omega)

variable [IsUltrametricDist K] [CharZero K]

/-- It suffices that normalized finite differences stay in the unit ball.
The proof works over any ultrametric normed extension of ℚ_p. -/
theorem padic_zeros (hp : 2 < p) {ι : Type*} (u : ι → ℕ → K)
    (h : ∀ i (j : ℕ), ‖(Δ_[1]^[j] (u i)) 0‖ ≤ ‖(p : ℚ_[p])‖ ^ j) :
    PeriodicTail (fun n => ∀ i, u i n = 0) :=
  simultaneous u (fun i => normalized_decay hp _ (h i))

/-- The positions in a reduction cycle may use different equations. -/
theorem return_classes (hp : 2 < p) {A : ℕ → Prop} {k : ℕ} (hk : 0 < k)
    (m : ℕ) {ι : Type*} (u : Fin k → ι → ℕ → K)
    (he : ∀ (i : Fin k) (n : ℕ), A (k*n+i.val+m) ↔ ∀ a, u i a n = 0)
    (h : ∀ i a (j : ℕ), ‖(Δ_[1]^[j] (u i a)) 0‖ ≤ ‖(p : ℚ_[p])‖ ^ j) :
    PeriodicTail A := by
  apply PeriodicTail.of_shift m
  apply PeriodicTail.of_classes hk
  intro i
  simp only [he i]
  exact padic_zeros hp (u i) (h i)

end DML.Newton
