module

public import PeriodicLength

/-! Periodic points with a second inverse branch contribute strictly less
than the critical exponential rate. Use the two equations of the wandering
curve and one pullback, even when all the higher pullbacks are singular. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

theorem bound_stride (u : ℕ → ℝ) {a : ℕ} (ha : 0 < a) {b : ℝ} (hb : 1 ≤ b)
    (h : ∀ k, u (k+a) ≤ u k * b^a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k, u k ≤ C * b^k := by
  obtain ⟨M,hm⟩ := ((finite_Iio a).image u).bddAbove
  refine ⟨max 1 M,le_max_left ..,?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases lt_or_ge k a with hk|hk
    · exact ((hm (mem_image_of_mem u hk)).trans (le_max_right ..)).trans
        (le_mul_of_one_le_right (zero_le_one.trans (le_max_left ..)) (one_le_pow₀ hb))
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_add,← mul_assoc]
    exact (h r).trans (mul_le_mul_of_nonneg_right (ih r (by omega))
      (pow_nonneg (zero_le_one.trans hb) _))

theorem sqrt_stride (v u : ℕ → ℕ) {a : ℕ} (ha : 0 < a) {r : ℕ}
    (h : ∀ k, u (k+a) = u k * r)
    (hv : ∀ k n : ℕ, n+n < v k → n*n ≤ u k)
    {b : ℝ} (hb : 1 ≤ b) (hr : r ≤ (b^a)^2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k, (v k : ℝ) ≤ C * b^k := by
  have h1 : 1 ≤ b^2 := one_le_pow₀ hb
  obtain ⟨C,hC,hc⟩ := bound_stride (fun k => (u k : ℝ)) ha h1 (fun k => by
    rw [h,Nat.cast_mul,← pow_mul,Nat.mul_comm 2 a,pow_mul]
    exact mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))
  refine ⟨2*C+2,by linarith,?_⟩
  intro k
  let n := (v k-1) / 2
  have hn : n*n ≤ u k := by
    by_cases hz : v k = 0
    · simp [n,hz]
    exact hv k n (by unfold n; omega)
  have hk := hc k
  rw [← pow_mul,Nat.mul_comm 2 k,pow_mul] at hk
  have hle : (n : ℝ) ≤ C * b^k := by
    apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans hC) (zero_le_one.trans (one_le_pow₀ hb)))
    rw [mul_pow]
    exact (show (n:ℝ)^2 ≤ u k by rw [sq]; exact_mod_cast hn).trans
      (hk.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)))
  have hv' : (v k : ℝ) ≤ 2*n+2 := by exact_mod_cast (show v k ≤ 2*n+2 by unfold n; omega)
  linarith [one_le_pow₀ hb (n := k)]

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π]
    (h : SmoothN π 2) (f : X ⟶ X) [IsFinite f] [Flat f] [IsDominant f]
    {x : X} (hx : Order.height x = 1) (hi : Function.Injective (fun k : ℕ => (⇑f)^[k] x))

include h hx hi in
theorem periodic_depth {z : X} (hz : IsClosed {z}) {a : ℕ} (ha : 0 < a)
    (he : (⇑f)^[a] z = z) {b : ℝ} (hb : 1 ≤ b)
    (hr : ((localLength (morphismIterate f a) z).toNat : ℝ) ≤ (b^a)^2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k, (depth f x z k : ℝ) ≤ C * b^k := by
  have hn : (⇑f)^[a] x ≠ x := fun e => ha.ne' (hi (show (⇑f)^[a] x = (⇑f)^[0] x from e))
  refine sqrt_stride (depth f x z) (fun k => (crossingLength f x z a k).toNat)
    ha (fun k => by rw [crossing_recurrence f x z he,ENat.toNat_mul]) ?_ hb hr
  intro k n hl
  have hh := crossing_lower h f hx hz he k n (below_depth f hl)
  change _ ≤ crossingLength f x z a k at hh
  rw [← ENat.natCast_toNat (finite_crossing_length f π hx hn z hz k)] at hh
  exact_mod_cast hh

include h hx hi in
theorem periodic_gain {z : X} (hz : IsClosed {z}) {a : ℕ} (ha : 0 < a)
    (he : (⇑f)^[a] z = z) (hy : ∃ y, (⇑f)^[a] y = z ∧ y ≠ z)
    {d : ℕ} (hd : 1 < d) (hr : coverDegree f ≤ d^2) :
    ∀ᶠ b in 𝓝 (d : ℝ), ∃ C : ℝ, 1 ≤ C ∧ ∀ k, (depth f x z k : ℝ) ≤ C * b^k := by
  have hl := (strict_cycle_length f π hz he hy).trans_le (Nat.pow_le_pow_left hr a)
  rw [← pow_mul,Nat.mul_comm 2 a,pow_mul] at hl
  have hl' : ((localLength (morphismIterate f a) z).toNat : ℝ) < ((d : ℝ)^a)^2 := by
    exact_mod_cast hl
  have hc : ContinuousAt (fun b : ℝ => (b^a)^2) (d : ℝ) := by fun_prop
  filter_upwards [continuousAt_const.eventually_lt hc hl',
    eventually_gt_nhds (by exact_mod_cast hd : (1 : ℝ) < d)] with b hb hb'
  exact periodic_depth h f hx hi hz ha he hb'.le hb.le

end DML.Ramification
