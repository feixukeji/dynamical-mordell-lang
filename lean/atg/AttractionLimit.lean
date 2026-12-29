module

public import FiniteExceptional
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Apply Mathlib’s subadditive limit theorem to the negative logarithms of the orders. -/
@[expose] public noncomputable section
namespace DML.Ramification
open Filter Set
open scoped Topology

private def negLog (u : ℕ → ℕ) (n : ℕ) : ℝ := -Real.log (u n : ℝ)

private theorem negLog_subadditive (u : ℕ → ℕ) (hu : ∀ k, 1 ≤ u k)
    (hm : ∀ k l, u k * u l ≤ u (k + l)) : Subadditive (negLog u) := by
  intro k l
  have hp (n : ℕ) : 0 < (u n : ℝ) := by exact_mod_cast (show 0 < u n from hu n)
  have h : (u k : ℝ) * (u l : ℝ) ≤ (u (k + l) : ℝ) := by exact_mod_cast hm k l
  have hh := Real.log_le_log (mul_pos (hp k) (hp l)) h
  rw [Real.log_mul (hp k).ne' (hp l).ne'] at hh
  unfold negLog
  linarith

private theorem negLog_bound (u : ℕ → ℕ) (d : ℕ) (hd : 1 < d)
    (hu : ∀ k, 1 ≤ u k) (ht : ∀ k, u k ≤ 3 * d^k) (k : ℕ) :
    -Real.log 3 - (k : ℝ) * Real.log (d : ℝ) ≤ negLog u k := by
  have hp : 0 < (u k : ℝ) := by exact_mod_cast (show 0 < u k from hu k)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have ht' : (u k : ℝ) ≤ 3 * (d : ℝ)^k := by exact_mod_cast ht k
  have h := Real.log_le_log hp ht'
  rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (pow_ne_zero _ hd'.ne'),
    Real.log_pow] at h
  unfold negLog
  linarith

private theorem negLog_bdd (u : ℕ → ℕ) (d : ℕ) (hd : 1 < d)
    (hu : ∀ k, 1 ≤ u k) (ht : ∀ k, u k ≤ 3 * d^k) :
    BddBelow (range fun n => negLog u n / (n : ℝ)) := by
  have hd' : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
  have h3 : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
  refine ⟨-Real.log 3 - Real.log (d : ℝ), ?_⟩
  rintro _ ⟨n, rfl⟩
  cases n with
  | zero => simp; linarith
  | succ n =>
    have hn : 0 < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.zero_lt_succ n)
    have h := negLog_bound u d hd hu ht (n + 1)
    apply (le_div_iff₀ hn).mpr
    have hn' : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
    nlinarith

theorem root_tendsto (u : ℕ → ℕ) (d : ℕ) (hd : 1 < d)
    (hu : ∀ k, 1 ≤ u k) (hm : ∀ k l, u k * u l ≤ u (k+l))
    (ht : ∀ k, u k ≤ 3*d^k) :
    ∃ b : ℝ, 1 ≤ b ∧ b ≤ d ∧
      Tendsto (fun k : ℕ => (u k : ℝ) ^ ((k : ℝ)⁻¹)) atTop (𝓝 b) ∧
      ∀ k : ℕ, 0 < k → (u k : ℝ) ≤ b^k := by
  let h := negLog_subadditive u hu hm
  have hb := negLog_bdd u d hd hu ht
  let b := Real.exp (-h.lim)
  have htend := h.tendsto_lim hb
  have hr : Tendsto (fun k : ℕ => (u k : ℝ) ^ ((k : ℝ)⁻¹)) atTop (𝓝 b) := by
    have he := Real.continuous_exp.continuousAt.tendsto.comp htend.neg
    change Tendsto _ _ (𝓝 b) at he
    apply he.congr'
    filter_upwards [] with k
    have hp : 0 < (u k : ℝ) := by exact_mod_cast (show 0 < u k from hu k)
    simp only [Function.comp_apply, Real.rpow_def_of_pos hp, negLog]
    congr 1
    ring
  have hlow : 1 ≤ b := ge_of_tendsto hr (Filter.Eventually.of_forall fun k => by
    exact Real.one_le_rpow (by exact_mod_cast hu k) (inv_nonneg.mpr (Nat.cast_nonneg _)))
  have hhigh : b ≤ (d : ℝ) := by
    have ht' : Tendsto (fun k : ℕ => (-(Real.log 3) / (k : ℝ) - Real.log (d : ℝ)))
        atTop (𝓝 (0 - Real.log (d : ℝ))) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).sub_const _
    have hh : 0 - Real.log (d : ℝ) ≤ h.lim := by
      apply le_of_tendsto_of_tendsto ht' htend
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
      have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
      have hh := negLog_bound u d hd hu ht k
      apply (le_div_iff₀ hk').mpr
      field_simp
      nlinarith
    change Real.exp (-h.lim) ≤ (d : ℝ)
    rw [← Real.exp_log (by exact_mod_cast (show 0 < d by omega) : 0 < (d : ℝ)),
      Real.exp_le_exp]
    linarith
  refine ⟨b, hlow, hhigh, hr, ?_⟩
  intro k hk
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hh := h.lim_le_div hb hk.ne'
  change h.lim ≤ -Real.log (u k : ℝ) / (k : ℝ) at hh
  have hh' := (le_div_iff₀ hk').mp hh
  have hp : 0 < (u k : ℝ) := by exact_mod_cast (show 0 < u k from hu k)
  change (u k : ℝ) ≤ Real.exp (-h.lim)^k
  rw [← Real.exp_nat_mul, ← Real.exp_log hp, Real.exp_le_exp]
  nlinarith

/-- A strict uniform exponential bound follows if the root sequence does not tend to (d). -/
theorem exists_bound_of_not_tendsto (u : ℕ → ℕ) (d : ℕ) (hd : 1 < d)
    (hu : ∀ k, 1 ≤ u k) (hm : ∀ k l, u k * u l ≤ u (k+l))
    (ht : ∀ k, u k ≤ 3*d^k)
    (hn : ¬ Tendsto (fun k : ℕ => (u k : ℝ) ^ ((k : ℝ)⁻¹)) atTop (𝓝 (d : ℝ))) :
    ∃ b : ℝ, 1 ≤ b ∧ b < d ∧ ∀ k : ℕ, 0 < k → (u k : ℝ) ≤ b^k := by
  obtain ⟨b, hb, hbd, ht', hbound⟩ := root_tendsto u d hd hu hm ht
  have hlt : b < (d : ℝ) := lt_of_le_of_ne hbd (by
    intro he
    apply hn
    rwa [he] at ht')
  exact ⟨b, hb, hlt, hbound⟩

/-- The root limit equals (d) precisely when no strict uniform exponential bound exists. -/
theorem tendsto_iff_no_bound (u : ℕ → ℕ) (d : ℕ) (hd : 1 < d)
    (hu : ∀ k, 1 ≤ u k) (hm : ∀ k l, u k * u l ≤ u (k+l))
    (ht : ∀ k, u k ≤ 3*d^k) :
    Tendsto (fun k : ℕ => (u k : ℝ) ^ ((k : ℝ)⁻¹)) atTop (𝓝 (d : ℝ)) ↔
      ¬ ∃ b : ℝ, 1 ≤ b ∧ b < d ∧ ∀ k : ℕ, 0 < k → (u k : ℝ) ≤ b^k := by
  constructor
  · intro htend hgap
    obtain ⟨b, hb, hbd, hbound⟩ := hgap
    have hh : (d : ℝ) ≤ b := by
      apply le_of_tendsto htend
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
      calc
        (u k : ℝ) ^ ((k : ℝ)⁻¹) ≤ (b^k) ^ ((k : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) (hbound k hk) (by positivity)
        _ = b := Real.pow_rpow_inv_natCast (by linarith) hk.ne'
    exact (not_le_of_gt hbd) hh
  · intro hn
    by_contra htend
    exact hn (exists_bound_of_not_tendsto u d hd hu hm ht htend)

end DML.Ramification
