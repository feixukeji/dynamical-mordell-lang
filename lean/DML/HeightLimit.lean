module

public import DML.Peaks
public import DML.SelectedChain
public import Mathlib.Topology.Instances.Real.Lemmas

/-! Backward height ratios on a common ultrafilter and the numerical
contradiction in the large first dynamical degree case. -/
@[expose] public noncomputable section
namespace DML.Height
open Filter Function
open scoped Topology

def ratio (h : ℕ → ℝ) (i n : ℕ) := h (n-i) / h n

variable {h : ℕ → ℝ} {M D L C : ℝ} {U : Ultrafilter ℕ}

theorem limits (hu : ∀ᶠ n in (U : Filter ℕ), ∀ i ≤ n, h i ≤ M*h n)
    (hp : ∀ n, 0 < h n) :
    ∃ u : ℕ → ℝ, ∀ i, 0 ≤ u i ∧ u i ≤ M ∧ Tendsto (ratio h i) U (𝓝 (u i)) := by
  have one (i : ℕ) : ∃ a : ℝ, 0 ≤ a ∧ a ≤ M ∧ Tendsto (ratio h i) U (𝓝 a) := by
    have hi : ∀ᶠ n in (U : Filter ℕ), ratio h i n ∈ Set.Icc 0 M :=
      hu.mono fun n hn => ⟨(div_pos (hp _) (hp _)).le,
        (div_le_iff₀ (hp n)).mpr (hn _ (Nat.sub_le _ _))⟩
    obtain ⟨a,⟨ha,hb⟩,ht⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map (ratio h i))
      (le_principal_iff.mpr hi)
    exact ⟨a,ha,hb,ht⟩
  choose u ho using one
  exact ⟨u,ho⟩

theorem positive_ratio (hl : (U : Filter ℕ) ≤ atTop) (hp : ∀ n, 0 < h n)
    (hm : ∀ n, h (n+1) ≤ M*h n)
    {u : ℕ → ℝ} (hu : ∀ i, Tendsto (ratio h i) U (𝓝 (u i))) (i : ℕ) : 0 < u i := by
  have hM : 0 < M := pos_of_mul_pos_left ((hp 1).trans_le (hm 0)) (hp 0).le
  induction i with
  | zero =>
    have e : u 0 = 1 := tendsto_nhds_unique (hu 0)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (div_self (hp n).ne').symm))
    rw [e]; exact zero_lt_one
  | succ i ih =>
    have he : u i ≤ M*u (i+1) := by
      apply le_of_tendsto_of_tendsto (hu i) ((hu (i+1)).const_mul M)
      filter_upwards [(eventually_ge_atTop (i+1)).filter_mono hl] with n hn
      change h (n-i) / h n ≤ M * (h (n-(i+1)) / h n)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by simpa only [show n-(i+1)+1 = n-i by omega]
        using (hm (n-(i+1)))) (hp n).le
    exact pos_of_mul_pos_right (ih.trans_le he) hM.le

theorem limit_three (hl : (U : Filter ℕ) ≤ atTop) (hp : ∀ n, 0 < h n)
    (ht : Tendsto h atTop atTop) {u : ℕ → ℝ} (hu : ∀ i, Tendsto (ratio h i) U (𝓝 (u i)))
    {E : ℕ → Prop} (hr : ∀ n, ¬ E n → L*h (n+1) ≤ h (n+2) + D*h n + C)
    (avoid : ∀ᶠ i in atTop, ∀ᶠ n in (U : Filter ℕ), ¬ E (n-i)) :
    ∀ᶠ i in atTop, L*u (i+1) ≤ u i + D*u (i+2) := by
  have her := (ht.mono_left hl).const_div_atTop C
  filter_upwards [(tendsto_add_atTop_nat 2).eventually avoid] with i hi
  have hlim := ((hu i).add ((hu (i+2)).const_mul D)).add her
  rw [add_zero] at hlim
  apply le_of_tendsto_of_tendsto ((hu (i+1)).const_mul L) hlim
  filter_upwards [hi,(eventually_ge_atTop (i+2)).filter_mono hl] with n hn hn'
  have he := div_le_div_of_nonneg_right (hr _ hn) (hp n).le
  simpa only [show n-(i+2)+1 = n-(i+1) by omega, show n-(i+2)+2 = n-i by omega,
    add_div,mul_div_assoc,ratio] using he

/-- A tail version: curve-wise bounds need only hold after dropping
finitely many exceptional layers. -/
theorem incompatible (u w : ℕ → ℝ) (hd : 0 < D) (hl : D+1 < L)
    (hpos : ∀ i, 0 < u i) (hb : ∀ i, u i ≤ M) (hw : ∀ i, 1 ≤ w i)
    (hr : ∀ᶠ i in atTop, L*u (i+1) ≤ u i + D*u (i+2))
    (hc : ∀ᶠ i in atTop, w (i+1) * u i ≤ D * w i * u (i+1)) : False := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hr.and hc)
  have hw' (i) : 0 < w i := zero_lt_one.trans_le (hw i)
  have step (i : ℕ) : u N / w N ≤ D^i * (u (N+i) / w (N+i)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,mul_assoc,← Nat.add_assoc]
      apply ih.trans
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hd.le i)
      rw [← mul_div_assoc,div_le_div_iff₀ (hw' _) (hw' _)]
      linarith [(hN (N+i) (by omega)).2]
  apply exclude_bounded_ratios (fun i => u (N+i)) hd hl (div_pos (hpos N) (hw' N))
    (fun i => (hpos _).le) (fun i => hb _) _ _
  · exact fun i => (step i).trans (mul_le_mul_of_nonneg_left
      (div_le_self (hpos _).le (hw _)) (pow_nonneg hd.le _))
  · exact Eventually.of_forall fun i => by
      simpa only [Nat.add_assoc] using (hN (N+i) (by omega)).1

end DML.Height
