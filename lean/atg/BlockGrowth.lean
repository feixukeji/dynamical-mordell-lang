module

public import FiniteExceptions

/-! Choose one rate strictly below d for all exceptional points and the
generic block estimate. -/
@[expose] public noncomputable section
namespace DML.Ramification
open Function Set Filter Topology Asymptotics

theorem block_size {c d : ℕ} (hc : c < d) (A : ℕ) (ha : 1 ≤ A) :
    ∃ r : ℕ, 0 < r ∧ (A * c^r : ℕ) < d^r := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have ha' : 0 < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (Nat.cast_nonneg c) hd.le)
    ((div_lt_one hd).mpr (by exact_mod_cast hc))
  obtain ⟨r,hr,he⟩ := ((eventually_gt_atTop 0).and
    (h.eventually (eventually_lt_nhds (one_div_pos.mpr ha')))).exists
  refine ⟨r,hr,?_⟩
  rw [div_pow,div_lt_div_iff₀ (by positivity) ha',one_mul,mul_comm] at he
  exact_mod_cast he

theorem growth_with_stop {A : Type} (g : A → A) (S : Set A) (hS : MapsTo g S S)
    (v : A → ℕ → ℕ) {D N d : ℕ} (hd : 1 < d) (hD : 1 ≤ D)
    (init : ∀ z ∈ S, v z 0 ≤ N)
    (step : ∀ z ∈ S, ∀ k, v z (k+1) ≤ D * v (g z) k)
    {r Q : ℕ} (hr : 0 < r) (hq : Q < d^r)
    {A₀ b₀ : ℝ} (ha₀ : 1 ≤ A₀) (hb₀ : 1 ≤ b₀) (hlt₀ : b₀ < d)
    (block : ∀ᶠ z in cofinite, z ∈ S →
      (∀ k, v z (k+r) ≤ Q * v (g^[r] z) k) ∨ (∀ k, (v z k : ℝ) ≤ A₀ * b₀^k))
    (per : ∀ z ∈ S, (∃ a : ℕ, 0 < a ∧ g^[a] z = z) →
      ∀ᶠ b in 𝓝 (d : ℝ), ∃ C : ℝ, 1 ≤ C ∧ ∀ k, (v z k : ℝ) ≤ C * b^k) :
    ∃ b C : ℝ, 1 ≤ b ∧ b < d ∧ 1 ≤ C ∧ ∀ z ∈ S, ∀ k, (v z k : ℝ) ≤ C * b^k := by
  let T := {z | ¬ (z ∈ S →
      (∀ k, v z (k+r) ≤ Q * v (g^[r] z) k) ∨ (∀ k, (v z k : ℝ) ≤ A₀ * b₀^k))}
  have hf : T.Finite := eventually_cofinite.mp block
  let P := {z ∈ T | z ∈ S ∧ ∃ a : ℕ, 0 < a ∧ g^[a] z = z}
  have hp : P.Finite := hf.subset (fun _ h => h.1)
  have he := hp.eventually_all.mpr (fun z hz => per z hz.2.1 hz.2.2)
  have hpow : ContinuousAt (fun b : ℝ => b^r) (d:ℝ) := by fun_prop
  have hq' : (Q:ℝ) < (d:ℝ)^r := by exact_mod_cast hq
  have hh := ((eventually_gt_nhds (by exact_mod_cast hd : (1:ℝ) < d)).and
    ((continuousAt_const.eventually_lt hpow hq').and (he.and (eventually_gt_nhds hlt₀)))).filter_mono
      (nhdsWithin_le_nhds (s := Iio (d:ℝ)))
  obtain ⟨b,⟨hb,hq'',hp',hb₀'⟩,hlt⟩ := (hh.and eventually_mem_nhdsWithin).exists
  choose! C _ hC using hp'
  obtain ⟨M,hM⟩ := (hp.image C).bddAbove
  let B := max (max A₀ M) ((D:ℝ)^r * N)
  have hA : A₀ ≤ B := (le_max_left ..).trans (le_max_left ..)
  have hB := ha₀.trans hA
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  refine ⟨b,(D:ℝ)^T.ncard * B,hb.le,hlt,one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hD') hB,?_⟩
  apply uniform_exponential g T hf S hS (fun z k => (v z k : ℝ)) hD' hB hb.le hr
  · have coarse (z) (hz : z ∈ S) (k : ℕ) : v z k ≤ D^k*N := by
      induction k generalizing z with
      | zero => simpa using init z hz
      | succ k ih =>
        rw [pow_succ',mul_assoc]
        exact (step z hz k).trans (Nat.mul_le_mul_left _ (ih _ (hS hz)))
    intro z hz k hk
    refine le_trans ?_ (le_max_right ..)
    exact_mod_cast (coarse z hz k).trans (Nat.mul_le_mul_right N (Nat.pow_le_pow_right hD hk.le))
  · intro z hz k
    exact_mod_cast step z hz k
  · intro z hz ht
    rcases (not_not.mp ht) hz with h | h
    case inr =>
      exact Or.inr fun k => (h k).trans (mul_le_mul hA
        (pow_le_pow_left₀ (zero_le_one.trans hb₀) hb₀'.le k)
        (pow_nonneg (zero_le_one.trans hb₀) _) (zero_le_one.trans hB))
    left
    intro k
    have hv : (v z (k+r) : ℝ) ≤ (Q:ℝ) * v (g^[r] z) k := by
      exact_mod_cast h k
    exact hv.trans (mul_le_mul_of_nonneg_right hq''.le (Nat.cast_nonneg _))
  · intro z hz ht hper k
    have h : z ∈ P := ⟨ht,hz,hper⟩
    have h' : C z ≤ B := (hM (mem_image_of_mem _ h)).trans
      ((le_max_right ..).trans (le_max_left ..))
    exact (hC z h k).trans (mul_le_mul_of_nonneg_right h' (pow_nonneg (zero_le_one.trans hb.le) k))

theorem growth_of_block {A : Type} (g : A → A) (S : Set A) (hS : MapsTo g S S)
    (v : A → ℕ → ℕ) {D N d : ℕ} (hd : 1 < d) (hD : 1 ≤ D)
    (init : ∀ z ∈ S, v z 0 ≤ N)
    (step : ∀ z ∈ S, ∀ k, v z (k+1) ≤ D * v (g z) k)
    {r Q : ℕ} (hr : 0 < r) (hq : Q < d^r)
    (block : ∀ᶠ z in cofinite, z ∈ S → ∀ k, v z (k+r) ≤ Q * v (g^[r] z) k)
    (per : ∀ z ∈ S, (∃ a : ℕ, 0 < a ∧ g^[a] z = z) →
      ∀ᶠ b in 𝓝 (d : ℝ), ∃ C : ℝ, 1 ≤ C ∧ ∀ k, (v z k : ℝ) ≤ C * b^k) :
    ∃ b C : ℝ, 1 ≤ b ∧ b < d ∧ 1 ≤ C ∧ ∀ z ∈ S, ∀ k, (v z k : ℝ) ≤ C * b^k := by
  exact growth_with_stop g S hS v hd hD init step hr hq le_rfl le_rfl
    (by exact_mod_cast hd : (1:ℝ) < d) (block.mono fun _ h hz => Or.inl (h hz)) per

theorem rate_small {d : ℕ} {b C : ℝ} (hb : 1 ≤ b) (h : b < d) (hc : 1 ≤ C) :
    (fun k => (↑⌊C * b^k⌋₊ : ℝ)) =o[atTop] (fun k => (d : ℝ)^k) := by
  have hb' := zero_le_one.trans hb
  have hd := lt_of_le_of_lt hb' h
  apply isLittleO_iff.mpr
  intro ε he
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hb' hd.le) ((div_lt_one hd).mpr h)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (eventually_lt_nhds he)] with k hk
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos hd _)] at hk
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (pow_nonneg hd.le k)]
  exact (Nat.floor_le (mul_nonneg (zero_le_one.trans hc) (pow_nonneg hb' _))).trans hk.le

end DML.Ramification
