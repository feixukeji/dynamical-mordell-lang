module

public import DML.Sparse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Interval

/-! Pure real-sequence analysis for §13.2 (`lem:rapid`):
1. Repaired quadratic-root-free fast-step three-times decay theorem
   (`limsup_root_le_of_fast_recurrence`).
2. Fast-slow step dichotomy for height sequences (`SlowGrowth` vs `UnboundedFastRuns`)
   for `1 ≤ δ ≤ λ`, `1 < λ`, including:
   - `fast_slow_dichotomy_lam_eq` (`1 < δ = λ`),
   - `fast_slow_dichotomy_lam_gt_runs` and `fast_slow_dichotomy_lam_gt` (`1 ≤ δ < λ`),
   - `fast_runs_dichotomy_eventually_or_transitions` (splitting unbounded fast runs into
     eventually all fast vs arbitrarily late transitions in `Z`). -/

@[expose] public noncomputable section

namespace DML.Rapid

open Filter Finset
open scoped Classical

/-! ### Section 1: Elementary `DML.Sparse` combinatorics -/

private theorem sparse_lt (N : ℕ) : DML.Sparse (fun n => n < N) := by
  intro k
  refine ⟨k * N, fun n hn a => ?_⟩
  have hcard : DML.count (fun m => m < N) a n ≤ N := by
    unfold DML.count
    have hsub : (Finset.Ico a (a + n)).filter (fun m => m < N) ⊆ Finset.range N := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hm ⊢
      exact hm.2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    convert hle
  calc k * DML.count (fun m => m < N) a n
      ≤ k * N := Nat.mul_le_mul_left k hcard
    _ ≤ n := hn

private theorem sparse_mod {Z : ℕ → Prop} (hZ : DML.Sparse Z) {s : ℕ} (hs : 0 < s) (r : ℕ) :
    DML.Sparse (fun j => Z (j * s + r)) := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, fun _ _ _ => by simp⟩
  obtain ⟨N, hN⟩ := hZ (2 * k * s)
  refine ⟨2 * N + 2, fun n hn a => ?_⟩
  have hsub : DML.count (fun j => Z (j * s + r)) a n ≤
      DML.count (fun j => Z (j * s + r)) a (n / 2) +
      DML.count (fun j => Z (j * s + r)) (a + n / 2) (n - n / 2) := by
    unfold DML.count
    have h1 : (Finset.Ico a (a + n)).filter (fun j => Z (j * s + r)) ⊆
        (Finset.Ico a (a + n / 2)).filter (fun j => Z (j * s + r)) ∪
        (Finset.Ico (a + n / 2) (a + n / 2 + (n - n / 2))).filter (fun j => Z (j * s + r)) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union] at hj ⊢
      by_cases hlt : j < a + n / 2
      · exact Or.inl ⟨⟨hj.1.1, hlt⟩, hj.2⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hj.2⟩
    exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have hpart : ∀ b m, N ≤ m →
      2 * k * DML.count (fun j => Z (j * s + r)) b m ≤ m := by
    intro b m hm
    have hinj : DML.count (fun j => Z (j * s + r)) b m ≤
        DML.count Z (b * s + r) (m * s) := by
      unfold DML.count
      refine Finset.card_le_card_of_injOn (fun j => j * s + r) ?_ ?_
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hj ⊢
        refine ⟨⟨?_, ?_⟩, hj.2⟩
        · have : b * s ≤ j * s := Nat.mul_le_mul_right s hj.1.1
          omega
        · have hj_le : j ≤ b + m - 1 := by omega
          have h1 : j * s ≤ (b + m - 1) * s := Nat.mul_le_mul_right s hj_le
          have h2 : (b + m - 1) * s + s = (b + m) * s := by
            have hbm : b + m = (b + m - 1) + 1 := by omega
            conv_rhs => rw [hbm]
            rw [Nat.succ_mul]
          have h3 : (b + m) * s = b * s + m * s := Nat.add_mul b m s
          omega
      · intro j₁ _ j₂ _ heq
        exact Nat.eq_of_mul_eq_mul_right hs (Nat.add_right_cancel heq)
    have hbound := hN (m * s) (by nlinarith) (b * s + r)
    have h1 : (2 * k * DML.count (fun j => Z (j * s + r)) b m) * s ≤ m * s := by
      calc (2 * k * DML.count (fun j => Z (j * s + r)) b m) * s
          = (2 * k * s) * DML.count (fun j => Z (j * s + r)) b m := by ring
        _ ≤ (2 * k * s) * DML.count Z (b * s + r) (m * s) := Nat.mul_le_mul_left (2 * k * s) hinj
        _ ≤ m * s := hbound
    exact Nat.le_of_mul_le_mul_right h1 hs
  have h1 := hpart a (n / 2) (by omega)
  have h2 := hpart (a + n / 2) (n - n / 2) (by omega)
  have hmul : 2 * k * DML.count (fun j => Z (j * s + r)) a n ≤
      2 * k * DML.count (fun j => Z (j * s + r)) a (n / 2) +
      2 * k * DML.count (fun j => Z (j * s + r)) (a + n / 2) (n - n / 2) := by
    calc 2 * k * DML.count (fun j => Z (j * s + r)) a n
        ≤ 2 * k * (DML.count (fun j => Z (j * s + r)) a (n / 2) +
            DML.count (fun j => Z (j * s + r)) (a + n / 2) (n - n / 2)) :=
          Nat.mul_le_mul_left (2 * k) hsub
      _ = _ := Nat.mul_add _ _ _
  have h2eq : 2 * k * DML.count (fun j => Z (j * s + r)) a n =
      2 * (k * DML.count (fun j => Z (j * s + r)) a n) := by ring
  omega

private theorem sparse_of_bounded_runs {F A : ℕ → Prop} (hA : DML.Sparse A) (J₀ D : ℕ)
    (hpersist : ∀ j ≥ J₀, ¬ A j → F j → F (j + 1))
    (hbound : ∀ j₀ ≥ J₀, ∃ t < D, ¬ F (j₀ + t)) :
    DML.Sparse F := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, fun _ _ _ => by simp⟩
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · obtain ⟨t, ht, _⟩ := hbound J₀ le_rfl
    exact (Nat.not_lt_zero t ht).elim
  obtain ⟨N, hN⟩ := hA (4 * k * D)
  let B := J₀ + D
  set M := max (max (2 * N + 2 * J₀ + 2 * D + 2) (2 * k * B + 1)) (B + 2 * D + 1) with hM_def
  have hm_2N : ∀ m ≥ M, 2 * N + 2 * J₀ + 2 * D + 2 ≤ m := fun m hm =>
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm_2kB : ∀ m ≥ M, 2 * k * B + 1 ≤ m := fun m hm =>
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm_BD : ∀ m ≥ M, B + 2 * D + 1 ≤ m := fun m hm =>
    le_trans (le_max_right _ _) hm
  clear_value M
  refine ⟨M, fun m hm a => ?_⟩
  have h1m : 2 * N + 2 * J₀ + 2 * D + 2 ≤ m := hm_2N m hm
  have h2m : 2 * k * B + 1 ≤ m := hm_2kB m hm
  have h3m : B + 2 * D + 1 ≤ m := hm_BD m hm
  have hsplit : DML.count F a m ≤ DML.count F a B + DML.count F (a + B) (m - B) := by
    unfold DML.count
    have hsub : (Finset.Ico a (a + m)).filter F ⊆
        (Finset.Ico a (a + B)).filter F ∪
        (Finset.Ico (a + B) (a + B + (m - B))).filter F := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union] at hj ⊢
      by_cases hlt : j < a + B
      · exact Or.inl ⟨⟨hj.1.1, hlt⟩, hj.2⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hj.2⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hfirst : DML.count F a B ≤ B := by
    unfold DML.count
    calc ((Finset.Ico a (a + B)).filter F).card
        ≤ (Finset.Ico a (a + B)).card := Finset.card_filter_le _ _
      _ = B := by rw [Nat.card_Ico, Nat.add_sub_cancel_left]
  have hsecond : DML.count F (a + B) (m - B) ≤
      D * DML.count A (a + J₀) (m - J₀ + D) := by
    unfold DML.count
    have hmem : ∀ j ∈ (Finset.Ico (a + B) (a + B + (m - B))).filter F,
        ∃ d < D, ∃ u, A u ∧ a + J₀ ≤ u ∧ u < a + J₀ + (m - J₀ + D) ∧ j + d + 1 = u + 1 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_Ico] at hj
      have hjaB : a + B ≤ j := hj.1.1
      have hjm : j < a + B + (m - B) := hj.1.2
      have hFj : F j := hj.2
      obtain ⟨t, htD, hnotFt⟩ := hbound j (by omega)
      let S := (Finset.range (j + D)).filter (fun u => j ≤ u ∧ ¬ F u)
      have hSne : S.Nonempty := ⟨j + t, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega, hnotFt⟩⟩
      let j_end := S.min' hSne
      have hj_endS : j_end ∈ S := Finset.min'_mem S hSne
      have hj_end_lt : j_end < j + D :=
        Finset.mem_range.mp (Finset.mem_filter.mp hj_endS).1
      have hj_le_end : j ≤ j_end := (Finset.mem_filter.mp hj_endS).2.1
      have hj_end_notF : ¬ F j_end := (Finset.mem_filter.mp hj_endS).2.2
      have hj_end_lt_F : ∀ u, j ≤ u → u < j_end → F u := by
        intro u hju huj
        by_contra hnotFu
        have hmemS : u ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hju, hnotFu⟩
        have := Finset.min'_le S u hmemS
        omega
      have hj_lt_end : j < j_end := by
        rcases eq_or_lt_of_le hj_le_end with heq | hlt
        · exfalso; rw [← heq] at hj_end_notF; exact hj_end_notF hFj
        · exact hlt
      let u := j_end - 1
      have hFu : F u := hj_end_lt_F u (by omega) (by omega)
      have hnotFu1 : ¬ F (u + 1) := by
        have : u + 1 = j_end := by omega
        rwa [this]
      have hAu : A u := by
        by_contra hnotA
        exact hnotFu1 (hpersist u (by omega) hnotA hFu)
      refine ⟨j_end - j - 1, by omega, u, hAu, by omega, by omega, by omega⟩
    choose d hd u huA hulo huhi hjeq using hmem
    let g : ℕ → ℕ × ℕ := fun j =>
      if hj : j ∈ (Finset.Ico (a + B) (a + B + (m - B))).filter F then
        (d j hj, u j hj)
      else (0, 0)
    have hcard : ((Finset.Ico (a + B) (a + B + (m - B))).filter F).card ≤
        ((Finset.range D) ×ˢ
          ((Finset.Ico (a + J₀) (a + J₀ + (m - J₀ + D))).filter A)).card := by
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro j hj
        have hj' : j ∈ (Finset.Ico (a + B) (a + B + (m - B))).filter F :=
          Finset.mem_coe.mp hj
        have hg : g j = (d j hj', u j hj') := by
          dsimp only [g]
          exact dite_eq_left_of_eq_true (eq_true hj')
        rw [hg]
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range,
          Finset.mem_filter, Finset.mem_Ico]
        exact ⟨hd j hj', ⟨⟨hulo j hj', huhi j hj'⟩, huA j hj'⟩⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have hj₁' : j₁ ∈ (Finset.Ico (a + B) (a + B + (m - B))).filter F :=
          Finset.mem_coe.mp hj₁
        have hj₂' : j₂ ∈ (Finset.Ico (a + B) (a + B + (m - B))).filter F :=
          Finset.mem_coe.mp hj₂
        have hg1 : g j₁ = (d j₁ hj₁', u j₁ hj₁') := by
          dsimp only [g]; exact dite_eq_left_of_eq_true (eq_true hj₁')
        have hg2 : g j₂ = (d j₂ hj₂', u j₂ hj₂') := by
          dsimp only [g]; exact dite_eq_left_of_eq_true (eq_true hj₂')
        rw [hg1, hg2, Prod.mk.injEq] at heq
        have h1 := hjeq j₁ hj₁'
        have h2 := hjeq j₂ hj₂'
        omega
    rw [Finset.card_product, Finset.card_range] at hcard
    exact hcard
  have hA_bound := hN (m - J₀ + D) (by omega) (a + J₀)
  have h2 : 2 * k * DML.count F (a + B) (m - B) ≤ m - B := by
    have hmul : 4 * k * DML.count F (a + B) (m - B) ≤
        (4 * k * D) * DML.count A (a + J₀) (m - J₀ + D) := by
      calc 4 * k * DML.count F (a + B) (m - B)
          ≤ 4 * k * (D * DML.count A (a + J₀) (m - J₀ + D)) := Nat.mul_le_mul_left _ hsecond
        _ = (4 * k * D) * DML.count A (a + J₀) (m - J₀ + D) := by ring
    have hlen : m - J₀ + D ≤ 2 * (m - B) := by dsimp only [B]; omega
    have hle : 4 * k * DML.count F (a + B) (m - B) ≤ 2 * (m - B) :=
      le_trans (hmul.trans hA_bound) hlen
    have hle2 : 2 * (2 * k * DML.count F (a + B) (m - B)) ≤ 2 * (m - B) := by
      calc 2 * (2 * k * DML.count F (a + B) (m - B))
          = 4 * k * DML.count F (a + B) (m - B) := by ring
        _ ≤ 2 * (m - B) := hle
    exact Nat.le_of_mul_le_mul_left hle2 (by norm_num)
  have htotal : 2 * k * DML.count F a m ≤ 2 * k * B + (m - B) := by
    calc 2 * k * DML.count F a m
        ≤ 2 * k * (DML.count F a B + DML.count F (a + B) (m - B)) :=
          Nat.mul_le_mul_left (2 * k) hsplit
      _ = 2 * k * DML.count F a B + 2 * k * DML.count F (a + B) (m - B) := Nat.mul_add _ _ _
      _ ≤ 2 * k * B + (m - B) := Nat.add_le_add (Nat.mul_le_mul_left (2 * k) hfirst) h2
  have hBge : B ≤ m := by omega
  have h2eq : 2 * k * DML.count F a m = 2 * (k * DML.count F a m) := by ring
  omega

/-! ### Section 2: Repaired quadratic-root-free fast-step three-times decay -/

private theorem fast_iter {u : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (hfast : ∀ i, u (i + 1) ≤ u i / b) :
    ∀ m i : ℕ, u (i + m) ≤ u i / b ^ m := by
  intro m
  induction m with
  | zero => intro i; simp
  | succ m ih =>
    intro i
    calc u (i + (m + 1)) = u ((i + m) + 1) := by ring_nf
      _ ≤ u (i + m) / b := hfast (i + m)
      _ ≤ (u i / b ^ m) / b := div_le_div_of_nonneg_right (ih i) hb.le
      _ = u i / b ^ (m + 1) := by rw [div_div, pow_succ]

/-- Explicit-rate version of the repaired quadratic-root-free fast-step decay theorem:
for any `0 < ε < 1`, `u i ≤ C * (lamPow * (1 - ε))⁻¹ ^ i` for all `i`. -/
theorem limsup_root_le_of_fast_recurrence_rate
    {u : ℕ → ℝ} {Δ b lamPow : ℝ}
    (hu : ∀ i, 0 < u i) (hΔ : 0 < Δ) (hb : 1 < b) (hlam : 0 < lamPow)
    (hfast : ∀ i, u (i + 1) ≤ u i / b)
    (L : ℕ → ℝ)
    (hM_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ L k - Δ ^ k / b ^ k)
    (hL_root : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ᶠ k in atTop, lamPow * (1 - ε) ≤ (L k - Δ ^ k / b ^ k) ^ (1 / (k : ℝ)))
    (hrec : ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ i ≥ N, L k * u i ≤ u (i - k) + Δ ^ k * u (i + k)) :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, u i ≤ C * (lamPow * (1 - ε))⁻¹ ^ i := by
  intro ε hε0 hε1
  set θ : ℝ := (lamPow * (1 - ε))⁻¹
  have hlamε : 0 < lamPow * (1 - ε) := mul_pos hlam (by linarith)
  have hθ_pos : 0 < θ := inv_pos.mpr hlamε
  have hb_pos : 0 < b := by linarith
  have hΔ_pos : 0 < Δ := hΔ
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hL_root (ε / 2) (by linarith) (by linarith))
  let k := max K 1
  have hk1 : 1 ≤ k := le_max_right K 1
  have hk_root : lamPow * (1 - ε / 2) ≤ (L k - Δ ^ k / b ^ k) ^ (1 / (k : ℝ)) :=
    hK k (le_max_left K 1)
  set M : ℝ := L k - Δ ^ k / b ^ k
  have hM_nonneg : 0 ≤ M := hM_nonneg k hk1
  have hlamε' : 0 < lamPow * (1 - ε / 2) := mul_pos hlam (by linarith)
  have hM_pos : 0 < M := by
    by_contra hle
    push Not at hle
    have hM0 : M = 0 := le_antisymm hle hM_nonneg
    have hk_ne : (1 / (k : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    rw [hM0, Real.zero_rpow hk_ne] at hk_root
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ge : (lamPow * (1 - ε / 2)) ^ k ≤ M := by
    have h1 : (lamPow * (1 - ε / 2)) ^ k ≤ (M ^ (1 / (k : ℝ))) ^ k :=
      pow_le_pow_left₀ hlamε'.le hk_root k
    have h2 : (M ^ (1 / (k : ℝ))) ^ k = M := by
      rw [← Real.rpow_natCast (M ^ (1 / (k : ℝ))) k, ← Real.rpow_mul hM_nonneg,
        one_div_mul_cancel hk_pos.ne', Real.rpow_one]
    rwa [h2] at h1
  have hMinv_le : M⁻¹ ≤ θ ^ k := by
    have hθ_ge : (lamPow * (1 - ε / 2))⁻¹ ≤ θ := by
      apply inv_anti₀ hlamε
      exact mul_le_mul_of_nonneg_left (by linarith) hlam.le
    calc M⁻¹ ≤ ((lamPow * (1 - ε / 2)) ^ k)⁻¹ := inv_anti₀ (pow_pos hlamε' k) hM_ge
      _ = (lamPow * (1 - ε / 2))⁻¹ ^ k := by rw [inv_pow]
      _ ≤ θ ^ k := pow_le_pow_left₀ (inv_nonneg.mpr hlamε'.le) hθ_ge k
  obtain ⟨N, hN⟩ := hrec k hk1
  have hstep_back : ∀ n ≥ N + k, M * u n ≤ u (n - k) := by
    intro n hn
    have h1 : L k * u n ≤ u (n - k) + Δ ^ k * u (n + k) := hN n (by omega)
    have h2 : Δ ^ k * u (n + k) ≤ (Δ ^ k / b ^ k) * u n := by
      have hf := fast_iter hb_pos hfast k n
      calc Δ ^ k * u (n + k)
          ≤ Δ ^ k * (u n / b ^ k) := mul_le_mul_of_nonneg_left hf (pow_nonneg hΔ_pos.le k)
        _ = (Δ ^ k / b ^ k) * u n := by ring
    have h3 : L k * u n ≤ u (n - k) + (Δ ^ k / b ^ k) * u n := by linarith
    have h4 : M * u n = L k * u n - (Δ ^ k / b ^ k) * u n := by
      simp only [M]; ring
    linarith
  let j₀ := N + k
  have hclass_ind : ∀ r d : ℕ, M ^ d * u ((j₀ + d) * k + r) ≤ u (j₀ * k + r) := by
    intro r d
    induction d with
    | zero => simp
    | succ d ih =>
      have hge : (j₀ + (d + 1)) * k + r ≥ N + k := by
        have h1 : j₀ ≤ (j₀ + (d + 1)) * k :=
          calc j₀ ≤ 1 * (j₀ + (d + 1)) := by rw [one_mul]; exact Nat.le_add_right _ _
            _ ≤ k * (j₀ + (d + 1)) := Nat.mul_le_mul_right (j₀ + (d + 1)) hk1
            _ = (j₀ + (d + 1)) * k := Nat.mul_comm _ _
        omega
      have hstep := hstep_back ((j₀ + (d + 1)) * k + r) hge
      have hsub : (j₀ + (d + 1)) * k + r - k = (j₀ + d) * k + r := by
        have : (j₀ + (d + 1)) * k + r = ((j₀ + d) * k + r) + k := by ring
        omega
      rw [hsub] at hstep
      calc M ^ (d + 1) * u ((j₀ + (d + 1)) * k + r)
          = M ^ d * (M * u ((j₀ + (d + 1)) * k + r)) := by rw [pow_succ]; ring
        _ ≤ M ^ d * u ((j₀ + d) * k + r) := mul_le_mul_of_nonneg_left hstep (pow_nonneg hM_pos.le d)
        _ ≤ u (j₀ * k + r) := ih
  have hclass_bound : ∀ r < k, ∀ d : ℕ,
      u ((j₀ + d) * k + r) ≤ (u (j₀ * k + r) * M ^ j₀) * ((max 1 θ⁻¹) ^ k * θ ^ ((j₀ + d) * k + r)) := by
    intro r hr d
    have h1 : M ^ (j₀ + d) * u ((j₀ + d) * k + r) ≤ u (j₀ * k + r) * M ^ j₀ := by
      calc M ^ (j₀ + d) * u ((j₀ + d) * k + r)
          = M ^ j₀ * (M ^ d * u ((j₀ + d) * k + r)) := by rw [pow_add]; ring
        _ ≤ M ^ j₀ * u (j₀ * k + r) := mul_le_mul_of_nonneg_left (hclass_ind r d) (pow_nonneg hM_pos.le j₀)
        _ = u (j₀ * k + r) * M ^ j₀ := mul_comm _ _
    have h2 : u ((j₀ + d) * k + r) ≤ (u (j₀ * k + r) * M ^ j₀) * (M⁻¹) ^ (j₀ + d) := by
      have hMpow_pos : 0 < M ^ (j₀ + d) := pow_pos hM_pos (j₀ + d)
      have hmul := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hMpow_pos).le
      rw [← mul_assoc, inv_mul_cancel₀ hMpow_pos.ne', one_mul] at hmul
      rw [inv_pow, mul_comm (u (j₀ * k + r) * M ^ j₀)]
      exact hmul
    have h3 : (M⁻¹) ^ (j₀ + d) ≤ θ ^ ((j₀ + d) * k) := by
      calc (M⁻¹) ^ (j₀ + d) ≤ (θ ^ k) ^ (j₀ + d) := pow_le_pow_left₀ (inv_nonneg.mpr hM_pos.le) hMinv_le _
        _ = θ ^ (k * (j₀ + d)) := by rw [← pow_mul]
        _ = θ ^ ((j₀ + d) * k) := by rw [Nat.mul_comm]
    have h4 : 1 ≤ (max 1 θ⁻¹) ^ k * θ ^ r := by
      have hm1 : 1 ≤ max 1 θ⁻¹ := le_max_left 1 θ⁻¹
      have hm2 : θ⁻¹ ≤ max 1 θ⁻¹ := le_max_right 1 θ⁻¹
      calc (1 : ℝ) = (θ⁻¹) ^ r * θ ^ r := by rw [inv_pow, inv_mul_cancel₀ (pow_pos hθ_pos r).ne']
        _ ≤ (max 1 θ⁻¹) ^ r * θ ^ r :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr hθ_pos.le) hm2 r) (pow_nonneg hθ_pos.le r)
        _ ≤ (max 1 θ⁻¹) ^ k * θ ^ r :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm1 hr.le) (pow_nonneg hθ_pos.le r)
    calc u ((j₀ + d) * k + r)
        ≤ (u (j₀ * k + r) * M ^ j₀) * (M⁻¹) ^ (j₀ + d) := h2
      _ ≤ (u (j₀ * k + r) * M ^ j₀) * θ ^ ((j₀ + d) * k) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg (hu _).le (pow_nonneg hM_pos.le j₀))
      _ = (u (j₀ * k + r) * M ^ j₀) * (1 * θ ^ ((j₀ + d) * k)) := by ring
      _ ≤ (u (j₀ * k + r) * M ^ j₀) * (((max 1 θ⁻¹) ^ k * θ ^ r) * θ ^ ((j₀ + d) * k)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h4 (pow_nonneg hθ_pos.le _))
            (mul_nonneg (hu _).le (pow_nonneg hM_pos.le j₀))
      _ = (u (j₀ * k + r) * M ^ j₀) * ((max 1 θ⁻¹) ^ k * θ ^ ((j₀ + d) * k + r)) := by
          rw [pow_add]; ring
  let C₁ : ℝ := (max 1 θ⁻¹) ^ k * (1 + ∑ r ∈ Finset.range k, u (j₀ * k + r) * M ^ j₀)
  let C₂ : ℝ := 1 + ∑ n ∈ Finset.range (j₀ * k), u n / θ ^ n
  have hm_pos : 0 < (max 1 θ⁻¹) ^ k := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 θ⁻¹)) k
  have hC₁_pos : 0 < C₁ := by
    have hsum_nonneg : 0 ≤ ∑ r ∈ Finset.range k, u (j₀ * k + r) * M ^ j₀ :=
      Finset.sum_nonneg fun r _ => mul_nonneg (hu _).le (pow_nonneg hM_pos.le j₀)
    exact mul_pos hm_pos (by linarith)
  have hC₂_pos : 0 < C₂ := by
    have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.range (j₀ * k), u n / θ ^ n :=
      Finset.sum_nonneg fun n _ => div_nonneg (hu n).le (pow_nonneg hθ_pos.le n)
    linarith
  refine ⟨C₁ + C₂, add_pos hC₁_pos hC₂_pos, fun n => ?_⟩
  by_cases hn : n < j₀ * k
  · have hmem : n ∈ Finset.range (j₀ * k) := Finset.mem_range.mpr hn
    have hle_sum : u n / θ ^ n ≤ ∑ i ∈ Finset.range (j₀ * k), u i / θ ^ i :=
      Finset.single_le_sum (fun i _ => div_nonneg (hu i).le (pow_nonneg hθ_pos.le i)) hmem
    have hun : u n ≤ C₂ * θ ^ n := by
      have hmul := mul_le_mul_of_nonneg_right hle_sum (pow_nonneg hθ_pos.le n)
      rw [div_mul_cancel₀ _ (pow_pos hθ_pos n).ne'] at hmul
      have : 0 ≤ 1 * θ ^ n := by positivity
      simp only [C₂]; linarith
    have : 0 ≤ C₁ * θ ^ n := mul_nonneg hC₁_pos.le (pow_nonneg hθ_pos.le n)
    linarith
  · push Not at hn
    let d := n / k - j₀
    let r := n % k
    have hr : r < k := Nat.mod_lt n (by omega)
    have hj₀_le_div : j₀ ≤ n / k :=
      (Nat.le_div_iff_mul_le (by omega)).mpr hn
    have hneq : n = (j₀ + d) * k + r := by
      have hdiv := Nat.div_add_mod n k
      have h1 : (j₀ + d) * k = k * (n / k) := by
        have : j₀ + d = n / k := by omega
        rw [this, Nat.mul_comm]
      rw [h1]
      exact hdiv.symm
    have hbound_n := hclass_bound r hr d
    rw [← hneq] at hbound_n
    have hsum_le : u (j₀ * k + r) * M ^ j₀ ≤ 1 + ∑ i ∈ Finset.range k, u (j₀ * k + i) * M ^ j₀ := by
      have hmem : r ∈ Finset.range k := Finset.mem_range.mpr hr
      have hsingle := Finset.single_le_sum
        (f := fun i => u (j₀ * k + i) * M ^ j₀)
        (fun i _ => mul_nonneg (hu _).le (pow_nonneg hM_pos.le j₀)) hmem
      linarith
    have hC₁_le : (u (j₀ * k + r) * M ^ j₀) * (max 1 θ⁻¹) ^ k ≤ C₁ := by
      have := mul_le_mul_of_nonneg_right hsum_le hm_pos.le
      simpa only [C₁, mul_comm] using this
    have hle_C₁ : u n ≤ C₁ * θ ^ n := by
      calc u n ≤ (u (j₀ * k + r) * M ^ j₀) * ((max 1 θ⁻¹) ^ k * θ ^ n) := hbound_n
        _ = ((u (j₀ * k + r) * M ^ j₀) * (max 1 θ⁻¹) ^ k) * θ ^ n := by ring
        _ ≤ C₁ * θ ^ n := mul_le_mul_of_nonneg_right hC₁_le (pow_nonneg hθ_pos.le n)
    have : 0 ≤ C₂ * θ ^ n := mul_nonneg hC₂_pos.le (pow_nonneg hθ_pos.le n)
    linarith

/-- Repaired quadratic-root-free fast-step three-times decay theorem:
given `∀ ε > 0, ∀ᶠ k in atTop, lamPow * (1 - ε) ≤ (L k - Δ ^ k / b ^ k) ^ (1 / (k : ℝ))`,
for every `ε > 0` there exist `C > 0` and `θ > lamPow⁻¹` such that `∀ i, u i ≤ C * θ ^ i`. -/
theorem limsup_root_le_of_fast_recurrence
    {u : ℕ → ℝ} {Δ b lamPow : ℝ}
    (hu : ∀ i, 0 < u i) (hΔ : 0 < Δ) (hb : 1 < b) (hlam : 0 < lamPow)
    (hfast : ∀ i, u (i + 1) ≤ u i / b)
    (L : ℕ → ℝ)
    (hM_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ L k - Δ ^ k / b ^ k)
    (hL_root : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, lamPow * (1 - ε) ≤ (L k - Δ ^ k / b ^ k) ^ (1 / (k : ℝ)))
    (hrec : ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ i ≥ N, L k * u i ≤ u (i - k) + Δ ^ k * u (i + k)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ θ : ℝ, lamPow⁻¹ < θ ∧ ∀ i : ℕ, u i ≤ C * θ ^ i := by
  intro ε hε
  let ε' := min (ε / 2) (1 / 2)
  have hε'0 : 0 < ε' := lt_min (by linarith) (by norm_num)
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨C, hC, hbound⟩ :=
    limsup_root_le_of_fast_recurrence_rate hu hΔ hb hlam hfast L hM_nonneg
      (fun δ hδ0 _ => hL_root δ hδ0) hrec ε' hε'0 hε'1
  refine ⟨C, hC, (lamPow * (1 - ε'))⁻¹, ?_, hbound⟩
  rw [← one_div, ← one_div]
  exact one_div_lt_one_div_of_lt (mul_pos hlam (by linarith))
    (mul_lt_of_lt_one_right hlam (by linarith : 1 - ε' < 1))

/-- Convenience variant of `limsup_root_le_of_fast_recurrence` taking a `Tendsto` limit hypothesis. -/
theorem limsup_root_le_of_fast_recurrence_tendsto
    {u : ℕ → ℝ} {Δ b lamPow : ℝ}
    (hu : ∀ i, 0 < u i) (hΔ : 0 < Δ) (hb : 1 < b) (hlam : 0 < lamPow)
    (hfast : ∀ i, u (i + 1) ≤ u i / b)
    (L : ℕ → ℝ)
    (hM_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ L k - Δ ^ k / b ^ k)
    (hL_tendsto : Tendsto (fun k : ℕ => (L k - Δ ^ k / b ^ k) ^ (1 / (k : ℝ))) atTop (nhds lamPow))
    (hrec : ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ i ≥ N, L k * u i ≤ u (i - k) + Δ ^ k * u (i + k)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ θ : ℝ, lamPow⁻¹ < θ ∧ ∀ i : ℕ, u i ≤ C * θ ^ i := by
  refine limsup_root_le_of_fast_recurrence hu hΔ hb hlam hfast L hM_nonneg ?_ hrec
  intro ε hε
  have hlt : lamPow * (1 - ε) < lamPow := by nlinarith
  exact (hL_tendsto.eventually (Ioi_mem_nhds hlt)).mono fun _ hk => hk.le

/-- When `δ < lam`, a fast-decaying positive sequence `u` satisfying the three-times recurrence
cannot be bounded below by `c * (δ ^ s)⁻¹ ^ i`. -/
theorem false_of_lam_gt_visits
    {u : ℕ → ℝ} {δ lam b c : ℝ} {s : ℕ}
    (hs : 0 < s) (hδ : 0 < δ) (hδlam : δ < lam) (hb : 1 < b) (hc : 0 < c)
    (hu : ∀ i, 0 < u i)
    (hfast : ∀ i, u (i + 1) ≤ u i / b)
    (L : ℕ → ℝ)
    (hM_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ L k - (δ ^ s) ^ k / b ^ k)
    (hL_tendsto : Tendsto (fun k : ℕ => (L k - (δ ^ s) ^ k / b ^ k) ^ (1 / (k : ℝ)))
      atTop (nhds (lam ^ s)))
    (hrec : ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ i ≥ N, L k * u i ≤ u (i - k) + (δ ^ s) ^ k * u (i + k))
    (hlower : ∀ i : ℕ, c * (δ ^ s)⁻¹ ^ i ≤ u i) :
    False := by
  have hΔ_pos : 0 < δ ^ s := pow_pos hδ s
  have hlamPow_pos : 0 < lam ^ s := pow_pos (by linarith : 0 < lam) s
  have hΔ_lt_lam : δ ^ s < lam ^ s := pow_lt_pow_left₀ hδlam hδ.le (Nat.ne_of_gt hs)
  let ε : ℝ := (1 - δ ^ s / lam ^ s) / 2
  have hratio_pos : 0 < δ ^ s / lam ^ s := div_pos hΔ_pos hlamPow_pos
  have hratio_lt1 : δ ^ s / lam ^ s < 1 := (div_lt_one hlamPow_pos).mpr hΔ_lt_lam
  have hε0 : 0 < ε := by simp only [ε]; linarith
  have hε1 : ε < 1 := by simp only [ε]; linarith
  obtain ⟨C, hC, hupper⟩ :=
    limsup_root_le_of_fast_recurrence_rate hu hΔ_pos hb hlamPow_pos hfast L hM_nonneg
      (fun ε' hε'0 _ => (hL_tendsto.eventually (Ioi_mem_nhds (by nlinarith : lam ^ s * (1 - ε') < lam ^ s))).mono
        fun _ hk => hk.le)
      hrec ε hε0 hε1
  set θ : ℝ := (lam ^ s * (1 - ε))⁻¹
  have hθ_pos : 0 < θ := inv_pos.mpr (mul_pos hlamPow_pos (by linarith))
  have hθ_lt_δ : θ < (δ ^ s)⁻¹ := by
    apply inv_strictAnti₀ hΔ_pos
    have h1 : δ ^ s < lam ^ s * (1 - ε) := by
      have : lam ^ s * (1 - ε) = lam ^ s - lam ^ s * ε := by ring
      have h2 : lam ^ s * ((1 - δ ^ s / lam ^ s) / 2) = (lam ^ s - δ ^ s) / 2 := by
        field_simp [hlamPow_pos.ne']
      simp only [ε]
      linarith
    exact h1
  have hratio_gt : 1 < (δ ^ s)⁻¹ / θ := by
    rw [one_lt_div hθ_pos]
    exact hθ_lt_δ
  have htend : Tendsto (fun i : ℕ => ((δ ^ s)⁻¹ / θ) ^ i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hratio_gt
  obtain ⟨I, hI⟩ := eventually_atTop.mp (htend.eventually (Ioi_mem_atTop (C / c)))
  have hgt_i : C / c < ((δ ^ s)⁻¹ / θ) ^ I := hI I le_rfl
  have h3 : C < c * ((δ ^ s)⁻¹ / θ) ^ I := by
    have hmul := mul_lt_mul_of_pos_right hgt_i hc
    rw [div_mul_cancel₀ _ hc.ne'] at hmul
    linarith
  have h1 : c * (δ ^ s)⁻¹ ^ I ≤ C * θ ^ I := (hlower I).trans (hupper I)
  have h2 : c * ((δ ^ s)⁻¹ / θ) ^ I ≤ C := by
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr (pow_pos hθ_pos I)).le
    have hlhs : (θ ^ I)⁻¹ * (c * (δ ^ s)⁻¹ ^ I) = c * ((δ ^ s)⁻¹ / θ) ^ I := by
      rw [div_eq_mul_inv ((δ ^ s)⁻¹) θ, mul_pow, inv_pow]
      ring
    have hrhs : (θ ^ I)⁻¹ * (C * θ ^ I) = C := by
      rw [← mul_assoc, mul_comm (θ ^ I)⁻¹ C, mul_assoc, inv_mul_cancel₀ (pow_pos hθ_pos I).ne',
        mul_one]
    rw [hlhs, hrhs] at hmul
    exact hmul
  linarith

/-! ### Section 3: Fast-slow step dichotomy -/

/-- Subexponential (slow) growth along the orbit: for every `ε > 0`,
`h (n + j) ≤ A * exp (ε * j) * h n` uniformly in `n, j`. -/
def SlowGrowth (h : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ n j : ℕ, h (n + j) ≤ A * Real.exp (ε * j) * h n

/-- `h` has arbitrarily long `b`-fast runs along the residue class `r mod s`. -/
def UnboundedFastRuns (h : ℕ → ℝ) (s : ℕ) (r : ℕ) (b : ℝ) : Prop :=
  ∀ D : ℕ, ∃ j₀ : ℕ, ∀ t < D, b * h ((j₀ + t) * s + r) ≤ h ((j₀ + t + 1) * s + r)

private theorem step_iter {h : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hstep : ∀ n, h (n + 1) ≤ M * h n) :
    ∀ k n : ℕ, h (n + k) ≤ M ^ k * h n := by
  intro k
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    intro n
    calc h (n + (k + 1)) = h ((n + k) + 1) := by ring_nf
      _ ≤ M * h (n + k) := hstep (n + k)
      _ ≤ M * (M ^ k * h n) := mul_le_mul_of_nonneg_left (ih n) hM
      _ = M ^ (k + 1) * h n := by rw [pow_succ']; ring

private theorem tendsto_arith_atTop {h : ℕ → ℝ} (hh : Tendsto h atTop atTop)
    {s : ℕ} (hs : 0 < s) (r : ℕ) :
    Tendsto (fun j : ℕ => h (j * s + r)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hh.eventually (Ioi_mem_atTop B))
  refine ⟨N, fun j hj => le_of_lt (hN (j * s + r) ?_)⟩
  have : j ≤ j * s := Nat.le_mul_of_pos_right j hs
  omega

private theorem exists_pow_gt (x r : ℝ) (hr : 1 < r) :
    ∃ k : ℕ, 1 ≤ k ∧ x < r ^ k := by
  have htend : Tendsto (fun k : ℕ => r ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hr
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (Ioi_mem_atTop x))
  exact ⟨max N 1, le_max_right N 1, hN (max N 1) (le_max_left N 1)⟩

private theorem exists_large_L {L : ℕ → ℝ} {lam : ℝ}
    (hL_nonneg : ∀ s : ℕ, 1 ≤ s → 0 ≤ L s)
    (hL : Tendsto (fun s : ℕ => (L s) ^ (1 / (s : ℝ))) atTop (nhds lam))
    {S₀ : ℕ} {μ c : ℝ} (hμ : 0 < μ) (hμlam : μ < lam) (_hc : 0 < c) :
    ∃ s : ℕ, S₀ ≤ s ∧ 1 ≤ s ∧ c * μ ^ s < L s := by
  let α : ℝ := (μ + lam) / 2
  have hμα : μ < α := by simp only [α]; linarith
  have hα_lam : α < lam := by simp only [α]; linarith
  have hα_pos : 0 < α := lt_trans hμ hμα
  have hratio : 1 < α / μ := (one_lt_div hμ).mpr hμα
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hratio).eventually (Ioi_mem_atTop c))
  obtain ⟨S₂, hS₂⟩ := eventually_atTop.mp (hL.eventually (Ioi_mem_nhds hα_lam))
  let s := max (max S₀ S₁) (max S₂ 1)
  have hsS₀ : S₀ ≤ s := le_trans (le_max_left S₀ S₁) (le_max_left _ _)
  have hsS₁ : S₁ ≤ s := le_trans (le_max_right S₀ S₁) (le_max_left _ _)
  have hsS₂ : S₂ ≤ s := le_trans (le_max_left S₂ 1) (le_max_right _ _)
  have hs1 : 1 ≤ s := le_trans (le_max_right S₂ 1) (le_max_right _ _)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLs_nonneg : 0 ≤ L s := hL_nonneg s hs1
  have h1 : c * μ ^ s < α ^ s := by
    have hlt := hS₁ s hsS₁
    have hmul : c * μ ^ s < (α / μ) ^ s * μ ^ s :=
      mul_lt_mul_of_pos_right hlt (pow_pos hμ s)
    rwa [div_pow, div_mul_cancel₀ _ (pow_pos hμ s).ne'] at hmul
  have h2 : α ^ s ≤ L s := by
    have hle : (α ^ s) ^ (1 / (s : ℝ)) ≤ (L s) ^ (1 / (s : ℝ)) := by
      have hr : (α ^ s) ^ (1 / (s : ℝ)) = α := by
        rw [← Real.rpow_natCast α s, ← Real.rpow_mul hα_pos.le, mul_one_div_cancel hs_pos.ne',
          Real.rpow_one]
      rw [hr]
      exact (hS₂ s hsS₂).le
    have hraise := Real.rpow_le_rpow (Real.rpow_nonneg (pow_nonneg hα_pos.le s) _) hle hs_pos.le
    rw [← Real.rpow_mul (pow_nonneg hα_pos.le s), one_div_mul_cancel hs_pos.ne',
      Real.rpow_one, ← Real.rpow_mul hLs_nonneg, one_div_mul_cancel hs_pos.ne',
      Real.rpow_one] at hraise
    exact hraise
  exact ⟨s, hsS₀, hs1, lt_of_lt_of_le h1 h2⟩

private theorem class_persist
    {h : ℕ → ℝ} {Z : ℕ → Prop} {s r : ℕ} {b δ L C : ℝ}
    (hs : 0 < s) (hb : 1 < b) (hδ : 1 ≤ δ)
    (hL_gt : 2 * b + δ ^ s / b < L) (_hC : 0 ≤ C)
    (_hh_pos : ∀ n, 0 < h n) (hh_top : Tendsto h atTop atTop)
    (hthree : ∀ n, ¬ Z n → L * h (n + s) ≤ h (n + 2 * s) + δ ^ s * h n + C) :
    ∃ J₀ : ℕ, ∀ j ≥ J₀, ¬ Z (j * s + r) →
      b * h (j * s + r) ≤ h ((j + 1) * s + r) →
      b * h ((j + 1) * s + r) ≤ h ((j + 2) * s + r) := by
  let a : ℕ → ℝ := fun j => h (j * s + r)
  have ha_top : Tendsto a atTop atTop := tendsto_arith_atTop hh_top hs r
  set γ : ℝ := L - b - δ ^ s / b
  have hγ_pos : 0 < γ := by linarith
  have ha_shift : Tendsto (fun j : ℕ => a (j + 1)) atTop atTop :=
    ha_top.comp (tendsto_add_atTop_nat 1)
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (ha_shift.eventually (Ioi_mem_atTop (C / γ)))
  refine ⟨J₀, fun j hj hnotA hFj => ?_⟩
  by_contra hnotnext
  push Not at hnotnext
  have h3 := hthree (j * s + r) hnotA
  have hidx1 : j * s + r + s = (j + 1) * s + r := by ring
  have hidx2 : j * s + r + 2 * s = (j + 2) * s + r := by ring
  rw [hidx1, hidx2] at h3
  have ha_gt : C / γ < a (j + 1) := hJ₀ j hj
  have hb_pos : 0 < b := by linarith
  have hterm : δ ^ s * a j ≤ (δ ^ s / b) * a (j + 1) := by
    have h1 : δ ^ s * (b * a j) ≤ δ ^ s * a (j + 1) :=
      mul_le_mul_of_nonneg_left hFj (pow_nonneg (by linarith) s)
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hb_pos.le)
    have h3' : b⁻¹ * (δ ^ s * (b * a j)) = δ ^ s * a j := by
      field_simp
    rw [h3'] at h2
    calc δ ^ s * a j ≤ b⁻¹ * (δ ^ s * a (j + 1)) := h2
      _ = (δ ^ s / b) * a (j + 1) := by ring
  have hcontr : γ * a (j + 1) < C := by
    have h4 : L * a (j + 1) < (b + δ ^ s / b) * a (j + 1) + C := by
      have : (b + δ ^ s / b) * a (j + 1) = b * a (j + 1) + (δ ^ s / b) * a (j + 1) := by ring
      linarith
    have : γ * a (j + 1) = L * a (j + 1) - (b + δ ^ s / b) * a (j + 1) := by
      simp only [γ]; ring
    linarith
  have : C < C := by
    calc C = γ * (C / γ) := (mul_div_cancel₀ C hγ_pos.ne').symm
      _ < γ * a (j + 1) := mul_lt_mul_of_pos_left ha_gt hγ_pos
      _ < C := hcontr
  linarith

private theorem count_Ico_succ {P : ℕ → Prop} (a n : ℕ) :
    DML.count P a (n + 1) = DML.count P a n + if P (a + n) then 1 else 0 := by
  unfold DML.count
  have hsplit : Finset.Ico a (a + (n + 1)) = insert (a + n) (Finset.Ico a (a + n)) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [hsplit, Finset.filter_insert]
  by_cases hP : P (a + n)
  · have hnotmem : a + n ∉ (Finset.Ico a (a + n)).filter P := by
      simp only [Finset.mem_filter, Finset.mem_Ico, not_and]
      intro _; omega
    simp only [hP, ↓reduceIte, Finset.card_insert_of_notMem hnotmem]
  · simp [hP]

/-- Split `UnboundedFastRuns` in a single residue class `r mod s` into the exact two geometric
cases of `lem:rapid`: either all steps are eventually `b`-fast, or there are arbitrarily long
`b`-fast runs ending at arbitrarily late transition points in `Z`. -/
theorem fast_runs_dichotomy_eventually_or_transitions
    {h : ℕ → ℝ} {Z : ℕ → Prop} {s r : ℕ} {b δ L C : ℝ}
    (hs : 0 < s) (hb : 1 < b) (hδ : 1 ≤ δ)
    (hL_gt : 2 * b + δ ^ s / b < L) (hC : 0 ≤ C)
    (hh_pos : ∀ n, 0 < h n) (hh_top : Tendsto h atTop atTop)
    (hthree : ∀ n, ¬ Z n → L * h (n + s) ≤ h (n + 2 * s) + δ ^ s * h n + C)
    (hrun : UnboundedFastRuns h s r b) :
    (∃ j₀ : ℕ, ∀ i ≥ j₀, b * h (i * s + r) ≤ h ((i + 1) * s + r)) ∨
    (∀ N D : ℕ, ∃ t : ℕ, N ≤ t ∧ Z (t * s + r) ∧ D ≤ t ∧
      ∀ u < D, b * h ((t - u) * s + r) ≤ h ((t - u + 1) * s + r)) := by
  by_cases hev : ∃ j₀ : ℕ, ∀ i ≥ j₀, b * h (i * s + r) ≤ h ((i + 1) * s + r)
  · exact Or.inl hev
  · right
    push Not at hev
    obtain ⟨J₀, hpersist⟩ := class_persist hs hb hδ hL_gt hC hh_pos hh_top hthree
    intro N D
    let K : ℕ := max (J₀ + 1) (N + D + 1)
    obtain ⟨j_start, hj_start⟩ := hrun (K + D + 1)
    set j₀ : ℕ := max j_start K with hj₀_def
    have hj₀_ge_start : j_start ≤ j₀ := le_max_left _ _
    have hj₀_ge_K : K ≤ j₀ := le_max_right _ _
    have hj₀_ge_J₀ : J₀ + 1 ≤ j₀ := le_trans (le_max_left _ _) hj₀_ge_K
    have hj₀_ge_ND : N + D + 1 ≤ j₀ := le_trans (le_max_right _ _) hj₀_ge_K
    clear_value j₀
    have hrun_prefix : ∀ u < D + 1, b * h ((j₀ + u) * s + r) ≤ h ((j₀ + u + 1) * s + r) := by
      intro u hu
      have hlt : j₀ - j_start + u < K + D + 1 := by omega
      have h1 := hj_start (j₀ - j_start + u) hlt
      have heq1 : j_start + (j₀ - j_start + u) = j₀ + u := by omega
      rw [heq1] at h1
      exact h1
    have hex_not : ∃ t, j₀ ≤ t ∧ ¬ (b * h (t * s + r) ≤ h ((t + 1) * s + r)) := by
      obtain ⟨i, hi, hlt⟩ := hev (j₀ + D)
      exact ⟨i, by omega, not_le.mpr hlt⟩
    let T := (Finset.range (Nat.find hex_not + 1)).filter
      (fun t => j₀ ≤ t ∧ ¬ (b * h (t * s + r) ≤ h ((t + 1) * s + r)))
    have hTne : T.Nonempty := by
      have hspec := Nat.find_spec hex_not
      exact ⟨Nat.find hex_not, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), hspec⟩⟩
    set tstar := T.min' hTne with htstar_def
    have htstarT : tstar ∈ T := Finset.min'_mem T hTne
    have htstar_le : tstar ≤ Nat.find hex_not :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp htstarT).1)
    have htstar_ge : j₀ ≤ tstar := (Finset.mem_filter.mp htstarT).2.1
    have htstar_notF : ¬ (b * h (tstar * s + r) ≤ h ((tstar + 1) * s + r)) :=
      (Finset.mem_filter.mp htstarT).2.2
    clear_value tstar
    have htstar_all_lt : ∀ u, j₀ ≤ u → u < tstar →
        b * h (u * s + r) ≤ h ((u + 1) * s + r) := by
      intro u hju hut
      by_cases huD : u < j₀ + D + 1
      · have h1 := hrun_prefix (u - j₀) (by omega)
        have : j₀ + (u - j₀) = u := by omega
        rwa [this] at h1
      · by_contra hnotFu
        have hmemT : u ∈ T := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hju, hnotFu⟩
        have := Finset.min'_le T u hmemT
        omega
    have htstar_ge_D : j₀ + D + 1 ≤ tstar := by
      by_contra hlt
      push Not at hlt
      have h1 := hrun_prefix (tstar - j₀) (by omega)
      have heq : j₀ + (tstar - j₀) = tstar := Nat.add_sub_of_le htstar_ge
      rw [heq] at h1
      exact htstar_notF h1
    set t := tstar - 1 with ht_def
    clear_value t
    have ht_ge_j₀ : j₀ ≤ t := by omega
    have hFt : b * h (t * s + r) ≤ h ((t + 1) * s + r) := htstar_all_lt t ht_ge_j₀ (by omega)
    have hnotFt1 : ¬ (b * h ((t + 1) * s + r) ≤ h ((t + 2) * s + r)) := by
      have h1 : t + 1 = tstar := by omega
      have h2 : t + 2 = tstar + 1 := by omega
      rw [h1, h2]
      exact htstar_notF
    have hAt : Z (t * s + r) := by
      by_contra hnotA
      exact hnotFt1 (hpersist t (by omega) hnotA hFt)
    refine ⟨t, by omega, hAt, by omega, fun u hu => htstar_all_lt (t - u) (by omega) (by omega)⟩

private theorem slowGrowth_of_bounded_fast_runs
    {h : ℕ → ℝ} {Z : ℕ → Prop} {s : ℕ} {b δ L C M ε : ℝ}
    (hs : 0 < s) (hb : 1 < b) (hδ : 1 ≤ δ) (_hM : 0 ≤ M) (hε : 0 < ε)
    (hb_le_ρ₁ : b ≤ Real.exp (ε / 4) ^ s)
    (hL_gt : 2 * b + δ ^ s / b < L) (hC : 0 ≤ C)
    (hh_pos : ∀ n, 0 < h n) (hh_top : Tendsto h atTop atTop)
    (hstep : ∀ n, h (n + 1) ≤ M * h n)
    (hZ : DML.Sparse Z)
    (hthree : ∀ n, ¬ Z n → L * h (n + s) ≤ h (n + 2 * s) + δ ^ s * h n + C)
    (hbounded : ∀ r : Fin s, ¬ UnboundedFastRuns h s r.val b) :
    ∃ A : ℝ, 0 < A ∧ ∀ n j : ℕ, h (n + j) ≤ A * Real.exp (ε * j) * h n := by
  let ρ₁ : ℝ := Real.exp (ε / 4) ^ s
  have hexp_gt : 1 < Real.exp (ε / 4) := Real.one_lt_exp_iff.mpr (by linarith)
  have hρ₁_gt : 1 < ρ₁ := one_lt_pow₀ hexp_gt (Nat.ne_of_gt hs)
  have hρ₁_pos : 0 < ρ₁ := by linarith
  let M' : ℝ := max M 1
  have hM1 : 1 ≤ M' := le_max_right M 1
  have hM'_pos : 0 < M' := by linarith
  have hstep' : ∀ n, h (n + 1) ≤ M' * h n := fun n =>
    (hstep n).trans (mul_le_mul_of_nonneg_right (le_max_left M 1) (hh_pos n).le)
  obtain ⟨k, hk1, hM_lt⟩ := exists_pow_gt M' (Real.exp (ε / 4)) hexp_gt
  have hMs_lt : M' ^ s < ρ₁ ^ k := by
    calc M' ^ s < (Real.exp (ε / 4) ^ k) ^ s := pow_lt_pow_left₀ hM_lt hM'_pos.le (Nat.ne_of_gt hs)
      _ = (Real.exp (ε / 4) ^ s) ^ k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = ρ₁ ^ k := rfl
  have hclass : ∀ r : ℕ, r < s → ∃ N₁ : ℕ, ∀ t m : ℕ, N₁ ≤ m →
      h ((t + m) * s + r) ≤ ρ₁ ^ (2 * m) * h (t * s + r) := by
    intro r hr
    let a : ℕ → ℝ := fun j => h (j * s + r)
    let F : ℕ → Prop := fun j => b * a j ≤ a (j + 1)
    have ha_pos : ∀ j, 0 < a j := fun j => hh_pos (j * s + r)
    obtain ⟨J₀, hpersist⟩ := class_persist hs hb hδ hL_gt hC hh_pos hh_top hthree
    have hF_sparse : DML.Sparse F := by
      have hnot : ∃ D : ℕ, ∀ j₀ : ℕ, ∃ t < D, ¬ F (j₀ + t) := by
        have hbnd := not_forall.mp (hbounded ⟨r, hr⟩)
        push Not at hbnd
        obtain ⟨D, hD⟩ := hbnd
        exact ⟨D, fun j₀ => by
          obtain ⟨t, htD, hlt⟩ := hD j₀
          exact ⟨t, htD, not_le.mpr hlt⟩⟩
      obtain ⟨D, hD⟩ := hnot
      refine sparse_of_bounded_runs (sparse_mod hZ hs r) J₀ D ?_ ?_
      · intro j hj hnotA hFj
        have := hpersist j hj hnotA hFj
        simpa only [F, a] using this
      · intro j₀ _
        obtain ⟨t, htD, hnotF⟩ := hD j₀
        exact ⟨t, htD, fun hFt => hnotF hFt⟩
    obtain ⟨N₁, hN₁⟩ := hF_sparse k
    refine ⟨N₁, fun t m hm => ?_⟩
    by_cases hle1 : M' ^ s ≤ ρ₁
    · have hind : ∀ n : ℕ, a (t + n) ≤ ρ₁ ^ n * a t := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hstep_n : a (t + n + 1) ≤ M' ^ s * a (t + n) := by
            have := step_iter hM'_pos.le hstep' s ((t + n) * s + r)
            have hidx1 : (t + n) * s + r + s = (t + n + 1) * s + r := by ring
            rw [hidx1] at this
            exact this
          calc a (t + (n + 1)) = a (t + n + 1) := by rw [Nat.add_assoc]
            _ ≤ M' ^ s * a (t + n) := hstep_n
            _ ≤ ρ₁ * (ρ₁ ^ n * a t) :=
                mul_le_mul hle1 ih (ha_pos (t + n)).le (by linarith)
            _ = ρ₁ ^ (n + 1) * a t := by rw [pow_succ']; ring
      calc h ((t + m) * s + r) = a (t + m) := rfl
        _ ≤ ρ₁ ^ m * a t := hind m
        _ ≤ ρ₁ ^ (2 * m) * a t :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ₁_gt.le (by omega)) (ha_pos t).le
    · push Not at hle1
      set K_rat : ℝ := M' ^ s / ρ₁
      have hK_gt : 1 < K_rat := (one_lt_div hρ₁_pos).mpr hle1
      have hK_pos : 0 < K_rat := by linarith
      have hK_le : K_rat ≤ ρ₁ ^ k := by
        dsimp only [K_rat]
        rw [div_le_iff₀ hρ₁_pos]
        calc M' ^ s ≤ ρ₁ ^ k := hMs_lt.le
          _ ≤ ρ₁ ^ k * ρ₁ := le_mul_of_one_le_right (pow_nonneg hρ₁_pos.le k) hρ₁_gt.le
      have hind : ∀ n : ℕ, a (t + n) ≤ K_rat ^ (DML.count F t n) * ρ₁ ^ n * a t := by
        intro n
        induction n with
        | zero => simp [DML.count]
        | succ n ih =>
          have hcount_succ : DML.count F t (n + 1) =
              DML.count F t n + if F (t + n) then 1 else 0 := count_Ico_succ t n
          have hstep_n : a (t + n + 1) ≤ M' ^ s * a (t + n) := by
            have := step_iter hM'_pos.le hstep' s ((t + n) * s + r)
            have hidx1 : (t + n) * s + r + s = (t + n + 1) * s + r := by ring
            rw [hidx1] at this
            exact this
          rw [hcount_succ]
          by_cases hF : F (t + n)
          · simp only [hF, ↓reduceIte]
            have ha_step : a (t + n + 1) ≤ K_rat * ρ₁ * a (t + n) := by
              have : K_rat * ρ₁ = M' ^ s := div_mul_cancel₀ _ hρ₁_pos.ne'
              rw [this]; exact hstep_n
            calc a (t + (n + 1)) = a (t + n + 1) := by rw [Nat.add_assoc]
              _ ≤ K_rat * ρ₁ * a (t + n) := ha_step
              _ ≤ K_rat * ρ₁ * (K_rat ^ (DML.count F t n) * ρ₁ ^ n * a t) :=
                  mul_le_mul_of_nonneg_left ih (mul_nonneg hK_pos.le hρ₁_pos.le)
              _ = K_rat ^ (DML.count F t n + 1) * ρ₁ ^ (n + 1) * a t := by
                  rw [pow_succ, pow_succ']; ring
          · simp only [hF, ↓reduceIte, add_zero]
            have ha_notF : a (t + n + 1) ≤ b * a (t + n) := le_of_not_ge hF
            have ha_step : a (t + n + 1) ≤ ρ₁ * a (t + n) :=
              ha_notF.trans (mul_le_mul_of_nonneg_right hb_le_ρ₁ (ha_pos _).le)
            calc a (t + (n + 1)) = a (t + n + 1) := by rw [Nat.add_assoc]
              _ ≤ ρ₁ * (K_rat ^ (DML.count F t n) * ρ₁ ^ n * a t) :=
                  ha_step.trans (mul_le_mul_of_nonneg_left ih hρ₁_pos.le)
              _ = K_rat ^ (DML.count F t n) * ρ₁ ^ (n + 1) * a t := by
                  rw [pow_succ']; ring
      have hcnt := hN₁ m hm t
      have hcnt_half : DML.count F t m ≤ m / k := by
        have : k * DML.count F t m ≤ m := hcnt
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact this)
      calc h ((t + m) * s + r)
          = a (t + m) := rfl
        _ ≤ K_rat ^ (DML.count F t m) * ρ₁ ^ m * a t := hind m
        _ ≤ K_rat ^ (m / k) * ρ₁ ^ m * a t := by
            apply mul_le_mul_of_nonneg_right _ (ha_pos t).le
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ hK_gt.le hcnt_half) (pow_nonneg hρ₁_pos.le m)
        _ ≤ (ρ₁ ^ k) ^ (m / k) * ρ₁ ^ m * a t := by
            apply mul_le_mul_of_nonneg_right _ (ha_pos t).le
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hK_pos.le hK_le (m / k)) (pow_nonneg hρ₁_pos.le m)
        _ = ρ₁ ^ (k * (m / k)) * ρ₁ ^ m * a t := by rw [← pow_mul]
        _ ≤ ρ₁ ^ m * ρ₁ ^ m * a t := by
            apply mul_le_mul_of_nonneg_right _ (ha_pos t).le
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ hρ₁_gt.le (Nat.mul_div_le m k)) (pow_nonneg hρ₁_pos.le m)
        _ = ρ₁ ^ (2 * m) * a t := by rw [← pow_add, two_mul]
  choose Nf hNf using hclass
  let N₁ := (Finset.range s).sup (fun r => if hr : r < s then Nf r hr else 0)
  let A : ℝ := max (M' ^ s) (M' ^ (N₁ * s + s))
  have hA_pos : 0 < A := lt_of_lt_of_le (pow_pos hM'_pos s) (le_max_left _ _)
  refine ⟨A, hA_pos, fun n j => ?_⟩
  let r := n % s
  let j₀ := n / s
  have hr : r < s := Nat.mod_lt n hs
  have hn_eq : n = j₀ * s + r := by
    have hdiv := Nat.div_add_mod n s
    dsimp only [j₀, r]
    rw [Nat.mul_comm] at hdiv
    exact hdiv.symm
  let m := (n + j - r) / s - j₀
  let n' := (j₀ + m) * s + r
  have hr_le_nj : r ≤ n + j :=
    calc r ≤ j₀ * s + r := Nat.le_add_left r (j₀ * s)
      _ = n := hn_eq.symm
      _ ≤ n + j := Nat.le_add_right n j
  have hj₀_le_div : j₀ ≤ (n + j - r) / s :=
    (Nat.le_div_iff_mul_le hs).mpr (by omega)
  have hn'_eq : n' = (n + j - r) / s * s + r := by
    have : j₀ + m = (n + j - r) / s := by omega
    simp only [n', this]
  have hdiv_njr : s * ((n + j - r) / s) + (n + j - r) % s = n + j - r := Nat.div_add_mod (n + j - r) s
  have hdiv_njr' : (n + j - r) / s * s + (n + j - r) % s = n + j - r := by
    rw [Nat.mul_comm]; exact hdiv_njr
  have hmod_njr : (n + j - r) % s < s := Nat.mod_lt (n + j - r) hs
  have hn'_le : n' ≤ n + j := by
    rw [hn'_eq]
    have h1 : (n + j - r) / s * s ≤ n + j - r := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le (n + j - r) s
    omega
  have hdiff_lt : n + j - n' < s := by
    rw [hn'_eq]
    have h1 : n + j - r < (n + j - r) / s * s + s := by
      have := hdiv_njr'
      omega
    omega
  have hn'_add : n' = n + m * s := by
    calc n' = (j₀ + m) * s + r := rfl
      _ = (j₀ * s + r) + m * s := by rw [Nat.add_mul, Nat.mul_comm m s]; ring
      _ = n + m * s := by rw [← hn_eq]
  have hn_le_n' : n ≤ n' := by omega
  have hdiff_eq : n' - n = m * s := by omega
  have hstep_nj : h (n + j) ≤ M' ^ (n + j - n') * h n' := by
    have := step_iter hM'_pos.le hstep' (n + j - n') n'
    rwa [Nat.add_sub_of_le hn'_le] at this
  have hMs_le_A : M' ^ s ≤ A := le_max_left _ _
  by_cases hm : Nf r hr ≤ m
  · have hbound := hNf r hr j₀ m hm
    rw [← hn_eq] at hbound
    have h1 : h (n + j) ≤ M' ^ s * (ρ₁ ^ (2 * m) * h n) := by
      calc h (n + j) ≤ M' ^ (n + j - n') * h n' := hstep_nj
        _ ≤ M' ^ s * (ρ₁ ^ (2 * m) * h n) :=
            mul_le_mul (pow_le_pow_right₀ hM1 hdiff_lt.le) hbound
              (hh_pos n').le (pow_nonneg hM'_pos.le s)
    have h2 : ρ₁ ^ (2 * m) ≤ Real.exp (ε * j) := by
      have hms_le_j : m * s ≤ j := by omega
      calc ρ₁ ^ (2 * m) = (Real.exp (ε / 4) ^ s) ^ (2 * m) := rfl
        _ = Real.exp (ε / 4) ^ (s * (2 * m)) := by rw [← pow_mul]
        _ = Real.exp (ε / 4) ^ (2 * (m * s)) := by ring_nf
        _ ≤ Real.exp (ε / 4) ^ (2 * j) :=
            pow_le_pow_right₀ hexp_gt.le (by omega)
        _ = Real.exp ((ε / 4) * ((2 * j : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ = Real.exp ((ε / 2) * (j : ℝ)) := by push_cast; congr 1; ring
        _ ≤ Real.exp (ε * (j : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
    calc h (n + j) ≤ M' ^ s * (ρ₁ ^ (2 * m) * h n) := h1
      _ ≤ A * (Real.exp (ε * j) * h n) :=
          mul_le_mul hMs_le_A (mul_le_mul_of_nonneg_right h2 (hh_pos n).le)
            (mul_nonneg (pow_nonneg hρ₁_pos.le _) (hh_pos n).le) hA_pos.le
      _ = A * Real.exp (ε * j) * h n := by ring
  · push Not at hm
    have hm_le_N₁ : m ≤ N₁ := by
      have hsup : Nf r hr ≤ N₁ := by
        have hmem : r ∈ Finset.range s := Finset.mem_range.mpr hr
        calc Nf r hr = if hr' : r < s then Nf r hr' else 0 := by simp [hr]
          _ ≤ (Finset.range s).sup (fun r => if hr' : r < s then Nf r hr' else 0) :=
              Finset.le_sup (f := fun r => if hr' : r < s then Nf r hr' else 0) hmem
      omega
    have hdiff_le : n' - n ≤ N₁ * s := by
      rw [hdiff_eq]
      exact Nat.mul_le_mul_right s hm_le_N₁
    have h1 : h (n + j) ≤ M' ^ (N₁ * s + s) * h n := by
      calc h (n + j) ≤ M' ^ (n + j - n') * h n' := hstep_nj
        _ ≤ M' ^ s * (M' ^ (n' - n) * h n) :=
            mul_le_mul (pow_le_pow_right₀ hM1 hdiff_lt.le)
              (by have := step_iter hM'_pos.le hstep' (n' - n) n; rwa [Nat.add_sub_of_le hn_le_n'] at this)
              (hh_pos n').le (pow_nonneg hM'_pos.le s)
        _ = M' ^ (s + (n' - n)) * h n := by rw [pow_add]; ring
        _ ≤ M' ^ (N₁ * s + s) * h n :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 (by omega)) (hh_pos n).le
    have hexp_ge : 1 ≤ Real.exp (ε * (j : ℝ)) := Real.one_le_exp (by positivity)
    calc h (n + j) ≤ M' ^ (N₁ * s + s) * h n := h1
      _ = M' ^ (N₁ * s + s) * (1 * h n) := by ring
      _ ≤ A * (Real.exp (ε * (j : ℝ)) * h n) :=
          mul_le_mul (le_max_right _ _) (mul_le_mul_of_nonneg_right hexp_ge (hh_pos n).le)
            (by linarith [hh_pos n]) hA_pos.le
      _ = A * Real.exp (ε * (j : ℝ)) * h n := by ring

private theorem false_of_slowGrowth_lam_gt
    {h : ℕ → ℝ} {δ lam : ℝ} {L : ℕ → ℝ}
    (hδ1 : 1 ≤ δ) (hδlam : δ < lam)
    (hh_pos : ∀ n, 0 < h n) (hh_top : Tendsto h atTop atTop)
    (hL_nonneg : ∀ s : ℕ, 1 ≤ s → 0 ≤ L s)
    (hL : Tendsto (fun s : ℕ => (L s) ^ (1 / (s : ℝ))) atTop (nhds lam))
    (hthree : ∃ S₀ : ℕ, ∀ s ≥ S₀, ∃ Z : ℕ → Prop, DML.Sparse Z ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ¬ Z n → L s * h (n + s) ≤ h (n + 2 * s) + δ ^ s * h n + C)
    (hslow : SlowGrowth h) :
    False := by
  have hδ : 0 < δ := by linarith
  have hlam1 : 1 < lam := by linarith
  have hlam_pos : 0 < lam := by linarith
  let ε : ℝ := Real.log lam / 4
  have hε_pos : 0 < ε := div_pos (Real.log_pos hlam1) (by norm_num)
  let q : ℝ := Real.exp ε
  have hq_gt1 : 1 < q := Real.one_lt_exp_iff.mpr hε_pos
  have hq_pos : 0 < q := by linarith
  have hq4 : q ^ 4 = lam := by
    have h1 : q ^ 4 = Real.exp (4 * ε) := by
      dsimp only [q]
      rw [← Real.exp_nat_mul]
      congr 1
    rw [h1]
    have h4 : 4 * ε = Real.log lam := by simp only [ε]; ring
    rw [h4, Real.exp_log hlam_pos]
  have hq3_lt : q ^ 3 < lam := by
    rw [← hq4]
    exact pow_lt_pow_right₀ hq_gt1 (by norm_num)
  obtain ⟨A, hA_pos, hA_bound⟩ := hslow ε hε_pos
  obtain ⟨S₀, hS₀⟩ := hthree
  let α : ℝ := max δ (q ^ 3)
  have hα_pos : 0 < α := lt_of_lt_of_le hδ (le_max_left _ _)
  have hα_lt_lam : α < lam := max_lt hδlam hq3_lt
  let β : ℝ := (α + lam) / 2
  have hαβ : α < β := by simp only [β]; linarith
  have hβlam : β < lam := by simp only [β]; linarith
  have hβ_pos : 0 < β := lt_trans hα_pos hαβ
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hα_pos).mpr hαβ)).eventually
      (Ioi_mem_atTop (4 : ℝ)))
  obtain ⟨S₂, hS₂⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ hq_gt1 (by norm_num : 2 ≠ 0))).eventually
      (Ioi_mem_atTop A))
  obtain ⟨S₃, hS₃⟩ := eventually_atTop.mp (hL.eventually (Ioi_mem_nhds hβlam))
  let s := max (max S₀ S₁) (max S₂ (max S₃ 1))
  have hs_ge_S₀ : S₀ ≤ s := le_trans (le_max_left _ _) (le_max_left _ _)
  have hs_ge_S₁ : S₁ ≤ s := le_trans (le_max_right _ _) (le_max_left _ _)
  have hs_ge_S₂ : S₂ ≤ s := le_trans (le_max_left _ _) (le_max_right _ _)
  have hs_ge_S₃ : S₃ ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hs_pos : 0 < s := lt_of_lt_of_le Nat.zero_lt_one
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  have hs_rpos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hLs_nonneg : 0 ≤ L s := hL_nonneg s hs_pos
  have h4α_lt_Ls : 4 * α ^ s < L s := by
    have h1 : 4 * α ^ s < β ^ s := by
      have hlt := hS₁ s hs_ge_S₁
      have hmul : 4 * α ^ s < (β / α) ^ s * α ^ s :=
        mul_lt_mul_of_pos_right hlt (pow_pos hα_pos s)
      rwa [div_pow, div_mul_cancel₀ _ (pow_pos hα_pos s).ne'] at hmul
    have h2 : β ^ s ≤ L s := by
      have hle : (β ^ s) ^ (1 / (s : ℝ)) ≤ (L s) ^ (1 / (s : ℝ)) := by
        have hr : (β ^ s) ^ (1 / (s : ℝ)) = β := by
          rw [← Real.rpow_natCast β s, ← Real.rpow_mul hβ_pos.le, mul_one_div_cancel hs_rpos.ne',
            Real.rpow_one]
        rw [hr]
        exact (hS₃ s hs_ge_S₃).le
      have hraise := Real.rpow_le_rpow (Real.rpow_nonneg (pow_nonneg hβ_pos.le s) _) hle hs_rpos.le
      rw [← Real.rpow_mul (pow_nonneg hβ_pos.le s), one_div_mul_cancel hs_rpos.ne',
        Real.rpow_one, ← Real.rpow_mul hLs_nonneg, one_div_mul_cancel hs_rpos.ne',
        Real.rpow_one] at hraise
      exact hraise
    exact lt_of_lt_of_le h1 h2
  have hA_lt_q2s : A < (q ^ 2) ^ s := hS₂ s hs_ge_S₂
  have h4δ_lt_Ls : 4 * δ ^ s < L s := by
    have hδα : δ ^ s ≤ α ^ s := pow_le_pow_left₀ hδ.le (le_max_left δ (q ^ 3)) s
    linarith
  have h4q3_lt_Ls : 4 * (q ^ 3) ^ s < L s := by
    have hqα : (q ^ 3) ^ s ≤ α ^ s := pow_le_pow_left₀ (pow_nonneg hq_pos.le 3) (le_max_right δ (q ^ 3)) s
    linarith
  obtain ⟨Z, hZ, C, _hC, h3s⟩ := hS₀ s hs_ge_S₀
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((hh_top.comp (tendsto_add_atTop_nat s)).eventually (Ioi_mem_atTop C))
  have hshrink : ∀ n ≥ N₀, ¬ Z n → h (n + s) ≤ (1 / 2) * h n := by
    intro n hn hnotZ
    have h3n := h3s n hnotZ
    have hC_lt : C < h (n + s) := hN₀ n hn
    have h2s : h (n + 2 * s) ≤ (q ^ 3) ^ s * h (n + s) := by
      have hidx : n + 2 * s = (n + s) + s := by ring
      rw [hidx]
      have hexp_qs : Real.exp (ε * (s : ℝ)) = q ^ s := by
        dsimp only [q]; rw [mul_comm]; exact Real.exp_nat_mul ε s
      calc h ((n + s) + s) ≤ A * Real.exp (ε * (s : ℝ)) * h (n + s) := hA_bound (n + s) s
        _ = A * q ^ s * h (n + s) := by rw [hexp_qs]
        _ ≤ (q ^ 2) ^ s * q ^ s * h (n + s) := by
            apply mul_le_mul_of_nonneg_right _ (hh_pos (n + s)).le
            exact mul_le_mul_of_nonneg_right hA_lt_q2s.le (pow_nonneg hq_pos.le s)
        _ = (q ^ 3) ^ s * h (n + s) := by
            rw [← pow_mul, ← pow_add]
            have h3eq : (2 : ℕ) * s + s = 3 * s := by ring
            rw [h3eq, pow_mul]
    have hstep1 : L s * h (n + s) ≤ 2 * (q ^ 3) ^ s * h (n + s) + δ ^ s * h n := by
      have hq3_ge1 : 1 ≤ (q ^ 3) ^ s := one_le_pow₀ (one_le_pow₀ hq_gt1.le)
      have h1 : 1 * h (n + s) ≤ (q ^ 3) ^ s * h (n + s) :=
        mul_le_mul_of_nonneg_right hq3_ge1 (hh_pos (n + s)).le
      have h2 : (q ^ 3) ^ s * h (n + s) + (q ^ 3) ^ s * h (n + s) = 2 * (q ^ 3) ^ s * h (n + s) := by ring
      linarith
    have hstep2 : (L s / 2) * h (n + s) ≤ (L s / 4) * h n := by
      have hhalf : 2 * (q ^ 3) ^ s < L s / 2 := by linarith
      have hmul : 2 * (q ^ 3) ^ s * h (n + s) ≤ (L s / 2) * h (n + s) :=
        mul_le_mul_of_nonneg_right hhalf.le (hh_pos (n + s)).le
      have hδ_quarter : δ ^ s < L s / 4 := by linarith
      have hmul2 : δ ^ s * h n ≤ (L s / 4) * h n :=
        mul_le_mul_of_nonneg_right hδ_quarter.le (hh_pos n).le
      linarith
    have hLs_div_pos : 0 < L s / 4 := by
      have : 0 < 4 * δ ^ s := by positivity
      linarith
    nlinarith
  let K₀ : ℝ := max 1 (A * q ^ s)
  have hK₀_ge1 : 1 ≤ K₀ := le_max_left _ _
  have hK₀_pos : 0 < K₀ := by linarith
  obtain ⟨k, hk1, hK₀_lt⟩ := exists_pow_gt K₀ 2 (by norm_num)
  obtain ⟨M_Z, hM_Z⟩ := hZ (2 * k * s)
  let p : ℕ → ℕ := fun m => DML.count (fun j => Z (N₀ + j * s)) 0 m
  have hp_bound : ∀ m ≥ M_Z, 2 * k * p m ≤ m := by
    intro m hm
    have h1 : p m ≤ DML.count Z N₀ (m * s) := by
      dsimp only [p, DML.count]
      rw [zero_add]
      refine Finset.card_le_card_of_injOn (fun j => N₀ + j * s) ?_ ?_
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hj ⊢
        refine ⟨⟨Nat.le_add_right N₀ _, ?_⟩, hj.2⟩
        have : j * s < m * s := Nat.mul_lt_mul_of_pos_right hj.1.2 hs_pos
        omega
      · intro j₁ _ j₂ _ heq
        have h1' : j₁ * s = j₂ * s := Nat.add_left_cancel heq
        exact Nat.eq_of_mul_eq_mul_right hs_pos h1'
    have h2 := hM_Z (m * s) (by nlinarith) N₀
    have h3 : 2 * k * (s * p m) ≤ m * s := by
      calc 2 * k * (s * p m)
          ≤ 2 * k * (s * DML.count Z N₀ (m * s)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
        _ = (2 * k * s) * DML.count Z N₀ (m * s) := by ring
        _ ≤ m * s := h2
    have h4 : s * (2 * k * p m) ≤ s * m := by
      calc s * (2 * k * p m) = 2 * k * (s * p m) := by ring
        _ ≤ m * s := h3
        _ = s * m := Nat.mul_comm m s
    exact Nat.le_of_mul_le_mul_left h4 hs_pos
  have hprod : ∀ m : ℕ, h (N₀ + m * s) ≤ K₀ ^ (p m) * (1 / 2 : ℝ) ^ (m - p m) * h N₀ := by
    intro m
    induction m with
    | zero => simp [p, DML.count]
    | succ m ih =>
      have hp_succ : p (m + 1) = p m + if Z (N₀ + m * s) then 1 else 0 := by
        have hcs := count_Ico_succ (P := fun j => Z (N₀ + j * s)) 0 m
        rw [zero_add] at hcs
        exact hcs
      have hple : p m ≤ m := by
        dsimp only [p, DML.count]
        calc ((Finset.Ico 0 (0 + m)).filter (fun j => Z (N₀ + j * s))).card
            ≤ (Finset.Ico 0 (0 + m)).card := Finset.card_filter_le _ _
          _ = m := by simp
      rw [hp_succ]
      by_cases hZm : Z (N₀ + m * s)
      · simp only [hZm, ↓reduceIte]
        have hstep_m : h (N₀ + (m + 1) * s) ≤ K₀ * h (N₀ + m * s) := by
          have hidx : N₀ + (m + 1) * s = (N₀ + m * s) + s := by ring
          rw [hidx]
          have hexp_qs : Real.exp (ε * (s : ℝ)) = q ^ s := by
            dsimp only [q]; rw [mul_comm]; exact Real.exp_nat_mul ε s
          calc h ((N₀ + m * s) + s) ≤ A * Real.exp (ε * (s : ℝ)) * h (N₀ + m * s) := hA_bound _ s
            _ = A * q ^ s * h (N₀ + m * s) := by rw [hexp_qs]
            _ ≤ K₀ * h (N₀ + m * s) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (hh_pos _).le
        have hsub : m + 1 - (p m + 1) = m - p m := by omega
        rw [hsub]
        calc h (N₀ + (m + 1) * s) ≤ K₀ * h (N₀ + m * s) := hstep_m
          _ ≤ K₀ * (K₀ ^ (p m) * (1 / 2 : ℝ) ^ (m - p m) * h N₀) :=
              mul_le_mul_of_nonneg_left ih hK₀_pos.le
          _ = K₀ ^ (p m + 1) * (1 / 2 : ℝ) ^ (m - p m) * h N₀ := by rw [pow_succ]; ring
      · simp only [hZm, ↓reduceIte, add_zero]
        have hstep_m : h (N₀ + (m + 1) * s) ≤ (1 / 2) * h (N₀ + m * s) := by
          have hidx : N₀ + (m + 1) * s = (N₀ + m * s) + s := by ring
          rw [hidx]
          exact hshrink (N₀ + m * s) (by omega) hZm
        have hsub : m + 1 - p m = (m - p m) + 1 := by omega
        rw [hsub]
        calc h (N₀ + (m + 1) * s) ≤ (1 / 2) * h (N₀ + m * s) := hstep_m
          _ ≤ (1 / 2) * (K₀ ^ (p m) * (1 / 2 : ℝ) ^ (m - p m) * h N₀) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = K₀ ^ (p m) * (1 / 2 : ℝ) ^ ((m - p m) + 1) * h N₀ := by rw [pow_succ]; ring
  obtain ⟨N_big, hN_big⟩ := eventually_atTop.mp (hh_top.eventually (Ioi_mem_atTop (h N₀)))
  let m := max N_big (max M_Z 1)
  have hm_MZ : M_Z ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm_big : N_big ≤ m := le_max_left _ _
  have h2k := hp_bound m hm_MZ
  have hp_div : p m ≤ m / (2 * k) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact h2k)
  have hhalf1 : k * (m / (2 * k)) ≤ m / 2 := by
    have : 2 * (k * (m / (2 * k))) ≤ m := by
      calc 2 * (k * (m / (2 * k))) = (2 * k) * (m / (2 * k)) := by ring
        _ ≤ m := Nat.mul_div_le m (2 * k)
    omega
  have hkp : k * p m ≤ m / 2 := (Nat.mul_le_mul_left k hp_div).trans hhalf1
  have hhalf2 : m / 2 ≤ m - p m := by
    have : m / (2 * k) ≤ m / 2 := Nat.div_le_div_left (by omega) (by omega)
    omega
  have hprod_le_one : K₀ ^ (p m) * (1 / 2 : ℝ) ^ (m - p m) ≤ 1 := by
    calc K₀ ^ (p m) * (1 / 2 : ℝ) ^ (m - p m)
        ≤ (2 ^ k) ^ (p m) * (1 / 2 : ℝ) ^ (m / 2) :=
          mul_le_mul (pow_le_pow_left₀ hK₀_pos.le hK₀_lt.le _)
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hhalf2)
            (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (k * p m) * (1 / 2 : ℝ) ^ (m / 2) := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ (m / 2) * (1 / 2 : ℝ) ^ (m / 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hkp) (by positivity)
      _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ (m / 2) := by rw [← mul_pow]
      _ = 1 := by norm_num
  have hle_N₀ : h (N₀ + m * s) ≤ h N₀ := by
    calc h (N₀ + m * s) ≤ K₀ ^ (p m) * (1 / 2 : ℝ) ^ (m - p m) * h N₀ := hprod m
      _ ≤ 1 * h N₀ := mul_le_mul_of_nonneg_right hprod_le_one (hh_pos N₀).le
      _ = h N₀ := one_mul _
  have hgt_N₀ : h N₀ < h (N₀ + m * s) := hN_big (N₀ + m * s) (by
    have : m ≤ m * s := Nat.le_mul_of_pos_right m hs_pos
    omega)
  linarith

private theorem fast_slow_dichotomy_exists_beta
    {h : ℕ → ℝ} {M δ lam : ℝ} {L : ℕ → ℝ}
    (hδ : 1 ≤ δ) (hδlam : δ ≤ lam) (hlam : 1 < lam)
    (hM : 0 ≤ M)
    (hh_pos : ∀ n, 0 < h n) (hh_top : Tendsto h atTop atTop)
    (hstep : ∀ n, h (n + 1) ≤ M * h n)
    (hL_nonneg : ∀ s : ℕ, 1 ≤ s → 0 ≤ L s)
    (hL : Tendsto (fun s : ℕ => (L s) ^ (1 / (s : ℝ))) atTop (nhds lam))
    (hthree : ∃ S₀ : ℕ, ∀ s ≥ S₀, ∃ Z : ℕ → Prop, DML.Sparse Z ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ¬ Z n → L s * h (n + s) ≤ h (n + 2 * s) + δ ^ s * h n + C) :
    SlowGrowth h ∨
      ∃ β : ℝ, 1 < β ∧ β < lam ∧
        ∃ s : ℕ, 0 < s ∧ ∃ r : Fin s, UnboundedFastRuns h s r.val (β ^ s) := by
  by_cases hslow : SlowGrowth h
  · exact Or.inl hslow
  · right
    unfold SlowGrowth at hslow
    push Not at hslow
    obtain ⟨ε, hε_pos, hnot_slow⟩ := hslow
    let β : ℝ := min ((1 + lam) / 2) (Real.exp (ε / 4))
    have h1 : 1 < (1 + lam) / 2 := by linarith
    have h2 : (1 + lam) / 2 < lam := by linarith
    have h3 : 1 < Real.exp (ε / 4) := Real.one_lt_exp_iff.mpr (by linarith)
    have hβ1 : 1 < β := lt_min h1 h3
    have hβlam : β < lam := lt_of_le_of_lt (min_le_left _ _) h2
    have hβ_exp : β ≤ Real.exp (ε / 4) := min_le_right _ _
    let μ : ℝ := max β (δ / β)
    have hμ_pos : 0 < μ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hμ_lt_lam : μ < lam := max_lt hβlam (by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith)
    obtain ⟨S₀, hS₀⟩ := hthree
    obtain ⟨s, hsS₀, hs1, hsL⟩ := exists_large_L hL_nonneg hL (S₀ := S₀) (μ := μ) (c := 3)
      hμ_pos hμ_lt_lam (by norm_num)
    have hs_pos : 0 < s := hs1
    set b : ℝ := β ^ s
    have hb1 : 1 < b := one_lt_pow₀ hβ1 (Nat.ne_of_gt hs_pos)
    have hb_exp : b ≤ Real.exp (ε / 4) ^ s := pow_le_pow_left₀ (by linarith) hβ_exp s
    have hL_gt : 2 * b + δ ^ s / b < L s := by
      have h1' : β ^ s ≤ μ ^ s := pow_le_pow_left₀ (by linarith) (le_max_left β (δ / β)) s
      have h2' : (δ / β) ^ s ≤ μ ^ s := pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith))
        (le_max_right β (δ / β)) s
      have h3' : δ ^ s / b = (δ / β) ^ s := by rw [div_pow]
      have h4' : 3 * μ ^ s = μ ^ s + 2 * μ ^ s := by ring
      have h5' : 0 < μ ^ s := pow_pos hμ_pos s
      linarith
    obtain ⟨Z, hZ, C, hC, h3s⟩ := hS₀ s hsS₀
    by_contra hall_fast
    push Not at hall_fast
    obtain ⟨A, hA_pos, hA_bound⟩ :=
      slowGrowth_of_bounded_fast_runs hs_pos hb1 hδ hM hε_pos hb_exp hL_gt hC
        hh_pos hh_top hstep hZ h3s (hall_fast β hβ1 hβlam s hs_pos)
    obtain ⟨n, j, hlt⟩ := hnot_slow A hA_pos
    linarith [hA_bound n j]

/-- Fast-slow dichotomy in the critical case `1 < δ = λ` (`lem:rapid`, equality case):
either `SlowGrowth h`, or there exist `1 < β < δ`, `s > 0`, and `r : Fin s`
with arbitrarily long `β^s`-fast runs. -/
theorem fast_slow_dichotomy_lam_eq
    {h : ℕ → ℝ} {M δ : ℝ} {L : ℕ → ℝ}
    (hδ : 1 < δ)
    (hM : 0 ≤ M)
    (hh_pos : ∀ n, 0 < h n) (hh_top : Tendsto h atTop atTop)
    (hstep : ∀ n, h (n + 1) ≤ M * h n)
    (hL_nonneg : ∀ s : ℕ, 1 ≤ s → 0 ≤ L s)
    (hL : Tendsto (fun s : ℕ => (L s) ^ (1 / (s : ℝ))) atTop (nhds δ))
    (hthree : ∃ S₀ : ℕ, ∀ s ≥ S₀, ∃ Z : ℕ → Prop, DML.Sparse Z ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ¬ Z n → L s * h (n + s) ≤ h (n + 2 * s) + δ ^ s * h n + C) :
    SlowGrowth h ∨
      ∃ β : ℝ, 1 < β ∧ β < δ ∧
        ∃ s : ℕ, 0 < s ∧ ∃ r : Fin s, UnboundedFastRuns h s r.val (β ^ s) :=
  fast_slow_dichotomy_exists_beta hδ.le le_rfl hδ hM hh_pos hh_top hstep hL_nonneg hL hthree

/-- Fast-slow dichotomy in the rapid case `1 ≤ δ < λ` (`lem:rapid`, pure-sequence part):
`SlowGrowth h` is impossible, so there exist `1 < β < λ`, `s > 0`, and `r : Fin s`
with arbitrarily long `β^s`-fast runs. -/
theorem fast_slow_dichotomy_lam_gt_runs
    {h : ℕ → ℝ} {M δ lam : ℝ} {L : ℕ → ℝ}
    (hδ : 1 ≤ δ) (hδlam : δ < lam)
    (hM : 0 ≤ M)
    (hh_pos : ∀ n, 0 < h n) (hh_top : Tendsto h atTop atTop)
    (hstep : ∀ n, h (n + 1) ≤ M * h n)
    (hL_nonneg : ∀ s : ℕ, 1 ≤ s → 0 ≤ L s)
    (hL : Tendsto (fun s : ℕ => (L s) ^ (1 / (s : ℝ))) atTop (nhds lam))
    (hthree : ∃ S₀ : ℕ, ∀ s ≥ S₀, ∃ Z : ℕ → Prop, DML.Sparse Z ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ¬ Z n → L s * h (n + s) ≤ h (n + 2 * s) + δ ^ s * h n + C) :
    ∃ β : ℝ, 1 < β ∧ β < lam ∧
      ∃ s : ℕ, 0 < s ∧ ∃ r : Fin s, UnboundedFastRuns h s r.val (β ^ s) := by
  have hlam : 1 < lam := lt_of_le_of_lt hδ hδlam
  rcases fast_slow_dichotomy_exists_beta hδ hδlam.le hlam hM hh_pos hh_top hstep hL_nonneg hL hthree with
    hslow | hruns
  · exact (false_of_slowGrowth_lam_gt hδ hδlam hh_pos hh_top hL_nonneg hL hthree hslow).elim
  · exact hruns

/-- Full `1 ≤ δ < λ` contradiction (`lem:rapid`, `λ > δ` case):
combining `fast_slow_dichotomy_lam_gt_runs` with the geometric fast-visits extraction
(yielding `u_i > 0` with `u (i + 1) ≤ u i / b`, `c * (δ^s)⁻¹^i ≤ u i`, and the induced
three-times recurrence for `f^s`) yields `False`. -/
theorem fast_slow_dichotomy_lam_gt
    {h : ℕ → ℝ} {M δ lam : ℝ} {L : ℕ → ℝ}
    (hδ : 1 ≤ δ) (hδlam : δ < lam)
    (hM : 0 ≤ M)
    (hh_pos : ∀ n, 0 < h n) (hh_top : Tendsto h atTop atTop)
    (hstep : ∀ n, h (n + 1) ≤ M * h n)
    (hL_nonneg : ∀ s : ℕ, 1 ≤ s → 0 ≤ L s)
    (hL : Tendsto (fun s : ℕ => (L s) ^ (1 / (s : ℝ))) atTop (nhds lam))
    (hthree : ∃ S₀ : ℕ, ∀ s ≥ S₀, ∃ Z : ℕ → Prop, DML.Sparse Z ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ¬ Z n → L s * h (n + s) ≤ h (n + 2 * s) + δ ^ s * h n + C)
    (hfast_visits :
      ∀ s : ℕ, 0 < s → ∀ r : Fin s, ∀ b : ℝ, 1 < b → b < lam ^ s →
        UnboundedFastRuns h s r.val b →
        ∃ (u : ℕ → ℝ) (L' : ℕ → ℝ),
          (∀ i, 0 < u i) ∧
          (∀ i, u (i + 1) ≤ u i / b) ∧
          (∀ k : ℕ, 1 ≤ k → 0 ≤ L' k - (δ ^ s) ^ k / b ^ k) ∧
          Tendsto (fun k : ℕ => (L' k - (δ ^ s) ^ k / b ^ k) ^ (1 / (k : ℝ)))
            atTop (nhds (lam ^ s)) ∧
          (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ i ≥ N, L' k * u i ≤ u (i - k) + (δ ^ s) ^ k * u (i + k)) ∧
          ∃ c : ℝ, 0 < c ∧ ∀ i, c * (δ ^ s)⁻¹ ^ i ≤ u i) :
    False := by
  obtain ⟨β, hβ1, hβlam, s, hs, r, hrun⟩ :=
    fast_slow_dichotomy_lam_gt_runs hδ hδlam hM hh_pos hh_top hstep hL_nonneg hL hthree
  have hb1 : 1 < β ^ s := one_lt_pow₀ hβ1 (Nat.ne_of_gt hs)
  have hb_lt : β ^ s < lam ^ s := pow_lt_pow_left₀ hβlam (by linarith) (Nat.ne_of_gt hs)
  obtain ⟨u, L', hu, hfast, hM', hL', hrec, c, hc, hlower⟩ :=
    hfast_visits s hs r (β ^ s) hb1 hb_lt hrun
  exact false_of_lam_gt_visits hs (by linarith) hδlam hb1 hc hu hfast L' hM' hL' hrec hlower

end DML.Rapid
