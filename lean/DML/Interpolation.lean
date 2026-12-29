module

public import DML.Divided
public import DML.Returns
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Data.Nat.Choose.Basic

/-! A zero theorem for rapidly decaying normalized forward differences. -/
@[expose] public noncomputable section
namespace DML.Newton
open Filter Function IsUltrametricDist Finset
open scoped fwdDiff Topology

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]

omit [CharZero K] in
theorem small_sum {r : ℝ} (hr : 0 < r) (s : Finset ℕ) (a : ℕ → K)
    (h : ∀ j ∈ s, ‖a j‖ < r) : ‖∑ j ∈ s, a j‖ < r := by
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (norm_add_le_max _ _).trans_lt (max_lt (h _ (mem_insert_self _ _))
      (ih fun j hj => h _ (mem_insert_of_mem hj)))

omit [CharZero K] [IsUltrametricDist K] in
theorem last_big {c : ℕ → K} (hc : Tendsto c atTop (𝓝 0)) (i : ℕ) (hi : c i ≠ 0) :
    ∃ m : ℕ, 0 < ‖c m‖ ∧ ∀ j > m, ‖c j‖ < ‖c m‖ := by
  have h := Metric.tendsto_nhds.mp hc ‖c i‖ (norm_pos_iff.mpr hi)
  simp only [dist_zero_right,← Nat.cofinite_eq_atTop,eventually_cofinite,not_lt] at h
  obtain ⟨m,hm,hl⟩ := h.exists_maximal ⟨i,le_rfl⟩
  exact ⟨m,(norm_pos_iff.mpr hi).trans_le hm,fun j hj =>
    (lt_of_not_ge (fun he => hj.not_ge (hl he hj.le))).trans_le hm⟩

/-- Finite interpolation at the nodes x₀,…,xₘ gives a contradiction if
the mth coefficient strictly dominates all higher ones and is nonzero. -/
theorem zeros_force_zero (c : ℕ → K) (hc : Tendsto c atTop (𝓝 0))
    (h : ∃ᶠ n in atTop, ∑ j ∈ range (n+1), c j * falling K j n = 0) :
    ∀ i, c i = 0 := by
  intro i
  by_contra hi
  obtain ⟨m,hm,hlt⟩ := last_big hc i hi
  obtain ⟨x,hx,hzero⟩ := Nat.exists_strictMono_subsequence
    (P := fun n => ∑ j ∈ range (n+1), c j * falling K j n = 0)
    (fun N => frequently_atTop.mp h (N+1))
  let N := x m + 1
  have hmN : m ∈ range N := mem_range.mpr (Nat.lt_succ_of_le (hx.id_le m))
  have vanish (l : ℕ) (_ : 0 ≤ l) (hl : l ≤ 0+m) :
      ∑ j ∈ range N, c j * falling K j (x l) = 0 := by
    have hle : x l ≤ x m := hx.monotone (by omega)
    rw [← hzero l]
    symm
    apply sum_subset (range_mono (Nat.succ_le_succ hle))
    intro j _ hj
    have hgt : x l < j := by rw [mem_range] at hj; omega
    simp [falling,Nat.descFactorial_eq_zero_iff_lt.mpr hgt]
  have he := dd_zero (x := x) (fun n => ∑ j ∈ range N, c j * falling K j n) m 0 vanish
  rw [dd_sum,← add_sum_erase _ _ hmN,(dd_falling K hx m m 0).2.1 rfl,mul_one] at he
  have hsmall : ‖∑ j ∈ (range N).erase m, c j * dd x (falling K j) m 0‖ < ‖c m‖ := by
    apply small_sum hm
    intro j hj
    rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with h | h
    · rwa [(dd_falling K hx j m 0).1 h,mul_zero,norm_zero]
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (dd_falling K hx j m 0).2.2).trans_lt
        (hlt j h)
  rw [eq_neg_of_add_eq_zero_right he,norm_neg] at hsmall
  exact lt_irrefl _ hsmall

def coeff (u : ℕ → K) (j : ℕ) : K := (Δ_[1]^[j] u) 0 / (j.factorial : K)

omit [IsUltrametricDist K] in
theorem expand (u : ℕ → K) (n : ℕ) :
    ∑ j ∈ range (n+1), coeff u j * falling K j n = u n := by
  have hf := shift_eq_sum_fwdDiff_iter 1 u n 0
  simp only [smul_eq_mul, nsmul_eq_mul, mul_one, zero_add] at hf
  conv_rhs => rw [hf]
  apply sum_congr rfl
  intro j _
  rw [coeff,falling,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,
    ← mul_assoc,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),mul_comm]

theorem finite_or_zero (u : ℕ → K) (hc : Tendsto (coeff u) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, u n ≠ 0) ∨ ∀ n, u n = 0 := by
  by_cases h : ∃ᶠ n in atTop, u n = 0
  · have hz := zeros_force_zero _ hc (h.mono fun n hn => (expand u n).trans hn)
    exact Or.inr fun n => by rw [← expand u n]; simp [hz]
  · exact Or.inl (not_frequently.mp h)

/-- A family of equations of the target. Even with infinitely many
equations, one non-identically vanishing equation is sufficient. -/
theorem simultaneous {ι : Type*} (u : ι → ℕ → K)
    (hc : ∀ i, Tendsto (coeff (u i)) atTop (𝓝 0)) :
    PeriodicTail (fun n => ∀ i, u i n = 0) := by
  by_cases h : ∀ i n, u i n = 0
  · exact ⟨1,Nat.zero_lt_one,Eventually.of_forall fun _ =>
      iff_of_true (fun i => h i _) (fun i => h i _)⟩
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact PeriodicTail.of_eventually_not (((finite_or_zero _ (hc i)).resolve_right hi).mono
    fun n hn hall => hn (hall i))

end DML.Newton
