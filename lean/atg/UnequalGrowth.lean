import DML.Returns
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Prod

noncomputable section
namespace DML.Height
open Filter Function

variable {I : Type} (l : Filter I) [l.NeBot]
    (h₁ h₂ : ℕ → I → ℝ)
    {a b C D M E : ℝ} (hb : 1 ≤ b) (hab : b < a)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hstep₁ : ∀ n, ∀ᶠ i in l, a*h₁ n i ≤ h₁ (n+1) i + C)
    (hstep₂ : ∀ n, ∀ᶠ i in l, h₂ (n+1) i ≤ b*h₂ n i + D)
    (hescape : ∀ R : ℝ, ∃ n, ∃ᶠ i in l, R < h₁ n i)
    (hbound : ∀ n, ∃ R : ℝ, ∀ᶠ i in l, h₂ n i ≤ R)

include hb hab hC hD hM hE hstep₁ hstep₂ hescape hbound

omit [l.NeBot] hD in
theorem unequal_growth_avoid (P : ℕ → Prop)
    (hcompare : ∀ n, P n → ∀ᶠ i in l, h₁ n i ≤ M*h₂ n i + E) :
    ∀ᶠ n in atTop, ¬ P n := by
  have ha : 1 < a := hb.trans_lt hab
  let c := C/(a-1)
  have hc : 0 ≤ c := div_nonneg hC (by linarith)
  have hca : a*c = c+C := by
    dsimp [c]
    field_simp [show a - 1 ≠ 0 by linarith]
    ring
  obtain ⟨n₀,h₀⟩ := hescape (c+1)
  let β := (a+b)/2
  have hβ : 1 < β := by dsimp [β]; linarith
  have hβa : β < a := by dsimp [β]; linarith
  have hbβ : b < β := by dsimp [β]; linarith
  have hβp : 0 < β := zero_lt_one.trans hβ
  obtain ⟨R,hR⟩ := hbound n₀
  let T := max 1 (max R (D/(β-b)))
  have hT : 1 ≤ T := le_max_left _ _
  have hTR : R ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTD : D ≤ (β-b)*T := by
    have hh : D/(β-b) ≤ T := (le_max_right _ _).trans (le_max_right _ _)
    exact ((div_le_iff₀ (sub_pos.mpr hbβ)).mp hh).trans_eq (mul_comm _ _)
  have hlo (k : ℕ) : ∃ᶠ i in l, c+a^k ≤ h₁ (n₀+k) i := by
    induction k with
    | zero => simpa only [Nat.add_zero,pow_zero] using h₀.mono (fun _ h => h.le)
    | succ k ih =>
      apply (ih.and_eventually (hstep₁ (n₀+k))).mono
      intro i ⟨hi,hstep⟩
      have hh := mul_le_mul_of_nonneg_left hi (zero_lt_one.trans ha).le
      rw [pow_succ,mul_add,hca] at *
      rw [show n₀+k.succ = n₀+k+1 by omega]
      linarith
  have hup (k : ℕ) : ∀ᶠ i in l, h₂ (n₀+k) i ≤ T*β^k := by
    induction k with
    | zero =>
      filter_upwards [hR] with i hi
      simpa only [Nat.add_zero,pow_zero,mul_one] using hi.trans hTR
    | succ k ih =>
      filter_upwards [ih,hstep₂ (n₀+k)] with i hi hstep
      have hh := mul_le_mul_of_nonneg_left hi (zero_le_one.trans hb)
      have hβk : 1 ≤ β^k := one_le_pow₀ hβ.le
      have hd' : D ≤ (β-b)*T*β^k := hTD.trans
        (le_mul_of_one_le_right (mul_nonneg (sub_nonneg.mpr hbβ.le) (zero_le_one.trans hT)) hβk)
      rw [pow_succ,show n₀+k.succ = n₀+k+1 by omega]
      nlinarith
  have hratio : 1 < a/β := (one_lt_div₀ hβp).mpr hβa
  have ht := tendsto_pow_atTop_atTop_of_one_lt hratio
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop (M*T+E)))
  refine eventually_atTop.mpr ⟨n₀+N,fun n hn hP => ?_⟩
  let k := n-n₀
  have hk : N ≤ k := by dsimp [k]; omega
  have hnk : n₀+k=n := by dsimp [k]; omega
  obtain ⟨i,hi,hup',hc'⟩ := ((hlo k).and_eventually
    ((hup k).and (hcompare n hP))).exists
  rw [hnk] at hi hup'
  have hβk := one_le_pow₀ hβ.le (n := k)
  have he : E ≤ E*β^k := le_mul_of_one_le_right hE hβk
  have hmul := mul_le_mul_of_nonneg_left hup' hM
  have hineq : a^k ≤ (M*T+E)*β^k := by nlinarith
  have hdiv := (div_le_iff₀ (pow_pos hβp k)).mpr hineq
  rw [← div_pow] at hdiv
  exact (hN k hk).not_ge hdiv

end DML.Height
