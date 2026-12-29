module

public import LocalBudgets

/-! Combine all chart estimates before integrating. This gives coefficient
one on the source height, regardless of the number of charts or sections. -/
@[expose] public noncomputable section
namespace DML.Specialization.Geometric
open Set Filter OAI.NumberTheory.Transcendence.Arith Emb Real

variable {K E L : Type} [Field K] [Field E] [Algebra K E] [Field L] [CharZero L]
    (g : Geometric K E L)

theorem div (x y : E) : ∀ᶠ i in g.large, g.e i (x/y) = g.e i x / g.e i y := by
  filter_upwards [g.inv y,g.mul x y⁻¹] with i he hm
  rw [div_eq_mul_inv,hm,he,div_eq_mul_inv]

theorem preserves_ne (x : E) : ∀ᶠ i in g.large, g.e i x ≠ 0 → x ≠ 0 := by
  filter_upwards [g.zero] with i h using fun hn he => hn (by rw [he,h])

variable [Algebra.IsAlgebraic ℚ L] {n : ℕ} {J : Type} [Fintype J]

theorem local_zero (u : Fin n → E) {C : ℝ} (hC : 0 ≤ C) : g.Local u 0 C := by
  unfold Local
  filter_upwards [g.zero] with i h
  rw [h]
  exact ⟨_,(budget_arch (le_refl (0 : ℝ))).mono (mul_nonneg hC (g.nonneg i)),
    fun v _ => by rw [map_zero]; exact (exp_pos _).le⟩

theorem local_projective {x : Fin n → E} {y : J → E} {C : Fin n × J → ℝ} (hx : x ≠ 0)
    (hc : ∀ k, 0 ≤ C k)
    (h : ∀ k j, x k ≠ 0 → g.Local (fun l => x l / x k) (y j / x k) (C (k,j))) :
    ∀ᶠ i in g.large, projectiveHeight (g.e i ∘ y) ≤ projectiveHeight (g.e i ∘ x) +
      (∑ k, C k) * g.w i := by
  have H (k : Fin n × J) : g.Local (fun l => x l / x k.1) (y k.2 / x k.1) (C k) := by
    by_cases hk : x k.1 = 0
    · simp only [hk,div_zero]
      exact g.local_zero _ (hc k)
    exact h _ _ hk
  unfold Local at H
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hx
  filter_upwards [eventually_all.mpr H,g.ne_zero (show x r ≠ 0 from hr),
    eventually_all.mpr (fun k => eventually_all.mpr (fun j => g.div (x j) (x k))),
    eventually_all.mpr (fun k => eventually_all.mpr (fun j => g.div (y j) (x k)))]
    with i hi hne hxx hyx
  choose b hb hm using hi
  have hB := Budget.sum (s := Finset.univ) (fun k _ => hb k)
  rw [← Finset.sum_mul] at hB
  have hf := finite_range (g.e i ∘ x)
  by_cases hy : g.e i ∘ y = 0
  · rw [hy,projectiveHeight_zero]
    exact add_nonneg (projectiveHeight_nonneg _)
      (mul_nonneg (Finset.sum_nonneg fun j _ => hc j) (g.nonneg i))
  refine (projectiveHeight_le (finite_range _) hy ((light_logs hf).add hB.light) ?_).trans ?_
  · intro v j
    obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ
      (fun l => v.abv (g.e i (x l))) ⟨r,Finset.mem_univ _⟩
    have hk' := (v.abv.pos hne).trans_le (hk r (Finset.mem_univ _))
    have hloc := hm (k,j) v (fun l => by
      rw [hxx,map_div₀]
      exact (div_le_one hk').mpr (hk _ (Finset.mem_univ l)))
    rw [hyx,map_div₀,div_le_iff₀ hk'] at hloc
    rw [exp_add,mul_comm]
    exact hloc.trans (mul_le_mul
      (exp_le_exp.mpr (Finset.single_le_sum (fun l _ => (hb l).nonneg v)
        (Finset.mem_univ (k,j)))) (v.abv_le_exp_logs hf k) hk'.le (exp_pos _).le)
  · rw [mean_add,mean_logs hf]
    exact add_le_add le_rfl hB.cost

end DML.Specialization.Geometric
