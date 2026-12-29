module
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public noncomputable section
namespace DML.Eigen
open Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false in
theorem valuation_limit {F : Type} [Field F] (v : ℕ → AddValuation F (WithTop ℝ))
    (c : ℕ → ℝ) (hc : ∀ i, 0 < c i) (T : F → ℤ)
    (ht : ∀ x : F, x ≠ 0 →
      Tendsto (fun i => c i * ((v i x).untopD 0)) atTop (𝓝 (T x : ℝ))) :
    ∃ V : AddValuation F (WithTop ℤ), ∀ x : F, x ≠ 0 → V x = ↑(T x) := by
  classical
  let u (i : ℕ) (x : F) : ℝ := (v i x).untopD 0
  have hu (i : ℕ) (x : F) (hx : x ≠ 0) : (↑(u i x) : WithTop ℝ) = v i x := by
    have hx' := (v i).ne_top_iff.mpr hx
    have he : (v i x).untopD 0 = (v i x).untop hx' :=
      WithTop.untopD_eq_iff.mpr (Or.inl (WithTop.coe_untop _ hx').symm)
    exact (congrArg (fun r : ℝ => (r : WithTop ℝ)) he).trans (WithTop.coe_untop _ hx')
  have hum (i : ℕ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
      u i (x*y) = u i x + u i y := by
    apply WithTop.coe_injective
    rw [WithTop.coe_add, hu _ _ (mul_ne_zero hx hy), hu _ _ hx, hu _ _ hy, (v i).map_mul]
  have hua (i : ℕ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x+y ≠ 0) :
      min (u i x) (u i y) ≤ u i (x+y) := by
    apply WithTop.coe_le_coe.mp
    rw [WithTop.coe_min, hu _ _ hx, hu _ _ hy, hu _ _ hxy]
    exact (v i).map_add x y
  have ht' (x : F) (hx : x ≠ 0) :
      Tendsto (fun i => c i * u i x) atTop (𝓝 (T x : ℝ)) := ht x hx
  have ht1 : T 1 = 0 := by
    have hh : Tendsto (fun i => c i * u i 1) atTop (𝓝 (0 : ℝ)) := by
      simp [u]
    have he := tendsto_nhds_unique (ht' 1 one_ne_zero) hh
    exact_mod_cast he
  have htm (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : T (x*y) = T x + T y := by
    have hh : Tendsto (fun i => c i * u i (x*y)) atTop (𝓝 ((T x : ℝ) + T y)) := by
      simpa only [hum _ _ _ hx hy, mul_add] using (ht' x hx).add (ht' y hy)
    have he := tendsto_nhds_unique (ht' (x*y) (mul_ne_zero hx hy)) hh
    exact_mod_cast he
  have hta (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x+y ≠ 0) :
      min (T x) (T y) ≤ T (x+y) := by
    have hh : ∀ᶠ i in atTop, min (c i * u i x) (c i * u i y) ≤ c i * u i (x+y) :=
      Filter.Eventually.of_forall fun i => by
        rw [← mul_min_of_nonneg _ _ (hc i).le]
        exact mul_le_mul_of_nonneg_left (hua i x y hx hy hxy) (hc i).le
    have he := le_of_tendsto_of_tendsto ((ht' x hx).min (ht' y hy)) (ht' (x+y) hxy) hh
    exact_mod_cast he
  let w (x : F) : WithTop ℤ := if x = 0 then ⊤ else ↑(T x)
  have hw0 : w 0 = ⊤ := by simp [w]
  have hw1 : w 1 = 0 := by simp [w, ht1]
  have hwa (x y : F) : min (w x) (w y) ≤ w (x+y) := by
    by_cases hx : x = 0
    · subst x; simp [w]
    by_cases hy : y = 0
    · subst y; simp [w]
    by_cases hxy : x+y = 0
    · rw [hxy, hw0]; exact le_top
    simp only [w, hx, hy, hxy, ↓reduceIte, ← WithTop.coe_min,
      WithTop.coe_le_coe]
    exact hta x y hx hy hxy
  have hwm (x y : F) : w (x*y) = w x + w y := by
    by_cases hx : x = 0
    · subst x; simp [w]
    by_cases hy : y = 0
    · subst y; simp [w]
    simp only [w, hx, hy, mul_ne_zero hx hy, ↓reduceIte, htm x y hx hy,
      WithTop.coe_add]
  refine ⟨AddValuation.of w hw0 hw1 hwa hwm, ?_⟩
  intro x hx
  change w x = ↑(T x)
  simp [w, hx]

end DML.Eigen
