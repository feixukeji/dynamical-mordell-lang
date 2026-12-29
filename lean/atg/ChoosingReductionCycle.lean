import ReductionCycleHeight
import CurveHeightRatio
import OAI.NumberTheory.Vojta.Geometry.HeightAndFiniteness
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# §18.2: Counting collisions and choosing a reduction cycle (`lem:goodplace`)

Formalizes §18.2 (`main.tex` lines 3870–3934):
1. **Bad-reduction cost bounds** (`bad_reduction_local_valuation_cost`,
   `bad_reduction_single_step_cost`, `bad_reduction_total_cost`):
   At each step `j`, the total weight of good primes/places where `x_j` reduces into the closed
   exceptional locus `E` is `≤ c * (1 + h j)` uniformly in `j`. Summing via `eq:sumheight` from
   `ReductionCycleHeight` bounds the cumulative cost over all earlier steps by `c * M * h n + O(1)`.
2. **Theorem B (`eq:B`), Möbius height comparison, and Genus-0 counting**:
   - `theorem_B_openHeightBound`: Direct extraction from the verified
     `OAI.NumberTheory.Vojta.Geometry.openHeightBound`.
   - `mobius_local_height_bounds` & `mobius_height_comparison`: Exact projective height comparison
     `|h_mobius(x) - h(x)| ≤ C_M` for a PGL₂ cross-ratio coordinate sending three distinct points
     to `0, 1, ∞`.
   - `riemann_hurwitz_three_fiber_lower` & `genus0_geometric_count`: Riemann–Hurwitz on a general
     complete intersection curve of genus `g_Z` gives at least `deg(u) + 2 - 2 g_Z` distinct
     preimages of three values, yielding `c_C * h_n - O(1)` with `c_C = 1 / (8 * deg_H C)`.
   - `eq_count_of_three_point_height`: Unified `eq:count` bound covering Genus 0 (both number-field
     `eq:B` and geometric Riemann–Hurwitz) and Genus 1 (`eq:B` after halving & degree-2 quotient)
     with `c_C = 1 / (8 * deg_H C)`.
3. **Genus-1 counting** (`genus1_coset_pigeonhole`, `genus1_infinite_coset_subseq`,
   `genus1_halving_branch_collision`, `genus1_height_ratio`, `genus1_eqB_count`):
   Infinite subsequence in one coset modulo `2 E_0(K)`, halving `y_n = Q + [2] v_n`, degree-2
   quotient `q : E_0 → ℙ¹` (reduction of `q(v_n)` to any of the 4 branch values implies `ȳ_n = Q̄`),
   height ratio `h(q(v_n)) / h_n → 1 / (2 * deg_H C)` via degrees 2 and 4, and `eq:count` with
   `c_C = 1 / (8 * deg_H C)`.
4. **Weighted pigeonhole, segment repetition, and main theorem** (`weighted_pigeonhole_collision`,
   `reduction_cycle_of_segment_collision`, `lem_goodplace_main`,
   `lem_goodplace_bounded_height_specialize`):
   Choosing `b * c_C > c * M` yields a good prime/place avoiding `E` for all `0 ≤ j < n` with a
   collision `x̄_m = x̄_n` (`m < n`, in the prescribed open), and repeating the verified segment
   produces a periodic reduction cycle of period `p = n - m > 0`.
-/

namespace DML.ChoosingReductionCycle

open Finset Filter Topology

/-! ### Section 1: Bad-reduction cost bounds (`main.tex` lines 3880–3888) -/

/-- Local valuation inequality at a single good prime/place (`main.tex` lines 3882–3886):
if a point with local height contribution `lam` reduces into `{F = 0}` of degree `d` at `v`,
giving `δ ≤ valFc - d * minCoord` and `valFc - d * minCoord ≤ d * lam + B_v`, then
`δ ≤ d * lam + B_v`. -/
theorem bad_reduction_local_valuation_cost {d : ℕ}
    {δ lam valFc minCoord B_v : ℝ}
    (hred : δ ≤ valFc - (d : ℝ) * minCoord)
    (hFbound : valFc - (d : ℝ) * minCoord ≤ (d : ℝ) * lam + B_v) :
    δ ≤ (d : ℝ) * lam + B_v :=
  le_trans hred hFbound

/-- Global single-step bad-reduction cost bound (`main.tex` lines 3880–3888):
the total weight of good primes/places where `x_j` reduces into the closed exceptional set `E` is
at most `c * (1 + h j)` uniformly in `j`, with `0 ≤ c`. -/
theorem bad_reduction_single_step_cost {V : Type*} [DecidableEq V]
    (allGoodPlaces : Finset V) (badPlaces : ℕ → Finset V)
    (hsub : ∀ j, badPlaces j ⊆ allGoodPlaces)
    (weight coeffErr : V → ℝ) (localCost : ℕ → V → ℝ)
    (h : ℕ → ℝ) (hh : ∀ j, 1 ≤ h j) {c₀ C_arch : ℝ}
    (hcost_nn : ∀ j, ∀ v ∈ allGoodPlaces, 0 ≤ localCost j v)
    (hlocal : ∀ j, ∀ v ∈ badPlaces j, weight v ≤ c₀ * localCost j v + coeffErr v)
    (hheight : ∀ j, ∑ v ∈ allGoodPlaces, localCost j v ≤ h j + C_arch)
    (hc₀ : 0 ≤ c₀) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ j : ℕ,
      ∑ v ∈ badPlaces j, weight v ≤ c * (1 + h j) := by
  classical
  let C_err : ℝ := ∑ v ∈ allGoodPlaces, max (coeffErr v) 0
  let c : ℝ := max c₀ (max C_err 0) + c₀ * max C_arch 0
  have hmax_nn : 0 ≤ max c₀ (max C_err 0) := le_trans hc₀ (le_max_left _ _)
  have hc_nn : 0 ≤ c := add_nonneg hmax_nn (mul_nonneg hc₀ (le_max_right _ _))
  refine ⟨c, hc_nn, fun j => ?_⟩
  have hsum_err : ∑ v ∈ badPlaces j, coeffErr v ≤ C_err := by
    calc ∑ v ∈ badPlaces j, coeffErr v
        ≤ ∑ v ∈ badPlaces j, max (coeffErr v) 0 := Finset.sum_le_sum (fun v _ => le_max_left _ _)
      _ ≤ ∑ v ∈ allGoodPlaces, max (coeffErr v) 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (hsub j) (fun _ _ _ => le_max_right _ _)
  have h1 : ∑ v ∈ badPlaces j, weight v ≤
      c₀ * (∑ v ∈ badPlaces j, localCost j v) + ∑ v ∈ badPlaces j, coeffErr v := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (hlocal j)
  have h2 : ∑ v ∈ badPlaces j, localCost j v ≤ ∑ v ∈ allGoodPlaces, localCost j v :=
    Finset.sum_le_sum_of_subset_of_nonneg (hsub j) (fun v hv _ => hcost_nn j v hv)
  have h3 : ∑ v ∈ badPlaces j, localCost j v ≤ h j + C_arch := le_trans h2 (hheight j)
  have h4 : c₀ * (∑ v ∈ badPlaces j, localCost j v) ≤ c₀ * (h j + max C_arch 0) :=
    mul_le_mul_of_nonneg_left (by linarith [le_max_left C_arch 0]) hc₀
  have h5 : c₀ * (h j + max C_arch 0) = c₀ * h j + c₀ * max C_arch 0 := by ring
  have hc0_le : c₀ ≤ max c₀ (max C_err 0) := le_max_left _ _
  have hCerr_le : C_err ≤ max c₀ (max C_err 0) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h9 : max c₀ (max C_err 0) ≤ max c₀ (max C_err 0) * h j :=
    le_mul_of_one_le_right hmax_nn (hh j)
  have h10 : 0 ≤ c₀ * max C_arch 0 * h j :=
    mul_nonneg (mul_nonneg hc₀ (le_max_right _ _)) (le_trans zero_le_one (hh j))
  have h10' : c₀ * h j ≤ max c₀ (max C_err 0) * h j :=
    mul_le_mul_of_nonneg_right hc0_le (le_trans zero_le_one (hh j))
  have h11 : c * (1 + h j) = max c₀ (max C_err 0) + c₀ * max C_arch 0 +
      max c₀ (max C_err 0) * h j + c₀ * max C_arch 0 * h j := by
    dsimp only [c]; ring
  linarith only [h1, h4, h5, hsum_err, hCerr_le, h9, h10, h10', h11]

/-- Cumulative bad-reduction cost over all earlier steps `0 ≤ j < n` (`main.tex` line 3888):
combining `bad_reduction_single_step_cost` (`≤ c * (1 + h j)`) with `eq:sumheight`
(`∀ n ≥ N₁, ∑ j ∈ Finset.range n, (1 + h j) ≤ M * h n` from `ReductionCycleHeight`) yields:
1. `∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v ≤ c * M * h n` for all `n ≥ N₁`, and
2. `∃ C_bad ≥ 0, ∀ n, ∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v ≤ c * M * h n + C_bad`. -/
theorem bad_reduction_total_cost {V : Type*} [DecidableEq V]
    (badPlaces : ℕ → Finset V) (weight : V → ℝ) (h : ℕ → ℝ)
    {c M : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M) (hh : ∀ j, 0 ≤ h j) {N₁ : ℕ}
    (hstep : ∀ j : ℕ, ∑ v ∈ badPlaces j, weight v ≤ c * (1 + h j))
    (hsum : ∀ n ≥ N₁, ∑ j ∈ Finset.range n, (1 + h j) ≤ M * h n) :
    (∀ n ≥ N₁, ∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v ≤ c * M * h n) ∧
    (∃ C_bad : ℝ, 0 ≤ C_bad ∧ ∀ n : ℕ,
      ∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v ≤ c * M * h n + C_bad) := by
  have hprod_nn : ∀ n : ℕ, 0 ≤ c * M * h n := fun n =>
    mul_nonneg (mul_nonneg hc hM) (hh n)
  have hmain : ∀ n ≥ N₁,
      ∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v ≤ c * M * h n := by
    intro n hn
    calc ∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v
        ≤ ∑ j ∈ Finset.range n, c * (1 + h j) := Finset.sum_le_sum (fun j _ => hstep j)
      _ = c * ∑ j ∈ Finset.range n, (1 + h j) := by rw [← Finset.mul_sum]
      _ ≤ c * (M * h n) := mul_le_mul_of_nonneg_left (hsum n hn) hc
      _ = c * M * h n := by ring
  let C_bad : ℝ := ∑ j ∈ Finset.range N₁, max (c * (1 + h j)) 0
  have hCbad_nn : 0 ≤ C_bad := Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  refine ⟨hmain, C_bad, hCbad_nn, fun n => ?_⟩
  by_cases hn : N₁ ≤ n
  · linarith [hmain n hn]
  · have hn_lt : n < N₁ := Nat.lt_of_not_ge hn
    have hsub_n : Finset.range n ⊆ Finset.range N₁ := Finset.range_mono (le_of_lt hn_lt)
    have hle : ∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v ≤ C_bad := by
      calc ∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v
          ≤ ∑ j ∈ Finset.range n, max (c * (1 + h j)) 0 :=
            Finset.sum_le_sum (fun j _ => le_trans (hstep j) (le_max_left _ _))
        _ ≤ ∑ j ∈ Finset.range N₁, max (c * (1 + h j)) 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_n (fun _ _ _ => le_max_right _ _)
    linarith [hprod_nn n]

/-! ### Section 2: Theorem B (`eq:B`), Möbius height comparison, and Genus-0 counting -/

/-- **Theorem B (`eq:B`) from `OAI.NumberTheory.Vojta.Geometry.openHeightBound`**
(`main.tex` line 3783 & lines 3901, 3918):
On any smooth projective geometrically integral variety `X → Sp K` of dimension `> 0` over a
number field `K`, for any closed proper subset `D ⊊ X` of log general type (`GeomLogGeneral π D`),
ample line bundle `H : X.Line`, reduction model `M : ReductionModel π`, degree bound `r ≥ 1`,
and slope `0 < c < tau π D H` (e.g., any `0 < c < 1` on `ℙ¹ \ {0, 1, ∞}`), there exists a constant
`C : ℝ` such that every algebraic point `x` of degree `≤ r` outside `exceptional π D` satisfies:
`c * h_H x ≤ logDiscr x.field + M.count D x.desc + C`. -/
theorem theorem_B_openHeightBound :
    OAI.NumberTheory.Vojta.Geometry.AlgebraicPoint.HeightBoundOnOpen :=
  OAI.NumberTheory.Vojta.Geometry.openHeightBound

/-- Elementary local height comparison for a `PGL₂` Möbius coordinate change
`[x₀ : x₁] ↦ [a x₀ + b x₁ : c x₀ + d x₁]` at a single place with absolute value `abv`:
writing `M := max (max (abv a) (abv b)) (max (abv c) (abv d))`,
`0 < M`,
`max (abv (a * x₀ + b * x₁)) (abv (c * x₀ + d * x₁)) ≤ (2 * M) * max (abv x₀) (abv x₁)`, and
`(abv (a * d - b * c) / (2 * M)) * max (abv x₀) (abv x₁) ≤ max (abv (a * x₀ + b * x₁)) (abv (c * x₀ + d * x₁))`. -/
theorem mobius_local_height_bounds {F : Type*} [Field F]
    (abv : F → ℝ) (habv_nonneg : ∀ x, 0 ≤ abv x)
    (habv_add : ∀ x y, abv (x + y) ≤ abv x + abv y)
    (habv_neg : ∀ x, abv (-x) = abv x)
    (habv_mul : ∀ x y, abv (x * y) = abv x * abv y)
    (a b c d x₀ x₁ : F)
    (hdet : abv (a * d - b * c) ≠ 0) :
    let M := max (max (abv a) (abv b)) (max (abv c) (abv d))
    0 < M ∧
    max (abv (a * x₀ + b * x₁)) (abv (c * x₀ + d * x₁)) ≤ (2 * M) * max (abv x₀) (abv x₁) ∧
    (abv (a * d - b * c) / (2 * M)) * max (abv x₀) (abv x₁) ≤
      max (abv (a * x₀ + b * x₁)) (abv (c * x₀ + d * x₁)) := by
  have habv_sub : ∀ x y, abv (x - y) ≤ abv x + abv y := fun x y => by
    rw [sub_eq_add_neg]
    exact le_trans (habv_add x (-y)) (by rw [habv_neg])
  set M := max (max (abv a) (abv b)) (max (abv c) (abv d))
  have hMa : abv a ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMb : abv b ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hMc : abv c ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMd : abv d ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM_nn : 0 ≤ M := le_trans (habv_nonneg a) hMa
  have hdet_pos : 0 < abv (a * d - b * c) := lt_of_le_of_ne (habv_nonneg _) (Ne.symm hdet)
  have hM_pos : 0 < M := by
    by_contra hle
    push Not at hle
    have hM0 : M = 0 := le_antisymm hle hM_nn
    have ha0 : abv a = 0 := le_antisymm (hM0 ▸ hMa) (habv_nonneg a)
    have hb0 : abv b = 0 := le_antisymm (hM0 ▸ hMb) (habv_nonneg b)
    have hc0 : abv c = 0 := le_antisymm (hM0 ▸ hMc) (habv_nonneg c)
    have hd0 : abv d = 0 := le_antisymm (hM0 ▸ hMd) (habv_nonneg d)
    have h1 : abv (a * d - b * c) ≤ 0 := by
      rw [sub_eq_add_neg]
      have hadd := habv_add (a * d) (-(b * c))
      rw [habv_neg, habv_mul, habv_mul, ha0, hb0, hc0, hd0] at hadd
      linarith
    exact hdet (le_antisymm h1 (habv_nonneg _))
  set X := max (abv x₀) (abv x₁)
  set U := abv (a * x₀ + b * x₁)
  set W := abv (c * x₀ + d * x₁)
  have hx₀_le : abv x₀ ≤ X := le_max_left _ _
  have hx₁_le : abv x₁ ≤ X := le_max_right _ _
  have hU_le : U ≤ 2 * M * X := by
    calc U ≤ abv (a * x₀) + abv (b * x₁) := habv_add _ _
      _ = abv a * abv x₀ + abv b * abv x₁ := by rw [habv_mul, habv_mul]
      _ ≤ M * X + M * X := add_le_add
            (mul_le_mul hMa hx₀_le (habv_nonneg _) hM_nn)
            (mul_le_mul hMb hx₁_le (habv_nonneg _) hM_nn)
      _ = 2 * M * X := by ring
  have hW_le : W ≤ 2 * M * X := by
    calc W ≤ abv (c * x₀) + abv (d * x₁) := habv_add _ _
      _ = abv c * abv x₀ + abv d * abv x₁ := by rw [habv_mul, habv_mul]
      _ ≤ M * X + M * X := add_le_add
            (mul_le_mul hMc hx₀_le (habv_nonneg _) hM_nn)
            (mul_le_mul hMd hx₁_le (habv_nonneg _) hM_nn)
      _ = 2 * M * X := by ring
  have hupper : max U W ≤ 2 * M * X := max_le hU_le hW_le
  have hU_nn : 0 ≤ U := habv_nonneg _
  have hW_nn : 0 ≤ W := habv_nonneg _
  have hlower_x₀ : abv (a * d - b * c) * abv x₀ ≤ 2 * M * max U W := by
    have hid : (a * d - b * c) * x₀ = d * (a * x₀ + b * x₁) - b * (c * x₀ + d * x₁) := by ring
    calc abv (a * d - b * c) * abv x₀
        = abv ((a * d - b * c) * x₀) := (habv_mul _ _).symm
      _ = abv (d * (a * x₀ + b * x₁) - b * (c * x₀ + d * x₁)) := by rw [hid]
      _ ≤ abv (d * (a * x₀ + b * x₁)) + abv (b * (c * x₀ + d * x₁)) := habv_sub _ _
      _ = abv d * U + abv b * W := by rw [habv_mul, habv_mul]
      _ ≤ M * max U W + M * max U W := add_le_add
            (mul_le_mul hMd (le_max_left _ _) hU_nn hM_nn)
            (mul_le_mul hMb (le_max_right _ _) hW_nn hM_nn)
      _ = 2 * M * max U W := by ring
  have hlower_x₁ : abv (a * d - b * c) * abv x₁ ≤ 2 * M * max U W := by
    have hid : (a * d - b * c) * x₁ = (-c) * (a * x₀ + b * x₁) + a * (c * x₀ + d * x₁) := by ring
    calc abv (a * d - b * c) * abv x₁
        = abv ((a * d - b * c) * x₁) := (habv_mul _ _).symm
      _ = abv ((-c) * (a * x₀ + b * x₁) + a * (c * x₀ + d * x₁)) := by rw [hid]
      _ ≤ abv ((-c) * (a * x₀ + b * x₁)) + abv (a * (c * x₀ + d * x₁)) := habv_add _ _
      _ = abv (-c) * U + abv a * W := by rw [habv_mul, habv_mul]
      _ = abv c * U + abv a * W := by rw [habv_neg]
      _ ≤ M * max U W + M * max U W := add_le_add
            (mul_le_mul hMc (le_max_left _ _) hU_nn hM_nn)
            (mul_le_mul hMa (le_max_right _ _) hW_nn hM_nn)
      _ = 2 * M * max U W := by ring
  have hlower : (abv (a * d - b * c) / (2 * M)) * X ≤ max U W := by
    have h2M : 0 < 2 * M := by linarith
    have hX_le : abv (a * d - b * c) * X ≤ 2 * M * max U W := by
      dsimp only [X]
      rcases le_total (abv x₀) (abv x₁) with h | h
      · rw [max_eq_right h]; exact hlower_x₁
      · rw [max_eq_left h]; exact hlower_x₀
    rw [div_mul_eq_mul_div, div_le_iff₀ h2M]
    linarith
  exact ⟨hM_pos, hupper, hlower⟩

/-- Global logarithmic projective height comparison under a `PGL₂` coordinate change
(`main.tex` line 3900):
if the projective heights `h_raw` and `h_mob` are sums over places `i ∈ S` with weights `w i ≥ 0`
satisfying the product formula `∑ i ∈ S, w i * Real.log (abv i (a i * d i - b i * c i)) = 0`
(for nonvanishing normalized coordinates `0 < max (abv i (x₀ i)) (abv i (x₁ i))`), then
`|h_mob x - h_raw x| ≤ C_M` uniformly in `x`. -/
theorem mobius_height_comparison {V F : Type*} [Field F] (S : Finset V)
    (w : V → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (abv : V → F → ℝ)
    (habv_nonneg : ∀ i x, 0 ≤ abv i x)
    (habv_add : ∀ i x y, abv i (x + y) ≤ abv i x + abv i y)
    (habv_neg : ∀ i x, abv i (-x) = abv i x)
    (habv_mul : ∀ i x y, abv i (x * y) = abv i x * abv i y)
    (a b c d : V → F) (x₀ x₁ : V → F)
    (hdet : ∀ i ∈ S, abv i (a i * d i - b i * c i) ≠ 0)
    (hx_pos : ∀ i ∈ S, 0 < max (abv i (x₀ i)) (abv i (x₁ i)))
    (hprod : ∑ i ∈ S, w i * Real.log (abv i (a i * d i - b i * c i)) = 0) :
    let M : V → ℝ := fun i => max (max (abv i (a i)) (abv i (b i))) (max (abv i (c i)) (abv i (d i)))
    let D_v : V → ℝ := fun i => abv i (a i * d i - b i * c i)
    let C_M : ℝ := Real.log 2 * (∑ i ∈ S, w i) + ∑ i ∈ S, w i * (|Real.log (M i)| + |Real.log (D_v i)|)
    0 ≤ C_M ∧
    |(∑ i ∈ S, w i * Real.log (max (abv i (a i * x₀ i + b i * x₁ i)) (abv i (c i * x₀ i + d i * x₁ i)))) -
      (∑ i ∈ S, w i * Real.log (max (abv i (x₀ i)) (abv i (x₁ i))))| ≤ C_M := by
  set M : V → ℝ := fun i => max (max (abv i (a i)) (abv i (b i))) (max (abv i (c i)) (abv i (d i)))
  set D_v : V → ℝ := fun i => abv i (a i * d i - b i * c i)
  set C_M : ℝ := Real.log 2 * (∑ i ∈ S, w i) + ∑ i ∈ S, w i * (|Real.log (M i)| + |Real.log (D_v i)|)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_nn : 0 ≤ C_M := add_nonneg
    (mul_nonneg hlog2_pos.le (Finset.sum_nonneg hw))
    (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  refine ⟨hC_nn, ?_⟩
  set h_mob : ℝ := ∑ i ∈ S, w i * Real.log (max (abv i (a i * x₀ i + b i * x₁ i)) (abv i (c i * x₀ i + d i * x₁ i)))
  set h_raw : ℝ := ∑ i ∈ S, w i * Real.log (max (abv i (x₀ i)) (abv i (x₁ i)))
  have hterm : ∀ i ∈ S,
      |(w i * Real.log (max (abv i (a i * x₀ i + b i * x₁ i)) (abv i (c i * x₀ i + d i * x₁ i))) -
        w i * Real.log (max (abv i (x₀ i)) (abv i (x₁ i)))) -
        w i * Real.log (D_v i)| ≤
      w i * Real.log 2 + w i * (|Real.log (M i)| + |Real.log (D_v i)|) := by
    intro i hi
    obtain ⟨hM_pos, hup, hlo⟩ := mobius_local_height_bounds (abv i) (habv_nonneg i)
      (habv_add i) (habv_neg i) (habv_mul i) (a i) (b i) (c i) (d i) (x₀ i) (x₁ i) (hdet i hi)
    set X := max (abv i (x₀ i)) (abv i (x₁ i))
    set Y := max (abv i (a i * x₀ i + b i * x₁ i)) (abv i (c i * x₀ i + d i * x₁ i))
    set D := D_v i
    have hD_pos : 0 < D := lt_of_le_of_ne (habv_nonneg i _) (Ne.symm (hdet i hi))
    have hX_pos : 0 < X := hx_pos i hi
    have h2M_pos : 0 < 2 * M i := by positivity
    have hY_pos : 0 < Y := lt_of_lt_of_le (mul_pos (div_pos hD_pos h2M_pos) hX_pos) hlo
    have hup' : Y ≤ (2 * M i) * X := hup
    have hlog_up : Real.log Y - Real.log X ≤ Real.log 2 + Real.log (M i) := by
      have hlog := Real.log_le_log hY_pos hup'
      rw [Real.log_mul h2M_pos.ne' hX_pos.ne', Real.log_mul (by norm_num) hM_pos.ne'] at hlog
      linarith
    have hlog_lo : -(Real.log 2 + Real.log (M i)) ≤ Real.log Y - Real.log X - Real.log D := by
      have hlog := Real.log_le_log (mul_pos (div_pos hD_pos h2M_pos) hX_pos) hlo
      rw [Real.log_mul (div_ne_zero hD_pos.ne' h2M_pos.ne') hX_pos.ne',
          Real.log_div hD_pos.ne' h2M_pos.ne',
          Real.log_mul (by norm_num) hM_pos.ne'] at hlog
      change Real.log D - (Real.log 2 + Real.log (M i)) + Real.log X ≤ Real.log Y at hlog
      linarith [hlog]
    have habs_log : |Real.log Y - Real.log X - Real.log D| ≤
        Real.log 2 + (|Real.log (M i)| + |Real.log D|) := by
      rw [abs_le]
      constructor
      · have h1 : -(Real.log 2 + (|Real.log (M i)| + |Real.log D|)) ≤
            -(Real.log 2 + Real.log (M i)) :=
          calc -(Real.log 2 + (|Real.log (M i)| + |Real.log D|))
              = -(Real.log 2 + Real.log (M i)) + ((Real.log (M i) - |Real.log (M i)|) - |Real.log D|) := by ring
            _ ≤ -(Real.log 2 + Real.log (M i)) + (0 - 0) :=
                add_le_add le_rfl (sub_le_sub (sub_nonpos.mpr (le_abs_self _)) (abs_nonneg _))
            _ = -(Real.log 2 + Real.log (M i)) := by ring
        exact le_trans h1 hlog_lo
      · have h1 : Real.log Y - Real.log X - Real.log D ≤
            Real.log 2 + Real.log (M i) - Real.log D := by
          rw [le_sub_iff_add_le, sub_add_cancel, sub_le_iff_le_add]
          exact sub_le_iff_le_add.mp hlog_up
        have h2 : Real.log 2 + Real.log (M i) - Real.log D ≤
            Real.log 2 + (|Real.log (M i)| + |Real.log D|) :=
          calc Real.log 2 + Real.log (M i) - Real.log D
              = Real.log 2 + Real.log (M i) + -Real.log D := by ring
            _ ≤ Real.log 2 + |Real.log (M i)| + |Real.log D| :=
                add_le_add (add_le_add le_rfl (le_abs_self _)) (neg_le_abs _)
            _ = Real.log 2 + (|Real.log (M i)| + |Real.log D|) := by ring
        exact le_trans h1 h2
    have hfac : (w i * Real.log Y - w i * Real.log X) - w i * Real.log D =
        w i * (Real.log Y - Real.log X - Real.log D) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (hw i hi)]
    calc w i * |Real.log Y - Real.log X - Real.log D|
        ≤ w i * (Real.log 2 + (|Real.log (M i)| + |Real.log D|)) :=
          mul_le_mul_of_nonneg_left habs_log (hw i hi)
      _ = w i * Real.log 2 + w i * (|Real.log (M i)| + |Real.log D|) := by ring
  have hdiff_eq : (h_mob - h_raw) =
      ∑ i ∈ S, ((w i * Real.log (max (abv i (a i * x₀ i + b i * x₁ i)) (abv i (c i * x₀ i + d i * x₁ i))) -
        w i * Real.log (max (abv i (x₀ i)) (abv i (x₁ i)))) -
        w i * Real.log (D_v i)) := by
    rw [Finset.sum_sub_distrib, hprod, sub_zero, Finset.sum_sub_distrib]
  rw [hdiff_eq]
  calc |∑ i ∈ S, ((w i * Real.log (max (abv i (a i * x₀ i + b i * x₁ i)) (abv i (c i * x₀ i + d i * x₁ i))) -
          w i * Real.log (max (abv i (x₀ i)) (abv i (x₁ i)))) -
          w i * Real.log (D_v i))|
      ≤ ∑ i ∈ S, |(w i * Real.log (max (abv i (a i * x₀ i + b i * x₁ i)) (abv i (c i * x₀ i + d i * x₁ i))) -
          w i * Real.log (max (abv i (x₀ i)) (abv i (x₁ i)))) -
          w i * Real.log (D_v i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, (w i * Real.log 2 + w i * (|Real.log (M i)| + |Real.log (D_v i)|)) :=
          Finset.sum_le_sum hterm
    _ = C_M := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm]

/-- **Riemann–Hurwitz 3-fiber preimage lower bound** (`main.tex` lines 3902–3906):
for a nonconstant degree-`d` map `u : Y → ℙ¹` from a smooth projective curve `Y` of genus `g_Z`
to `ℙ¹`, the Riemann–Hurwitz formula reads
`∑_{q ∈ Y_all} (e q - 1) = 2 * g_Z - 2 + 2 * d` (with ramification index `e q ≥ 1`),
and for each of three distinct values `p₁, p₂, p₃ ∈ ℙ¹` the fiber `F_i = u⁻¹(p_i)` satisfies
`∑_{q ∈ F_i} e q = d`.
Summing over the three pairwise disjoint fibers yields:
`d + 2 - 2 * g_Z ≤ (F₀.card : ℝ) + (F₁.card : ℝ) + (F₂.card : ℝ)`. -/
theorem riemann_hurwitz_three_fiber_lower {Y : Type*} [DecidableEq Y]
    (Y_all F₀ F₁ F₂ : Finset Y)
    (h01 : Disjoint F₀ F₁) (h02 : Disjoint F₀ F₂) (h12 : Disjoint F₁ F₂)
    (hsub : F₀ ⊆ Y_all ∧ F₁ ⊆ Y_all ∧ F₂ ⊆ Y_all)
    (e : Y → ℝ) (he : ∀ q ∈ Y_all, 1 ≤ e q) (d g_Z : ℝ)
    (hRH : ∑ q ∈ Y_all, (e q - 1) = 2 * g_Z - 2 + 2 * d)
    (hdeg₀ : ∑ q ∈ F₀, e q = d)
    (hdeg₁ : ∑ q ∈ F₁, e q = d)
    (hdeg₂ : ∑ q ∈ F₂, e q = d) :
    d + 2 - 2 * g_Z ≤ (F₀.card : ℝ) + (F₁.card : ℝ) + (F₂.card : ℝ) := by
  have hcard : ∀ F : Finset Y, (∑ q ∈ F, e q) - (F.card : ℝ) = ∑ q ∈ F, (e q - 1) := by
    intro F
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h01' : F₀ ∪ F₁ ⊆ Y_all := Finset.union_subset hsub.1 hsub.2.1
  have h012_sub : (F₀ ∪ F₁) ∪ F₂ ⊆ Y_all := Finset.union_subset h01' hsub.2.2
  have hdisj01_2 : Disjoint (F₀ ∪ F₁) F₂ := Finset.disjoint_union_left.mpr ⟨h02, h12⟩
  have hsum_union : ∑ q ∈ F₀, (e q - 1) + ∑ q ∈ F₁, (e q - 1) + ∑ q ∈ F₂, (e q - 1) =
      ∑ q ∈ (F₀ ∪ F₁) ∪ F₂, (e q - 1) := by
    rw [Finset.sum_union hdisj01_2, Finset.sum_union h01]
  have hle_all : ∑ q ∈ (F₀ ∪ F₁) ∪ F₂, (e q - 1) ≤ ∑ q ∈ Y_all, (e q - 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg h012_sub (fun q hq _ => sub_nonneg.mpr (he q hq))
  rw [← hsum_union, hRH] at hle_all
  have h0 : d - (F₀.card : ℝ) = ∑ q ∈ F₀, (e q - 1) := by rw [← hdeg₀, hcard]
  have h1 : d - (F₁.card : ℝ) = ∑ q ∈ F₁, (e q - 1) := by rw [← hdeg₁, hcard]
  have h2 : d - (F₂.card : ℝ) = ∑ q ∈ F₂, (e q - 1) := by rw [← hdeg₂, hcard]
  linarith

/-- **Unified counting bound (`eq:count`, `main.tex` lines 3895–3919)** covering:
- **Genus 0, number field** (`h_raw n = h(x_n)`, `h_u n = h_mobius(x_n)`, `c_B = 1 / 2` from `eq:B`),
- **Genus 0, geometric function field** (`h_raw n = h_u n = deg(u_n)`, `c_B = 1 / 2`, `C_M = 0`), and
- **Genus 1** (`h_raw n = h(y_n)`, `h_u n = h(q(v_n))`, `c_B = 1 / 2` from `eq:B`).
Given `h n → ∞`, `h_raw n / h n → 1 / degC`, `|h_u n - h_raw n| ≤ C_M`, and
`c_B * h_u n - C_B ≤ ∑ v ∈ collis n, weight v` with `1 / (4 * degC) ≤ c_B / degC`,
there exist `C₀ ≥ 0` and `N₀ : ℕ` such that for all `n ≥ N₀`,
`(1 / (8 * degC)) * h n - C₀ ≤ ∑ v ∈ collis n, weight v` (`eq:count`). -/
theorem eq_count_of_three_point_height {V : Type*}
    (collis : ℕ → Finset V) (weight : V → ℝ)
    (h h_raw h_u : ℕ → ℝ)
    {degC c_B C_M C_B : ℝ} (hdegC : 0 < degC)
    (hcB : 1 / (4 * degC) ≤ c_B / degC)
    (hratio : Tendsto (fun n => h_raw n / h n) atTop (nhds (1 / degC)))
    (hh_inf : Tendsto h atTop atTop)
    (hcoord : ∀ n, |h_u n - h_raw n| ≤ C_M)
    (hcount : ∀ n, c_B * h_u n - C_B ≤ ∑ v ∈ collis n, weight v) :
    ∃ (C₀ : ℝ) (N₀ : ℕ), 0 ≤ C₀ ∧ ∀ n ≥ N₀,
      (1 / (8 * degC)) * h n - C₀ ≤ ∑ v ∈ collis n, weight v := by
  let c_C : ℝ := 1 / (8 * degC)
  have hcC_pos : 0 < c_C := by positivity
  have hcB_pos : 0 < c_B := by
    have h1 : 0 < 1 / (4 * degC) := by positivity
    have h2 : 1 / (4 * degC) ≤ c_B / degC := hcB
    rw [div_le_div_iff₀ (by positivity) hdegC] at h2
    nlinarith
  let δ : ℝ := (c_B / degC - c_C) / c_B
  have hδ_pos : 0 < δ := by
    have h18 : 1 / (8 * degC) < 1 / (4 * degC) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact div_pos (by dsimp only [c_C]; linarith) hcB_pos
  have hev_raw : ∀ᶠ n in atTop, (1 / degC - δ) < h_raw n / h n := by
    have h1 := hratio.eventually (Ioi_mem_nhds (by linarith : 1 / degC - δ < 1 / degC))
    simpa [Set.mem_Ioi] using h1
  rw [Filter.eventually_atTop] at hev_raw
  obtain ⟨N₀, hN₀⟩ := hev_raw
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hh_inf.eventually (Ioi_mem_atTop (0 : ℝ)))
  let C₀ : ℝ := max (c_B * C_M + C_B) 0
  have hC₀_nn : 0 ≤ C₀ := le_max_right _ _
  refine ⟨C₀, max N₀ N₁, hC₀_nn, fun n hn => ?_⟩
  have hr := hN₀ n (le_trans (le_max_left _ _) hn)
  have hh_pos : 0 < h n := hN₁ n (le_trans (le_max_right _ _) hn)
  have hmul : (1 / degC - δ) * h n ≤ (h_raw n / h n) * h n :=
    mul_le_mul_of_nonneg_right (le_of_lt hr) hh_pos.le
  rw [div_mul_cancel₀ _ hh_pos.ne'] at hmul
  have habs := abs_le.mp (hcoord n)
  have hcu_ge : h_raw n - C_M ≤ h_u n := by linarith
  have hcb_ge : c_C * h n ≤ c_B * h_raw n := by
    have h1 : c_B * ((1 / degC - δ) * h n) = c_C * h n := by
      dsimp only [δ, c_C]
      field_simp [hcB_pos.ne']
      ring
    rw [← h1]
    exact mul_le_mul_of_nonneg_left hmul hcB_pos.le
  have hcnt := hcount n
  have hC_ge : c_B * C_M + C_B ≤ C₀ := le_max_left _ _
  nlinarith

/-- **Genus-0 geometric function-field counting bound (`eq:count`, `main.tex` lines 3902–3908)**:
on a general complete intersection curve `Y` of genus `g_Z`, if `deg_u n / h n → 1 / degC`,
`h n → ∞`, and Riemann–Hurwitz (`riemann_hurwitz_three_fiber_lower`) gives collision weight
at least `deg_u n + 2 - 2 * g_Z - B_bad`, then for `c_C = 1 / (8 * degC)` there exist `C₀ ≥ 0`
and `N₀ : ℕ` such that `(1 / (8 * degC)) * h n - C₀ ≤ ∑ v ∈ collis n, weight v` for all `n ≥ N₀`. -/
theorem genus0_geometric_count {V : Type*}
    (collis : ℕ → Finset V) (weight : V → ℝ)
    (h deg_u : ℕ → ℝ) {degC g_Z B_bad : ℝ} (hdegC : 0 < degC)
    (hratio : Tendsto (fun n => deg_u n / h n) atTop (nhds (1 / degC)))
    (hh_inf : Tendsto h atTop atTop)
    (hRH_weight : ∀ n, deg_u n + 2 - 2 * g_Z - B_bad ≤ ∑ v ∈ collis n, weight v) :
    ∃ (C₀ : ℝ) (N₀ : ℕ), 0 ≤ C₀ ∧ ∀ n ≥ N₀,
      (1 / (8 * degC)) * h n - C₀ ≤ ∑ v ∈ collis n, weight v := by
  let c_C : ℝ := 1 / (8 * degC)
  have hcC_pos : 0 < c_C := by positivity
  have hlt : c_C < 1 / degC := by
    rw [div_lt_div_iff₀ (by positivity) hdegC]; linarith
  have hev : ∀ᶠ n in atTop, c_C < deg_u n / h n := by
    have h1 := hratio.eventually (Ioi_mem_nhds hlt)
    simpa [Set.mem_Ioi] using h1
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hh_inf.eventually (Ioi_mem_atTop (0 : ℝ)))
  let C₀ : ℝ := max (2 * g_Z - 2 + B_bad) 0
  have hC₀_nn : 0 ≤ C₀ := le_max_right _ _
  refine ⟨C₀, max N₀ N₁, hC₀_nn, fun n hn => ?_⟩
  have hr := hN₀ n (le_trans (le_max_left _ _) hn)
  have hh_pos : 0 < h n := hN₁ n (le_trans (le_max_right _ _) hn)
  have hmul : c_C * h n < (deg_u n / h n) * h n := mul_lt_mul_of_pos_right hr hh_pos
  rw [div_mul_cancel₀ _ hh_pos.ne'] at hmul
  have hle := hRH_weight n
  have hC_ge : 2 * g_Z - 2 + B_bad ≤ C₀ := le_max_left _ _
  linarith

/-! ### Section 3: Genus-1 counting (`main.tex` lines 3910–3919) -/

/-- **Coset pigeonhole modulo doubling (`[2]`)** (`main.tex` lines 3910–3912):
given a finite-index coset map `coset : α → ι` (`Fintype.card ι ≤ K`, e.g., `K = 4` for an
elliptic curve `E_0(K) / 2 E_0(K)`), any finite set `s : Finset α` with `K < s.card` contains
two distinct elements `x ≠ y` with `coset x = coset y`. -/
theorem genus1_coset_pigeonhole {α ι : Type*} [DecidableEq α] [Fintype ι]
    (coset : α → ι) {K : ℕ} (hK : Fintype.card ι ≤ K) (s : Finset α) (hs : K < s.card) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ coset x = coset y := by
  have hlt : (Finset.univ : Finset ι).card < s.card := by
    rw [Finset.card_univ]; exact lt_of_le_of_lt hK hs
  obtain ⟨x, hx, y, hy, hne, hceq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun _ _ => Finset.mem_univ _)
  exact ⟨x, hx, y, hy, hne, hceq⟩

/-- **Infinite subsequence in one doubling coset** (`main.tex` lines 3910–3912):
for any sequence `f : ℕ → α` and finite-valued coset map `coset : α → ι` (`[Fintype ι]`),
there exist a strictly increasing subsequence `σ : ℕ → ℕ` (`StrictMono σ`) and a fixed coset
`c₀ : ι` such that `∀ k, coset (f (σ k)) = c₀`. -/
theorem genus1_infinite_coset_subseq {α ι : Type*} [Fintype ι]
    (coset : α → ι) (f : ℕ → α) :
    ∃ (c₀ : ι) (σ : ℕ → ℕ), StrictMono σ ∧ ∀ k : ℕ, coset (f (σ k)) = c₀ := by
  classical
  obtain ⟨c₀, hc₀_inf⟩ : ∃ c₀ : ι, Set.Infinite {n : ℕ | coset (f n) = c₀} := by
    by_contra hall
    push Not at hall
    have hsub : Set.univ ⊆ ⋃ c : ι, {n : ℕ | coset (f n) = c} := fun n _ =>
      Set.mem_iUnion.mpr ⟨coset (f n), rfl⟩
    exact Set.infinite_univ ((Set.finite_iUnion hall).subset hsub)
  have hnonempty : ∀ N : ℕ, ∃ n ≥ N, coset (f n) = c₀ := by
    intro N
    by_contra h
    push Not at h
    exact hc₀_inf ((Finset.finite_toSet (Finset.range N)).subset fun n hn => by
      simp only [Set.mem_ofPred_eq] at hn
      simp only [Finset.mem_coe, Finset.mem_range]
      by_contra hge; push Not at hge; exact h n hge hn)
  let next : ℕ → ℕ := fun m => Nat.find (hnonempty m)
  have hnext_ge : ∀ m, m ≤ next m := fun m => (Nat.find_spec (hnonempty m)).1
  have hnext_eq : ∀ m, coset (f (next m)) = c₀ := fun m => (Nat.find_spec (hnonempty m)).2
  let σ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
  refine ⟨c₀, σ, ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ fun k => ?_
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (hnext_ge (σ k + 1))
  · intro k
    cases k with
    | zero => exact hnext_eq 0
    | succ m => exact hnext_eq (σ m + 1)

/-- **Genus-1 halving and degree-2 quotient collision** (`main.tex` lines 3913–3916):
in any abelian group `E` (representing the normalization `E_0(K)`), let `q : E → β` be the
degree-2 quotient by negation (`∀ x, q (-x) = q x` and `∀ x y, q x = q y ↔ x = y ∨ x = -y`).
If `y = Q + (v + v)` (i.e., `y = Q + [2] v`) and `q v = q t` for ANY 2-torsion branch value
`t` (`t + t = 0`, covering all 4 branch values of `q`, in particular any 3 chosen after a fixed
finite extension), then `y = Q` (hence `ȳ = Q̄` at every prime where `q(v)` reduces to `q(t)`). -/
theorem genus1_halving_branch_collision {E β : Type*} [AddCommGroup E]
    (q : E → β)
    (hq_even : ∀ x : E, q (-x) = q x)
    (hq_fib : ∀ x y : E, q x = q y ↔ x = y ∨ x = -y)
    (Q y v t : E) (ht : t + t = 0)
    (hy : y = Q + (v + v))
    (hbranch : q v = q t) :
    y = Q := by
  have _ := hq_even
  rcases (hq_fib v t).mp hbranch with rfl | rfl
  · rw [ht, add_zero] at hy; exact hy
  · have hnt : -t + -t = 0 := by rw [← neg_add, ht, neg_zero]
    rw [hnt, add_zero] at hy; exact hy

/-- **Genus-1 height ratio via degrees 2 and 4** (`main.tex` lines 3916–3918):
since `[2] : E_0 → E_0` has degree 4 (`|h_E(v_n) - (1 / 4) * h_E(y_n)| ≤ C₁`) and the quotient
`q : E_0 → ℙ¹` by negation has degree 2 (`|h_q(v_n) - 2 * h_E(v_n)| ≤ C₂`), and
`h_E(y_n) / h n → 1 / degC` as `h n → ∞`, we have
`h_q(v_n) / h n → 1 / (2 * degC)` as `n → ∞`. -/
theorem genus1_height_ratio (h hE_y hE_v h_q : ℕ → ℝ) {degC C₁ C₂ : ℝ}
    (hratio : Tendsto (fun n => hE_y n / h n) atTop (nhds (1 / degC)))
    (hh_inf : Tendsto h atTop atTop)
    (hdbl : ∀ n, |hE_v n - (1 / 4) * hE_y n| ≤ C₁)
    (hquot : ∀ n, |h_q n - 2 * hE_v n| ≤ C₂) :
    Tendsto (fun n => h_q n / h n) atTop (nhds (1 / (2 * degC))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  have h1 : ∀ᶠ n in atTop, |hE_y n / h n - 1 / degC| < ε / 4 := by
    have := (Metric.tendsto_nhds.mp hratio) (ε / 4) hε4
    simpa [Real.dist_eq] using this
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp h1
  let R : ℝ := 32 * (2 * |C₁| + |C₂| + 1) / ε
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hh_inf.eventually (Ioi_mem_atTop (max R 1)))
  filter_upwards [Filter.eventually_ge_atTop (max N₁ N₂)] with n hn
  have hr1 : |hE_y n / h n - 1 / degC| < ε / 4 := hN₁ n (le_trans (le_max_left _ _) hn)
  have hgt : max R 1 < h n := hN₂ n (le_trans (le_max_right _ _) hn)
  have hpos : 0 < h n := lt_of_le_of_lt (le_trans zero_le_one (le_max_right _ _)) hgt
  have hR_lt : R < h n := lt_of_le_of_lt (le_max_left R 1) hgt
  rw [Real.dist_eq]
  have hd1 : |hE_v n - (1 / 4) * hE_y n| ≤ |C₁| := le_trans (hdbl n) (le_abs_self _)
  have hd2 : |h_q n - 2 * hE_v n| ≤ |C₂| := le_trans (hquot n) (le_abs_self _)
  have hdiv : |h_q n / h n - (1 / 2) * (hE_y n / h n)| ≤ (2 * |C₁| + |C₂|) / h n := by
    have hsplit : h_q n - (1 / 2) * hE_y n =
        (h_q n - 2 * hE_v n) + 2 * (hE_v n - (1 / 4) * hE_y n) := by ring
    have htri1 : |h_q n - (1 / 2) * hE_y n| ≤ 2 * |C₁| + |C₂| := by
      rw [hsplit]
      calc |(h_q n - 2 * hE_v n) + 2 * (hE_v n - (1 / 4) * hE_y n)|
          ≤ |h_q n - 2 * hE_v n| + |2 * (hE_v n - (1 / 4) * hE_y n)| := abs_add_le _ _
        _ = |h_q n - 2 * hE_v n| + 2 * |hE_v n - (1 / 4) * hE_y n| := by
              rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
        _ ≤ 2 * |C₁| + |C₂| := by linarith
    have heq : h_q n / h n - (1 / 2) * (hE_y n / h n) = (h_q n - (1 / 2) * hE_y n) / h n := by ring
    rw [heq, abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right htri1 hpos.le
  have hsmall : (2 * |C₁| + |C₂|) / h n < ε / 4 := by
    rw [div_lt_iff₀ hpos]
    set A : ℝ := 2 * |C₁| + |C₂| + 1
    have hA_pos : 0 < A := by
      have hc1 : 0 ≤ |C₁| := abs_nonneg C₁
      have hc2 : 0 ≤ |C₂| := abs_nonneg C₂
      dsimp only [A]; linarith
    have hA_ge : 2 * |C₁| + |C₂| ≤ 2 * A := by
      dsimp only [A]; linarith
    have h1 : 32 * A < h n * ε := (div_lt_iff₀ hε).mp hR_lt
    have hmul : 8 * A < (ε / 4) * h n := by
      have h2 : (ε / 4) * h n = (h n * ε) / 4 := by ring
      rw [h2, lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      have h32 : 8 * A * 4 = 32 * A := by ring
      rw [h32]; exact h1
    exact lt_of_le_of_lt hA_ge (lt_trans (by linarith : 2 * A < 8 * A) hmul)
  have htri2 : |(1 / 2) * (hE_y n / h n) - 1 / (2 * degC)| < ε / 2 := by
    have heq : (1 / 2) * (hE_y n / h n) - 1 / (2 * degC) = (1 / 2) * (hE_y n / h n - 1 / degC) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num)]
    linarith
  have hsplit_final : h_q n / h n - 1 / (2 * degC) =
      (h_q n / h n - (1 / 2) * (hE_y n / h n)) + ((1 / 2) * (hE_y n / h n) - 1 / (2 * degC)) := by ring
  rw [hsplit_final]
  calc |(h_q n / h n - (1 / 2) * (hE_y n / h n)) + ((1 / 2) * (hE_y n / h n) - 1 / (2 * degC))|
      ≤ |h_q n / h n - (1 / 2) * (hE_y n / h n)| + |(1 / 2) * (hE_y n / h n) - 1 / (2 * degC)| := abs_add_le _ _
    _ < ε / 4 + ε / 2 := by linarith
    _ < ε := by linarith

/-- **Genus-1 counting bound (`eq:count`, `main.tex` lines 3910–3919)**:
combining `genus1_halving_branch_collision`, `genus1_height_ratio`, and Theorem B `eq:B` with
slope `c_B = 1 / 2` yields `(1 / (8 * degC)) * h n - C₀ ≤ ∑ v ∈ collis n, weight v` for all
sufficiently large `n` (`eq:count`). -/
theorem genus1_eqB_count {V : Type*}
    (collis : ℕ → Finset V) (weight : V → ℝ)
    (h h_q : ℕ → ℝ)
    {degC C_B : ℝ} (hdegC : 0 < degC)
    (hh_inf : Tendsto h atTop atTop)
    (hq_ratio : Tendsto (fun n => h_q n / h n) atTop (nhds (1 / (2 * degC))))
    (heqB : ∀ n, (1 / 2) * h_q n - C_B ≤ ∑ v ∈ collis n, weight v) :
    ∃ (C₀ : ℝ) (N₀ : ℕ), 0 ≤ C₀ ∧ ∀ n ≥ N₀,
      (1 / (8 * degC)) * h n - C₀ ≤ ∑ v ∈ collis n, weight v := by
  let c_C : ℝ := 1 / (8 * degC)
  have hcC_pos : 0 < c_C := by positivity
  have hlt : c_C < 1 / (4 * degC) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have hlim : Tendsto (fun n => (1 / 2) * (h_q n / h n)) atTop (nhds (1 / (4 * degC))) := by
    have := hq_ratio.const_mul (1 / 2 : ℝ)
    rwa [show (1 / 2 : ℝ) * (1 / (2 * degC)) = 1 / (4 * degC) by ring] at this
  have hev : ∀ᶠ n in atTop, c_C < (1 / 2) * (h_q n / h n) := by
    simpa [Set.mem_Ioi] using hlim.eventually (Ioi_mem_nhds hlt)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hh_inf.eventually (Ioi_mem_atTop (0 : ℝ)))
  let C₀ : ℝ := max C_B 0
  have hC₀_nn : 0 ≤ C₀ := le_max_right _ _
  refine ⟨C₀, max N₀ N₁, hC₀_nn, fun n hn => ?_⟩
  have hr := hN₀ n (le_trans (le_max_left _ _) hn)
  have hh_pos : 0 < h n := hN₁ n (le_trans (le_max_right _ _) hn)
  have hmul : c_C * h n < (1 / 2) * (h_q n / h n) * h n := mul_lt_mul_of_pos_right hr hh_pos
  have heq : (1 / 2) * (h_q n / h n) * h n = (1 / 2) * h_q n := by field_simp [hh_pos.ne']
  rw [heq] at hmul
  have hC_ge : C_B ≤ C₀ := le_max_left _ _
  linarith [heqB n]

/-! ### Section 4: Weighted pigeonhole, segment repetition, and main theorem (`main.tex` lines 3921–3933) -/

private lemma sum_biUnion_le_of_nonneg {ι V : Type*} [DecidableEq V]
    (s : Finset ι) (f : ι → Finset V) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∑ v ∈ s.biUnion f, w v ≤ ∑ i ∈ s, ∑ v ∈ f i, w v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ v ∈ f a ∪ s.biUnion f, w v ≤ (∑ v ∈ f a, w v) + ∑ v ∈ s.biUnion f, w v := by
      have h1 := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := w)
      have hnn : 0 ≤ ∑ v ∈ f a ∩ s.biUnion f, w v := Finset.sum_nonneg (fun v _ => hw v)
      linarith
    linarith

/-- **Weighted pigeonhole collision theorem** (`main.tex` lines 3921–3923):
given `b` disjoint groups `G : Fin b → Finset ℕ` of early indices (`m ∈ G i → m < n`), pairwise
disjoint collision place sets `P : Fin b → Finset V`, cumulative bad-reduction cost
`∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v ≤ c * M * h n + C_bad` (with `0 ≤ weight v`),
and per-group collision weight `c_C * h n - C_grp ≤ ∑ v ∈ P i, weight v` for all `i : Fin b`:
whenever `(b : ℝ) * C_grp + C_bad < ((b : ℝ) * c_C - c * M) * h n`,
there exist a group `i : Fin b`, an earlier visit `m ∈ G i` (`m < n`), and a place `v ∈ P i` such
that:
1. `v` is NOT bad for ANY earlier step `0 ≤ j < n` (`∀ j < n, v ∉ badPlaces j`), and
2. `CollidesAt v m n` holds (the earlier visit `m < n` is in group `G i`, and `x̄_m = x̄_n` at `v`). -/
theorem weighted_pigeonhole_collision {V : Type*} [DecidableEq V]
    {n b : ℕ}
    (badPlaces : ℕ → Finset V) (CollidesAt : V → ℕ → ℕ → Prop)
    (weight : V → ℝ) (hweight_nn : ∀ v, 0 ≤ weight v)
    (G : Fin b → Finset ℕ) (P : Fin b → Finset V)
    (hP_disj : ∀ i₁ i₂ : Fin b, i₁ ≠ i₂ → Disjoint (P i₁) (P i₂))
    (hP_mem : ∀ (i : Fin b) (v : V), v ∈ P i → ∃ m ∈ G i, CollidesAt v m n)
    (hG_lt : ∀ (i : Fin b) (m : ℕ), m ∈ G i → m < n)
    (h_n C_bad C_grp : ℝ)
    {c M c_C : ℝ}
    (hbad_bound : ∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v ≤ c * M * h_n + C_bad)
    (hgrp_bound : ∀ i : Fin b, c_C * h_n - C_grp ≤ ∑ v ∈ P i, weight v)
    (hthreshold : (b : ℝ) * C_grp + C_bad < ((b : ℝ) * c_C - c * M) * h_n) :
    ∃ (i : Fin b) (m : ℕ) (v : V),
      m ∈ G i ∧ m < n ∧ CollidesAt v m n ∧ ∀ j < n, v ∉ badPlaces j := by
  classical
  by_contra hnone
  push Not at hnone
  let B_all : Finset V := (Finset.range n).biUnion badPlaces
  have hcover : ∀ i : Fin b, P i ⊆ B_all := by
    intro i v hv
    obtain ⟨m, hmG, hcol⟩ := hP_mem i v hv
    have hmlt : m < n := hG_lt i m hmG
    obtain ⟨j, hjn, hbad⟩ := hnone i m v hmG hmlt hcol
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjn, hbad⟩
  have hsum_le : ∑ i : Fin b, ∑ v ∈ P i, weight v ≤
      ∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v := by
    rw [← Finset.sum_biUnion (fun i₁ _ i₂ _ hne => hP_disj i₁ i₂ hne)]
    calc ∑ v ∈ Finset.univ.biUnion P, weight v
        ≤ ∑ v ∈ B_all, weight v :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.biUnion_subset.mpr fun i _ => hcover i)
            (fun v _ _ => hweight_nn v)
      _ ≤ ∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v :=
          sum_biUnion_le_of_nonneg (Finset.range n) badPlaces weight hweight_nn
  have hsum_ge : (b : ℝ) * c_C * h_n - (b : ℝ) * C_grp ≤
      ∑ i : Fin b, ∑ v ∈ P i, weight v := by
    calc (b : ℝ) * c_C * h_n - (b : ℝ) * C_grp
        = ∑ _i : Fin b, (c_C * h_n - C_grp) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ i : Fin b, ∑ v ∈ P i, weight v := Finset.sum_le_sum (fun i _ => hgrp_bound i)
  linarith

/-- **Segment repetition produces a periodic reduction cycle** (`main.tex` lines 3930–3933):
given a sequence `red : ℕ → X`, a good locus `Good : X → Prop` (representing `U \ E`), and a
deterministic reduction step `Φ : X → X` such that for all `j < n`:
- `red (j + 1) = Φ (red j)` (each step reduces cleanly), and
- `Good (red j)` (each point stays in `U \ E`),
if there is a collision `red m = red n` with `m < n`, then defining period `p := n - m > 0` and
periodic extension `y k := if k < m then red k else red (m + (k - m) % p)`:
1. `0 < p`,
2. `∀ k, Good (y k)` (the entire reduction orbit stays in `Good` forever),
3. `∀ k, y (k + 1) = Φ (y k)` (the reduction step commutes forever),
4. `∀ k ≤ n, y k = red k` (agrees with the verified finite segment `0 .. n`),
5. `∀ k ≥ m, y (k + p) = y k` (purely periodic with period `p = n - m` from `m` onward!). -/
theorem reduction_cycle_of_segment_collision {X : Type*}
    (red : ℕ → X) (Good : X → Prop) (Φ : X → X) {m n : ℕ} (hmn : m < n)
    (hstep : ∀ j < n, red (j + 1) = Φ (red j))
    (hgood : ∀ j < n, Good (red j))
    (hcoll : red m = red n) :
    let p := n - m
    let y : ℕ → X := fun k => if k < m then red k else red (m + (k - m) % p)
    0 < p ∧
    (∀ k : ℕ, Good (y k)) ∧
    (∀ k : ℕ, y (k + 1) = Φ (y k)) ∧
    (∀ k ≤ n, y k = red k) ∧
    (∀ k ≥ m, y (k + p) = y k) := by
  set p := n - m with hp_def
  have hp_pos : 0 < p := Nat.sub_pos_of_lt hmn
  let y : ℕ → X := fun k => if k < m then red k else red (m + (k - m) % p)
  have hy_mod_lt : ∀ k : ℕ, m ≤ k → m + (k - m) % p < n := by
    intro k hk
    have hmod : (k - m) % p < p := Nat.mod_lt _ hp_pos
    omega
  have hy_ge_eq : ∀ k : ℕ, m ≤ k → y k = red (m + (k - m) % p) := by
    intro k hk
    have hnot : ¬ k < m := Nat.not_lt.mpr hk
    simp only [y, hnot, ↓reduceIte]
  have hgood_y : ∀ k : ℕ, Good (y k) := by
    intro k
    by_cases hk : k < m
    · simp only [y, hk, ↓reduceIte]; exact hgood k (lt_trans hk hmn)
    · rw [hy_ge_eq k (by omega)]; exact hgood _ (hy_mod_lt k (by omega))
  have hstep_y : ∀ k : ℕ, y (k + 1) = Φ (y k) := by
    intro k
    by_cases hk : k + 1 < m
    · have hkm : k < m := by omega
      simp only [y, hk, hkm, ↓reduceIte]
      exact hstep k (lt_trans hkm hmn)
    · by_cases hkm : k < m
      · have hk1 : k + 1 = m := by omega
        simp only [y, hk, hkm, ↓reduceIte]
        rw [hk1, Nat.sub_self, Nat.zero_mod, add_zero, ← hk1]
        exact hstep k (lt_trans hkm hmn)
      · have hk_ge : m ≤ k := by omega
        have hlt_n : m + (k - m) % p < n := hy_mod_lt k hk_ge
        have hmod : (k - m) % p < p := Nat.mod_lt _ hp_pos
        rw [hy_ge_eq k hk_ge, hy_ge_eq (k + 1) (by omega)]
        have hmod_succ : (k + 1 - m) % p = ((k - m) % p + 1) % p := by
          rw [Nat.succ_sub hk_ge, Nat.succ_eq_add_one, Nat.add_mod ((k - m) % p) 1 p, Nat.mod_mod,
              ← Nat.add_mod]
        by_cases hlast : (k - m) % p + 1 = p
        · rw [hmod_succ, hlast, Nat.mod_self, add_zero]
          have hidx : m + (k - m) % p + 1 = n := by
            have h1 : (k - m) % p = n - m - 1 := Nat.eq_sub_of_add_eq hlast
            rw [Nat.add_assoc, h1, Nat.sub_add_cancel (Nat.succ_le_of_lt hp_pos)]
            exact Nat.add_sub_of_le (le_of_lt hmn)
          calc red m = red n := hcoll
            _ = red (m + (k - m) % p + 1) := by rw [hidx]
            _ = Φ (red (m + (k - m) % p)) := hstep _ hlt_n
        · have hlt' : (k - m) % p + 1 < p := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hmod) hlast
          rw [hmod_succ, Nat.mod_eq_of_lt hlt', ← Nat.add_assoc]
          exact hstep _ hlt_n
  have hagree : ∀ k ≤ n, y k = red k := by
    intro k hk
    by_cases hkm : k < m
    · simp only [y, hkm, ↓reduceIte]
    · by_cases hkn : k = n
      · subst hkn
        rw [hy_ge_eq k (by omega)]
        have hsub_p : k - m = p := rfl
        rw [hsub_p, Nat.mod_self, add_zero]
        exact hcoll
      · rw [hy_ge_eq k (by omega)]
        have hkn_lt : k < n := lt_of_le_of_ne hk hkn
        have hmk : m ≤ k := Nat.le_of_not_lt hkm
        have hlt_p : k - m < p := by
          change k - m < n - m
          have h1 : k < m + (n - m) := by
            rw [Nat.add_sub_of_le (le_trans hmk (le_of_lt hkn_lt))]; exact hkn_lt
          exact Nat.sub_lt_left_of_lt_add (by omega) h1
        rw [Nat.mod_eq_of_lt hlt_p, Nat.add_sub_of_le hmk]
  have hper : ∀ k ≥ m, y (k + p) = y k := by
    intro k hk
    rw [hy_ge_eq (k + p) (by omega), hy_ge_eq k hk]
    have hsub : k + p - m = (k - m) + p := by
      rw [Nat.add_comm k p, Nat.add_sub_assoc hk, Nat.add_comm]
    rw [hsub, Nat.add_mod_right]
  exact ⟨hp_pos, hgood_y, hstep_y, hagree, hper⟩

/-- **Main Theorem (`lem:goodplace`, `main.tex` lines 3871–3933)**:
Suppose we are given:
- Orbit height sequence `h : ℕ → ℝ` with `Tendsto h atTop atTop` (from `eq:sumheight` in
  `ReductionCycleHeight`, either directly over a number field or after number-field
  specialization via `DML.HeightGrowth.lem_specialize`),
- Bad-reduction places `badPlaces j` satisfying the `eq:sumheight` cumulative cost bound
  `∑ j < n, ∑ v ∈ badPlaces j, weight v ≤ c * M * h n + C_bad` (from `bad_reduction_total_cost`),
- `b` disjoint groups `G n : Fin b → Finset ℕ` of early visits (in the prescribed open, with
  `m ∈ G n i → m < n`) and pairwise disjoint collision prime sets `P n : Fin b → Finset V` (each
  `v ∈ P n i` colliding `x_n` with some `m ∈ G n i`),
- The 3-point counting inequality `eq:count`:
  `c_C * h n - C_grp ≤ ∑ v ∈ P n i, weight v` (for all sufficiently large `n`, from Genus 0
  `eq:B` / Riemann–Hurwitz or Genus 1 halving + degree-2 quotient + `eq:B`) with
  `c * M < b * c_C`,
- And the deterministic reduction dynamics on the good locus `Good` (`red v (j + 1) = Φ (red v j)`
  and `Good (red v j)` whenever `v` avoids `badPlaces` for all `0 ≤ j < n`).
Then for all sufficiently large `n`, there exist a good closed point/place `v`, an earlier visit
`m < n`, and a periodic reduction cycle `y : ℕ → X` of period `p = n - m > 0` staying in `Good`
forever, with `y k = red v k` for all `k ≤ n` and `v` avoiding all bad reductions for `0 ≤ j < n`. -/
theorem lem_goodplace_main {V X : Type*} [DecidableEq V]
    (badPlaces : ℕ → Finset V) (CollidesAt : V → ℕ → ℕ → Prop)
    (red : V → ℕ → X) (Good : X → Prop) (Φ : X → X)
    (h : ℕ → ℝ) (hh_inf : Tendsto h atTop atTop)
    (weight : V → ℝ) (hweight_nn : ∀ v, 0 ≤ weight v)
    {b : ℕ} {c M c_C C_bad C_grp : ℝ} (hcM_lt : c * M < (b : ℝ) * c_C)
    (G : ℕ → Fin b → Finset ℕ) (P : ℕ → Fin b → Finset V)
    (hP_disj : ∀ n i₁ i₂, i₁ ≠ i₂ → Disjoint (P n i₁) (P n i₂))
    (hP_mem : ∀ n i v, v ∈ P n i → ∃ m ∈ G n i, CollidesAt v m n)
    (hG_lt : ∀ n i m, m ∈ G n i → m < n)
    (hbad : ∃ N_bad : ℕ, ∀ n ≥ N_bad,
      ∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v ≤ c * M * h n + C_bad)
    (hcount : ∃ N_cnt : ℕ, ∀ n ≥ N_cnt, ∀ i : Fin b, c_C * h n - C_grp ≤ ∑ v ∈ P n i, weight v)
    (hred_step : ∀ v n, (∀ j < n, v ∉ badPlaces j) → ∀ j < n,
      red v (j + 1) = Φ (red v j) ∧ Good (red v j))
    (hred_coll : ∀ v m n, CollidesAt v m n → red v m = red v n) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (v : V) (m : ℕ) (y : ℕ → X) (p : ℕ),
        0 < p ∧ m < n ∧
        (∀ j < n, v ∉ badPlaces j) ∧
        (∀ k : ℕ, Good (y k)) ∧
        (∀ k : ℕ, y (k + 1) = Φ (y k)) ∧
        (∀ k ≤ n, y k = red v k) ∧
        (∀ k ≥ m, y (k + p) = y k) := by
  obtain ⟨N_bad, hN_bad⟩ := hbad
  obtain ⟨N_cnt, hN_cnt⟩ := hcount
  let gap : ℝ := (b : ℝ) * c_C - c * M
  have hgap_pos : 0 < gap := sub_pos.mpr hcM_lt
  obtain ⟨N_h, hN_h⟩ := Filter.eventually_atTop.mp
    (hh_inf.eventually (Ioi_mem_atTop (((b : ℝ) * C_grp + C_bad) / gap)))
  refine ⟨max (max N_bad N_cnt) N_h, fun n hn => ?_⟩
  have hthr : (b : ℝ) * C_grp + C_bad < gap * h n := by
    have hgt := hN_h n (le_trans (le_max_right _ _) hn)
    have := (div_lt_iff₀ hgap_pos).mp hgt
    linarith
  obtain ⟨i, m, v, hmG, hmlt, hcol, hno_bad⟩ :=
    weighted_pigeonhole_collision badPlaces CollidesAt weight hweight_nn (G n) (P n)
      (hP_disj n) (hP_mem n) (hG_lt n) (h n) C_bad C_grp
      (hN_bad n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn))
      (hN_cnt n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)) hthr
  have hrc := reduction_cycle_of_segment_collision (red v) Good Φ hmlt
    (fun j hj => (hred_step v n hno_bad j hj).1)
    (fun j hj => (hred_step v n hno_bad j hj).2)
    (hred_coll v m n hcol)
  exact ⟨v, m, _, n - m, hrc.1, hmlt, hno_bad, hrc.2.1, hrc.2.2.1, hrc.2.2.2.1, hrc.2.2.2.2⟩

/-- **Bounded-height specialization + reduction cycle (`main.tex` lines 3927–3929)**:
combines `DML.HeightGrowth.lem_specialize` (number-field specialization preserving all finitely
many nonzero conditions in `W ⊆ R` and producing `eq:sumheight` via Northcott) with
`lem_goodplace_main` so that when geometric heights are bounded, one specializes to a number field
`k' / k`, retains all open/distinctness/step conditions in `W`, obtains `eq:sumheight`, and
produces a good closed point and periodic reduction cycle of period `p = n - m > 0`. -/
theorem lem_goodplace_bounded_height_specialize
    {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
    (R : Subalgebra k K) [Algebra.FiniteType k R]
    (W : Finset K) (hW_ne : ∀ w ∈ W, w ≠ 0) (hW_mem : ∀ w ∈ W, w ∈ R)
    {α : Type} (h_spec : α → ℝ) (orbit : ℕ → α)
    (hinj : Function.Injective orbit)
    (hnorth : ∀ B : ℝ, {x : α | h_spec x ≤ B}.Finite)
    (hh1 : ∀ n : ℕ, 1 ≤ h_spec (orbit n))
    {C₃ C₄ : ℝ} (hC₃ : 1 ≤ C₃) (hC₄ : 1 ≤ C₄)
    (hremL : ∀ n : ℕ, h_spec (orbit n) ≤ C₃ * (1 + h_spec (orbit (n + 1))))
    (hremU : ∀ n : ℕ, h_spec (orbit (n + 1)) ≤ C₄ * (1 + h_spec (orbit n)))
    {s : ℕ} (hs : 0 < s) {C₁ C₂ η : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hη : 1 < η)
    (hback : ∀ i j : ℕ, h_spec (orbit i) ≤ C₁ + C₂ * η⁻¹ ^ j * h_spec (orbit (i + s * j)))
    {V X : Type} [DecidableEq V]
    (badPlaces : ℕ → Finset V) (CollidesAt : V → ℕ → ℕ → Prop)
    (red : V → ℕ → X) (Good : X → Prop) (Φ : X → X)
    (weight : V → ℝ) (hweight_nn : ∀ v, 0 ≤ weight v)
    {b : ℕ} {c M c_C C_bad C_grp : ℝ} (hcM_lt : c * M < (b : ℝ) * c_C)
    (G : ℕ → Fin b → Finset ℕ) (P : ℕ → Fin b → Finset V)
    (hP_disj : ∀ n i₁ i₂, i₁ ≠ i₂ → Disjoint (P n i₁) (P n i₂))
    (hP_mem : ∀ n i v, v ∈ P n i → ∃ m ∈ G n i, CollidesAt v m n)
    (hG_lt : ∀ n i m, m ∈ G n i → m < n)
    (hbad : ∃ N_bad : ℕ, ∀ n ≥ N_bad,
      ∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v ≤
        c * M * h_spec (orbit n) + C_bad)
    (hcount : ∃ N_cnt : ℕ, ∀ n ≥ N_cnt, ∀ i : Fin b,
      c_C * h_spec (orbit n) - C_grp ≤ ∑ v ∈ P n i, weight v)
    (hred_step : ∀ v n, (∀ j < n, v ∉ badPlaces j) → ∀ j < n,
      red v (j + 1) = Φ (red v j) ∧ Good (red v j))
    (hred_coll : ∀ v m n, CollidesAt v m n → red v m = red v n) :
    ∃ (k' : Type) (_ : Field k') (_ : Algebra k k') (_ : NumberField k') (ev : R →ₐ[k] k'),
      (∀ (w : K) (hw : w ∈ W), ev ⟨w, hW_mem w hw⟩ ≠ 0) ∧
      (∃ N₀ : ℕ, ∀ n ≥ N₀,
        ∃ (v : V) (m : ℕ) (y : ℕ → X) (p : ℕ),
          0 < p ∧ m < n ∧
          (∀ j < n, v ∉ badPlaces j) ∧
          (∀ k : ℕ, Good (y k)) ∧
          (∀ k : ℕ, y (k + 1) = Φ (y k)) ∧
          (∀ k ≤ n, y k = red v k) ∧
          (∀ k ≥ m, y (k + p) = y k)) := by
  obtain ⟨k', hF, hA, hNF, ev, hevW, _⟩ :=
    DML.HeightGrowth.lem_specialize R W hW_ne hW_mem
  have hh_unb : ¬ BddAbove (Set.range (fun n => h_spec (orbit n))) :=
    DML.HeightGrowth.unbounded_of_northcott h_spec orbit hinj hnorth hC₄ hremU
  obtain ⟨hh_inf, _, _⟩ :=
    exponential_growth_and_sum_height (h := fun n => h_spec (orbit n)) hh1
      hs hC₁ hC₂ hη hback hC₃ hC₄ hremL hremU hh_unb
  exact ⟨k', hF, hA, hNF, ev, hevW,
    lem_goodplace_main badPlaces CollidesAt red Good Φ (fun n => h_spec (orbit n)) hh_inf
      weight hweight_nn hcM_lt G P hP_disj hP_mem hG_lt hbad hcount hred_step hred_coll⟩

end DML.ChoosingReductionCycle
