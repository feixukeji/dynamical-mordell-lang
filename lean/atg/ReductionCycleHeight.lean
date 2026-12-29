import DML.Sparse
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import CostNorthcott
import TwoHeightComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# §18.1: The cost of intermediate steps and number-field specialization

Formalizes §18.1 (`main.tex` lines 3785–3869):
1. `sparse_block_product_lower`: From `DML.Sparse E`, `θ > 1`, `c > 0`, and stride `s > 0`,
   every length-`j` product along `i + s * t` is bounded below by `c₀ * η ^ j` (`c₀ > 0, η > 1`).
2. `backward_geometric_height_bound`: Solving `h (i + s) ≥ a i * h i - C` backwards yields
   `h i ≤ C₁ + C₂ * η⁻¹ ^ j * h (i + s * j)` for all `i, j`.
3. `exponential_growth_and_sum_height` and `sum_height_of_sparse_steps` (`eq:sumheight`):
   With remainder bounds `h i ≤ C₃ * (1 + h (i + 1))`, `h (i + 1) ≤ C₄ * (1 + h i)`, and
   unboundedness, `h` grows at least exponentially and satisfies
   `∑ j ∈ Finset.range n, (1 + h j) ≤ M * h n` for all sufficiently large `n`.
4. `exists_algebraic_nonvanishing`: For any number field `k` and nonzero polynomial
   `Q ∈ k[X₀, ..., X_{r-1}]`, radix power substitution `X_i ↦ α^(B^i)` with `α` a root of
   `X^p - 2` for a sufficiently large prime `p` yields algebraic coordinates where `Q ≠ 0`.
-/

noncomputable section

namespace DML.ChoosingReductionCycle

open Filter Finset Set Function Polynomial
open scoped Classical
open DML.Specialization DML.Specialization.Geometric
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open AlgebraicGeometry CategoryTheory

/-! ### Part 1: Sparse block products, backward geometric series, and `eq:sumheight` -/

private lemma prod_le_prod_nn {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ g a := h1 a (Finset.mem_insert_self a s)
    have hs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul ha1 hs (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (ha0.trans ha1)

private lemma prod_range_mul {α : Type*} [CommMonoid α] (f : ℕ → α) (a b : ℕ) :
    ∏ t ∈ Finset.range (a * b), f t =
      ∏ i ∈ Finset.range a, ∏ j ∈ Finset.range b, f (b * i + j) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : (a + 1) * b = a * b + b := Nat.succ_mul a b
    rw [h1, Finset.prod_range_add, ih]
    have h2 : ∏ x ∈ Finset.range b, f (a * b + x) =
        ∏ j ∈ Finset.range b, f (b * a + j) :=
      Finset.prod_congr rfl fun j _ => congrArg f (by rw [mul_comm])
    rw [h2, ← Finset.prod_range_succ]

/-- Geometric series upper bound for `η⁻¹ < 1`. -/
private lemma geom_inv_sum_le {η : ℝ} (hη : 1 < η) (m : ℕ) :
    ∑ t ∈ Finset.range m, η⁻¹ ^ t ≤ (1 - η⁻¹)⁻¹ := by
  have hη_pos : 0 < η := by linarith
  have hinv_nn : 0 ≤ η⁻¹ := inv_nonneg.mpr hη_pos.le
  have hinv_lt : η⁻¹ < 1 := inv_lt_one_of_one_lt₀ hη
  have h1m_pos : 0 < 1 - η⁻¹ := sub_pos.mpr hinv_lt
  have hmul := mul_geom_sum η⁻¹ m
  have hpow : 0 ≤ η⁻¹ ^ m := pow_nonneg hinv_nn m
  have h1 : (∑ t ∈ Finset.range m, η⁻¹ ^ t) * (1 - η⁻¹) ≤ 1 := by nlinarith
  calc ∑ t ∈ Finset.range m, η⁻¹ ^ t
      = ((∑ t ∈ Finset.range m, η⁻¹ ^ t) * (1 - η⁻¹)) / (1 - η⁻¹) := by
        rw [mul_div_cancel_right₀ _ h1m_pos.ne']
    _ ≤ 1 / (1 - η⁻¹) := div_le_div_of_nonneg_right h1 h1m_pos.le
    _ = (1 - η⁻¹)⁻¹ := one_div _

/-- If `E` has zero upper Banach density (`DML.Sparse E`), `θ > 1`, `c > 0`, and `s > 0`,
then for any sequence `a` with `a i ≥ (if E i then c else θ)`, every segment of `j` steps
with stride `s` has product at least `c₀ * η ^ j` for constants `c₀ > 0` and `η > 1`. -/
theorem sparse_block_product_lower {E : ℕ → Prop} (hE : DML.Sparse E) {s : ℕ} (hs : 0 < s)
    {θ c : ℝ} (hθ : 1 < θ) (hc : 0 < c) {a : ℕ → ℝ}
    (ha : ∀ i, (if E i then c else θ) ≤ a i) :
    ∃ c₀ η : ℝ, 0 < c₀ ∧ 1 < η ∧ ∀ i j : ℕ,
      c₀ * η ^ j ≤ ∏ t ∈ Finset.range j, a (i + s * t) := by
  let c' : ℝ := min c (1 / 2)
  have hc'_pos : 0 < c' := lt_min hc (by norm_num)
  have hc'_lt_one : c' < 1 := lt_of_le_of_lt (min_le_right c (1 / 2)) (by norm_num)
  have hc'_le_c : c' ≤ c := min_le_left c (1 / 2)
  have ha_ge_c' : ∀ k, c' ≤ a k := fun k => by
    have hk := ha k
    split_ifs at hk
    · exact hc'_le_c.trans hk
    · exact (hc'_lt_one.le.trans hθ.le).trans hk
  have ha_nn : ∀ k, 0 ≤ a k := fun k => (lt_of_lt_of_le hc'_pos (ha_ge_c' k)).le
  obtain ⟨L, hL_pos, hP_gt⟩ : ∃ L : ℕ, 0 < L ∧ 1 < c' * θ ^ (2 * L - 1) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (c' * Real.log θ))
    refine ⟨N + 1, Nat.succ_pos N, ?_⟩
    have hlog_pos : 0 < Real.log θ := Real.log_pos hθ
    have hc'log_pos : 0 < c' * Real.log θ := mul_pos hc'_pos hlog_pos
    have hlt : 1 < (N : ℝ) * (c' * Real.log θ) := (div_lt_iff₀ hc'log_pos).mp hN
    have hN1 : (N : ℝ) ≤ ((2 * (N + 1) - 1 : ℕ) : ℝ) := by
      have : 2 * (N + 1) - 1 = 2 * N + 1 := by omega
      rw [this]; push_cast; linarith
    have hstep_gt : 1 < ((2 * (N + 1) - 1 : ℕ) : ℝ) * Real.log θ := by
      have hlt2 : 1 < ((2 * (N + 1) - 1 : ℕ) : ℝ) * (c' * Real.log θ) :=
        lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hN1 hc'log_pos.le)
      nlinarith
    have hexp_eq : θ ^ (2 * (N + 1) - 1) =
        Real.exp (((2 * (N + 1) - 1 : ℕ) : ℝ) * Real.log θ) := by
      rw [← Real.rpow_natCast θ (2 * (N + 1) - 1), Real.rpow_def_of_pos (by linarith)]
      ring_nf
    have hlin : 1 + ((2 * (N + 1) - 1 : ℕ) : ℝ) * Real.log θ < θ ^ (2 * (N + 1) - 1) := by
      rw [hexp_eq]
      have hne0 : ((2 * (N + 1) - 1 : ℕ) : ℝ) * Real.log θ ≠ 0 := by linarith
      linarith [Real.add_one_lt_exp hne0]
    nlinarith
  let P : ℝ := c' * θ ^ (2 * L - 1)
  have hP_pos : 0 < P := lt_trans zero_lt_one hP_gt
  let η : ℝ := P ^ ((1 : ℝ) / ((2 * L : ℕ) : ℝ))
  have h2L_pos : (0 : ℝ) < ((2 * L : ℕ) : ℝ) := by positivity
  have hη_gt : 1 < η := Real.one_lt_rpow hP_gt (div_pos one_pos h2L_pos)
  have hη_pos : 0 < η := lt_trans zero_lt_one hη_gt
  have hη_pow : η ^ (2 * L) = P := by
    dsimp [η]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le, one_div_mul_cancel h2L_pos.ne',
      Real.rpow_one]
  have hc'_lt_η : c' < η := by
    have hpow_lt : c' ^ (2 * L) < η ^ (2 * L) := by
      rw [hη_pow]
      have h1 : 1 ≤ θ ^ (2 * L - 1) := one_le_pow₀ hθ.le
      have h2 : c' ^ (2 * L) ≤ c' := by
        calc c' ^ (2 * L) = c' ^ (2 * L - 1 + 1) := by rw [Nat.sub_add_cancel (by omega)]
          _ = c' ^ (2 * L - 1) * c' := pow_succ c' (2 * L - 1)
          _ ≤ 1 * c' := mul_le_mul_of_nonneg_right (pow_le_one₀ hc'_pos.le hc'_lt_one.le) hc'_pos.le
          _ = c' := one_mul c'
      nlinarith
    have hle : c' ≤ η := by
      by_contra hlt
      push Not at hlt
      exact not_lt_of_ge (pow_le_pow_left₀ hη_pos.le hlt.le (2 * L)) hpow_lt
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso; rw [heq] at hpow_lt; exact lt_irrefl _ hpow_lt
  obtain ⟨N, hN⟩ := hE (2 * L * s)
  let q : ℕ := max 1 N
  let M : ℕ := 2 * L * q
  have hM_pos : 0 < M := Nat.mul_pos (by omega) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have hblock_M : ∀ u : ℕ, η ^ M ≤ ∏ t ∈ Finset.range M, a (u + s * t) := by
    intro u
    let bad := (Finset.range M).filter (fun t => E (u + s * t))
    have hbad_le : bad.card ≤ q := by
      have hmap_sub : bad.image (fun t => u + s * t) ⊆
          (Finset.Ico u (u + s * M)).filter E := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
        rw [Finset.mem_filter] at ht ⊢
        refine ⟨Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, ?_⟩, ht.2⟩
        have ht' : t < M := Finset.mem_range.mp ht.1
        nlinarith
      have hinj : Set.InjOn (fun t => u + s * t) (bad : Set ℕ) := by
        intro t₁ _ t₂ _ heq
        have : s * t₁ = s * t₂ := Nat.add_left_cancel heq
        exact Nat.eq_of_mul_eq_mul_left hs this
      have hcard1 : bad.card ≤ DML.count E u (s * M) := by
        unfold DML.count
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card hmap_sub
      have hsM : s * M = (2 * L * s) * q := by dsimp [M]; ring
      have hq_ge : N ≤ s * M := by
        rw [hsM]
        exact le_trans (le_max_right 1 N) (Nat.le_mul_of_pos_left q (Nat.mul_pos (by omega) hs))
      have hsp := hN (s * M) hq_ge u
      have hcard2 : 2 * L * DML.count E u (s * M) ≤ 2 * L * q := by nlinarith
      have hmul : 2 * L * bad.card ≤ 2 * L * q :=
        (Nat.mul_le_mul_left (2 * L) hcard1).trans hcard2
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    let good := (Finset.range M).filter (fun t => ¬ E (u + s * t))
    have hdisj : Disjoint bad good := by
      rw [Finset.disjoint_filter]
      intro t _ h1 h2; exact h2 h1
    have hunion : bad ∪ good = Finset.range M := by
      ext t; simp only [bad, good, Finset.mem_union, Finset.mem_filter]
      tauto
    have hsum_card : bad.card + good.card = M := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
    have hprod_split : (∏ t ∈ bad, a (u + s * t)) * (∏ t ∈ good, a (u + s * t)) =
        ∏ t ∈ Finset.range M, a (u + s * t) := by
      rw [← Finset.prod_union hdisj, hunion]
    have hbad_ge : c' ^ bad.card ≤ ∏ t ∈ bad, a (u + s * t) := by
      calc c' ^ bad.card = ∏ _t ∈ bad, c' := by simp [Finset.prod_const]
        _ ≤ ∏ t ∈ bad, a (u + s * t) := prod_le_prod_nn (fun _ _ => hc'_pos.le)
            (fun t _ => ha_ge_c' _)
    have hgood_ge : θ ^ good.card ≤ ∏ t ∈ good, a (u + s * t) := by
      calc θ ^ good.card = ∏ _t ∈ good, θ := by simp [Finset.prod_const]
        _ ≤ ∏ t ∈ good, a (u + s * t) := prod_le_prod_nn (fun _ _ => by linarith)
            (fun t ht => by
              have hnot := (Finset.mem_filter.mp ht).2
              have := ha (u + s * t)
              simpa [hnot] using this)
    have hgood_ge_pow : (2 * L - 1) * q ≤ good.card := by
      have : 2 * L * bad.card ≤ 2 * L * q := Nat.mul_le_mul_left (2 * L) hbad_le
      have hsub : (2 * L - 1) * q + q = 2 * L * q := by
        have h1 : (2 * L - 1) * q + 1 * q = (2 * L - 1 + 1) * q := (Nat.add_mul (2 * L - 1) 1 q).symm
        rw [one_mul, Nat.sub_add_cancel (by omega)] at h1
        exact h1
      omega
    have hηM_eq : η ^ M = c' ^ q * θ ^ ((2 * L - 1) * q) := by
      have hM_eq : M = (2 * L) * q := rfl
      rw [hM_eq, pow_mul, hη_pow]
      dsimp [P]
      rw [mul_comm c' (θ ^ (2 * L - 1)), mul_pow, ← pow_mul, mul_comm]
    rw [hηM_eq, ← hprod_split]
    have h1 := (pow_le_pow_of_le_one hc'_pos.le hc'_lt_one.le hbad_le).trans hbad_ge
    have h2 := (pow_le_pow_right₀ hθ.le hgood_ge_pow).trans hgood_ge
    exact mul_le_mul h1 h2 (pow_nonneg (by linarith) _)
      (Finset.prod_nonneg fun t _ => ha_nn _)
  refine ⟨(c' / η) ^ M, η, pow_pos (div_pos hc'_pos hη_pos) M, hη_gt, fun i j => ?_⟩
  have hdiv_mod : (j / M) * M + j % M = j := by rw [mul_comm]; exact Nat.div_add_mod j M
  have hrem_lt : j % M < M := Nat.mod_lt j hM_pos
  have hsplit : ∏ t ∈ Finset.range j, a (i + s * t) =
      (∏ t ∈ Finset.range ((j / M) * M), a (i + s * t)) *
      (∏ u ∈ Finset.range (j % M), a (i + s * ((j / M) * M + u))) := by
    conv_lhs => rw [← hdiv_mod]
    rw [Finset.prod_range_add]
  rw [hsplit]
  have hmain : (η ^ M) ^ (j / M) ≤ ∏ t ∈ Finset.range ((j / M) * M), a (i + s * t) := by
    have h2 : (η ^ M) ^ (j / M) = ∏ _b ∈ Finset.range (j / M), η ^ M := by
      simp [Finset.prod_const]
    rw [h2, prod_range_mul (fun t => a (i + s * t)) (j / M) M]
    refine prod_le_prod_nn (fun _ _ => pow_nonneg hη_pos.le _) (fun b _ => ?_)
    have hshift : ∏ u ∈ Finset.range M, a (i + s * (M * b + u)) =
        ∏ u ∈ Finset.range M, a ((i + s * (M * b)) + s * u) := by
      refine Finset.prod_congr rfl fun u _ => congrArg a (by ring)
    rw [hshift]
    exact hblock_M (i + s * (M * b))
  have hrem : c' ^ (j % M) ≤
      ∏ u ∈ Finset.range (j % M), a (i + s * ((j / M) * M + u)) := by
    calc c' ^ (j % M) = ∏ _u ∈ Finset.range (j % M), c' := by simp [Finset.prod_const]
      _ ≤ ∏ u ∈ Finset.range (j % M), a (i + s * ((j / M) * M + u)) :=
          prod_le_prod_nn (fun _ _ => hc'_pos.le) (fun u _ => ha_ge_c' _)
  have hprod_ge : (η ^ M) ^ (j / M) * c' ^ (j % M) ≤
      (∏ t ∈ Finset.range ((j / M) * M), a (i + s * t)) *
      (∏ u ∈ Finset.range (j % M), a (i + s * ((j / M) * M + u))) :=
    mul_le_mul hmain hrem (pow_nonneg hc'_pos.le _)
      (Finset.prod_nonneg fun t _ => ha_nn _)
  have hcmp : (c' / η) ^ M * η ^ j ≤ (η ^ M) ^ (j / M) * c' ^ (j % M) := by
    have hratio_pos : 0 < c' / η := div_pos hc'_pos hη_pos
    have hratio_le : c' / η ≤ 1 := (div_le_one hη_pos).mpr hc'_lt_η.le
    have hpow_ge : (c' / η) ^ M ≤ (c' / η) ^ (j % M) :=
      pow_le_pow_of_le_one hratio_pos.le hratio_le hrem_lt.le
    have h1 : (c' / η) ^ M * η ^ j ≤ (c' / η) ^ (j % M) * η ^ j :=
      mul_le_mul_of_nonneg_right hpow_ge (pow_nonneg hη_pos.le j)
    have h2 : (c' / η) ^ (j % M) * η ^ j = (η ^ M) ^ (j / M) * c' ^ (j % M) := by
      have hηj : η ^ j = (η ^ M) ^ (j / M) * η ^ (j % M) := by
        conv_lhs => rw [← hdiv_mod, pow_add]
        rw [mul_comm (j / M) M, pow_mul]
      rw [hηj, div_pow]
      have hηM_ne : η ^ (j % M) ≠ 0 := (pow_pos hη_pos _).ne'
      calc c' ^ (j % M) / η ^ (j % M) * ((η ^ M) ^ (j / M) * η ^ (j % M))
          = (η ^ M) ^ (j / M) * (η ^ (j % M) / η ^ (j % M)) * c' ^ (j % M) := by ring
        _ = (η ^ M) ^ (j / M) * c' ^ (j % M) := by rw [div_self hηM_ne, mul_one]
    linarith
  exact hcmp.trans hprod_ge

/-- Backward geometric-series height bound (`main.tex` lines 3807–3811):
If `h (i + s) ≥ a i * h i - C` with `a i = θ > 1` off a sparse set `E` and `a i = c > 0`
on `E`, then solving backwards gives `h i ≤ C₁ + C₂ * η⁻¹ ^ j * h (i + s * j)` for all `i, j`. -/
theorem backward_geometric_height_bound {E : ℕ → Prop} (hE : DML.Sparse E) {s : ℕ} (hs : 0 < s)
    {h : ℕ → ℝ} (hh : ∀ i, 0 ≤ h i) {θ c C : ℝ} (hθ : 1 < θ) (hc : 0 < c) (hC : 0 ≤ C)
    (hstep : ∀ i, (if E i then c else θ) * h i - C ≤ h (i + s)) :
    ∃ C₁ C₂ η : ℝ, 0 ≤ C₁ ∧ 0 < C₂ ∧ 1 < η ∧
      ∀ i j : ℕ, h i ≤ C₁ + C₂ * η⁻¹ ^ j * h (i + s * j) := by
  let c' : ℝ := min c (1 / 2)
  have hc'_pos : 0 < c' := lt_min hc (by norm_num)
  have ha_pos : ∀ i, 0 < (if E i then c else θ) := fun i => by
    split_ifs
    · exact hc
    · linarith
  have hc'_le_if : ∀ i, c' ≤ (if E i then c else θ) := fun i => by
    split_ifs
    · exact min_le_left c (1 / 2)
    · exact le_trans (min_le_right c (1 / 2)) (by linarith)
  let B : ℝ := C / c'
  have hB_nn : 0 ≤ B := div_nonneg hC hc'_pos.le
  have hback : ∀ i, h i ≤ (if E i then c else θ)⁻¹ * h (i + s) + B := by
    intro i
    have hai_ge : c' ≤ (if E i then c else θ) := hc'_le_if i
    have hai_pos := ha_pos i
    have hmul : (if E i then c else θ) * h i ≤ h (i + s) + C := by linarith [hstep i]
    have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hai_pos.le)
    have h1 : (if E i then c else θ)⁻¹ * ((if E i then c else θ) * h i) = h i := by
      rw [← mul_assoc, inv_mul_cancel₀ hai_pos.ne', one_mul]
    have h2 : (if E i then c else θ)⁻¹ * C ≤ c'⁻¹ * C :=
      mul_le_mul_of_nonneg_right (inv_anti₀ hc'_pos hai_ge) hC
    have h3 : c'⁻¹ * C = B := by dsimp [B]; rw [div_eq_inv_mul]
    linarith
  obtain ⟨c₀, η, hc₀_pos, hη_gt, hprod⟩ :=
    sparse_block_product_lower hE hs hθ hc (a := fun i => if E i then c else θ) (fun _ => le_rfl)
  have hη_inv_lt : η⁻¹ < 1 := inv_lt_one_of_one_lt₀ hη_gt
  let C₁ : ℝ := B * (c₀⁻¹ * (1 - η⁻¹)⁻¹)
  have hC₁_nn : 0 ≤ C₁ :=
    mul_nonneg hB_nn (mul_nonneg (inv_nonneg.mpr hc₀_pos.le) (inv_nonneg.mpr (by linarith)))
  refine ⟨C₁, c₀⁻¹, η, hC₁_nn, inv_pos.mpr hc₀_pos, hη_gt, fun i j => ?_⟩
  have hind : ∀ k : ℕ, h i ≤
      (∏ t ∈ Finset.range k, (if E (i + s * t) then c else θ))⁻¹ * h (i + s * k) +
        B * ∑ t ∈ Finset.range k, c₀⁻¹ * η⁻¹ ^ t := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, mul_inv, Finset.sum_range_succ]
      have hstep_k := hback (i + s * k)
      have hidx : i + s * k + s = i + s * (k + 1) := by ring
      rw [hidx] at hstep_k
      let Pk : ℝ := ∏ t ∈ Finset.range k, (if E (i + s * t) then c else θ)
      have hPk_ge : c₀ * η ^ k ≤ Pk := hprod i k
      have hPk_inv_le : Pk⁻¹ ≤ c₀⁻¹ * η⁻¹ ^ k := by
        have h2 : (c₀ * η ^ k)⁻¹ = c₀⁻¹ * η⁻¹ ^ k := by rw [mul_inv, inv_pow]
        exact (inv_anti₀ (mul_pos hc₀_pos (pow_pos (by linarith) k)) hPk_ge).trans_eq h2
      have hmul : Pk⁻¹ * h (i + s * k) ≤
          Pk⁻¹ * ((if E (i + s * k) then c else θ)⁻¹ * h (i + s * (k + 1)) + B) :=
        mul_le_mul_of_nonneg_left hstep_k (inv_nonneg.mpr (Finset.prod_nonneg fun t _ => (ha_pos _).le))
      have hB_step : Pk⁻¹ * B ≤ (c₀⁻¹ * η⁻¹ ^ k) * B :=
        mul_le_mul_of_nonneg_right hPk_inv_le hB_nn
      have h3 : Pk⁻¹ * ((if E (i + s * k) then c else θ)⁻¹ * h (i + s * (k + 1)) + B) =
          Pk⁻¹ * (if E (i + s * k) then c else θ)⁻¹ * h (i + s * (k + 1)) + Pk⁻¹ * B := by ring
      dsimp only [Pk] at hmul hB_step h3 ih
      linarith
  have hp_ge := hprod i j
  have hinv_le : (∏ t ∈ Finset.range j, (if E (i + s * t) then c else θ))⁻¹ ≤
      c₀⁻¹ * η⁻¹ ^ j := by
    have h2 : (c₀ * η ^ j)⁻¹ = c₀⁻¹ * η⁻¹ ^ j := by rw [mul_inv, inv_pow]
    exact (inv_anti₀ (mul_pos hc₀_pos (pow_pos (by linarith) j)) hp_ge).trans_eq h2
  have hgeom : B * ∑ t ∈ Finset.range j, c₀⁻¹ * η⁻¹ ^ t ≤ C₁ := by
    rw [← Finset.mul_sum]
    dsimp [C₁]
    have hinner : c₀⁻¹ * ∑ t ∈ Finset.range j, η⁻¹ ^ t ≤ c₀⁻¹ * (1 - η⁻¹)⁻¹ :=
      mul_le_mul_of_nonneg_left (geom_inv_sum_le hη_gt j) (inv_nonneg.mpr hc₀_pos.le)
    exact mul_le_mul_of_nonneg_left hinner hB_nn
  have h1 := (hind j).trans (add_le_add (mul_le_mul_of_nonneg_right hinv_le (hh _)) hgeom)
  linarith

/-- Auxiliary step iteration: `h i ≤ C * (1 + h (i + 1))` iterated `k + 1` times. -/
private lemma step_iter_right {h : ℕ → ℝ} (hh : ∀ i, 0 ≤ h i) {C : ℝ} (hC : 1 ≤ C)
    (hstep : ∀ i, h i ≤ C * (1 + h (i + 1))) :
    ∀ k i, h i ≤ (2 * C) ^ (k + 1) * (1 + h (i + (k + 1))) := by
  intro k
  induction k with
  | zero =>
    intro i
    have h1 := hstep i
    have h2 : C * (1 + h (i + 1)) ≤ (2 * C) ^ 1 * (1 + h (i + 1)) := by
      rw [pow_one]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith [hh (i + 1)])
    simpa using h1.trans h2
  | succ k ih =>
    intro i
    have h1 := ih i
    have h2 := hstep (i + (k + 1))
    have hidx : i + (k + 1) + 1 = i + (k + 2) := by omega
    rw [hidx] at h2
    have hC_nn : (0 : ℝ) ≤ (2 * C) ^ (k + 1) := pow_nonneg (by linarith) _
    have h2' : 1 + h (i + (k + 1)) ≤ (2 * C) * (1 + h (i + (k + 2))) := by
      have ha : 1 ≤ 2 * C := by linarith
      have hb : 0 ≤ h (i + (k + 1)) := hh _
      have hc : 0 ≤ h (i + (k + 2)) := hh _
      have hmul : (2 * C) * 1 ≤ (2 * C) * (1 + h (i + (k + 2))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      rw [mul_one] at hmul
      linarith
    calc h i ≤ (2 * C) ^ (k + 1) * (1 + h (i + (k + 1))) := h1
      _ ≤ (2 * C) ^ (k + 1) * ((2 * C) * (1 + h (i + (k + 2)))) :=
          mul_le_mul_of_nonneg_left h2' hC_nn
      _ = (2 * C) ^ (k + 2) * (1 + h (i + (k + 2))) := by rw [pow_succ (2 * C) (k + 1)]; ring

/-- Elementary exponential-beats-linear bound: for any `A : ℝ`, eventually `A * q ≤ 2 ^ q`. -/
private lemma exists_mul_le_two_pow (A : ℝ) :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → A * (q : ℝ) ≤ (2 : ℝ) ^ q := by
  by_cases hA : A ≤ 0
  · refine ⟨0, fun q _ => ?_⟩
    have h1 : A * (q : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hA (Nat.cast_nonneg q)
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ q := by positivity
    linarith
  · push Not at hA
    obtain ⟨Q₀, hQ₀⟩ := exists_nat_ge (24 * A)
    refine ⟨max 2 Q₀, fun q hq => ?_⟩
    have hq2 : 2 ≤ q := le_trans (le_max_left 2 Q₀) hq
    have hqA : 24 * A ≤ (q : ℝ) :=
      hQ₀.trans (by exact_mod_cast le_trans (le_max_right 2 Q₀) hq)
    have h1 : (q : ℝ) ≤ 4 * ((q / 2 : ℕ) : ℝ) := by
      have hle : q ≤ 4 * (q / 2) := by omega
      exact_mod_cast hle
    have hhalf : 6 * A ≤ ((q / 2 : ℕ) : ℝ) := by linarith
    have hlt : ((q / 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (q / 2) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := q / 2)).le
    have h2 : A * (q : ℝ) ≤ ((q / 2 : ℕ) : ℝ) * ((q / 2 : ℕ) : ℝ) := by
      have hA_nn : 0 ≤ A := hA.le
      have hq_nn : 0 ≤ ((q / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      calc A * (q : ℝ) ≤ A * (4 * ((q / 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 hA_nn
        _ ≤ A * (6 * ((q / 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hA_nn
        _ = (6 * A) * ((q / 2 : ℕ) : ℝ) := by ring
        _ ≤ ((q / 2 : ℕ) : ℝ) * ((q / 2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hhalf hq_nn
    have h3 : ((q / 2 : ℕ) : ℝ) * ((q / 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ q := by
      calc ((q / 2 : ℕ) : ℝ) * ((q / 2 : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (q / 2) :=
            mul_le_mul hlt hlt (Nat.cast_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (2 * (q / 2)) := by rw [← pow_add, two_mul]
        _ ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) (by omega)
    exact h2.trans h3

/-- Exponential height growth and `eq:sumheight` (`main.tex` lines 3812–3822):
If `1 ≤ h i`, `h i ≤ C₁ + C₂ * η⁻¹ ^ j * h (i + s * j)` (`C₁ ≥ 0, C₂ > 0, η > 1, s > 0`),
`h i ≤ C₃ * (1 + h (i + 1))`, `h (i + 1) ≤ C₄ * (1 + h i)`, and `h` is unbounded,
then `h n → +∞`, `h` eventually grows at least exponentially, and
`∑ j ∈ Finset.range n, (1 + h j) ≤ M * h n` for all sufficiently large `n`. -/
theorem exponential_growth_and_sum_height {h : ℕ → ℝ} (hh : ∀ i, 1 ≤ h i)
    {s : ℕ} (hs : 0 < s) {C₁ C₂ η : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hη : 1 < η)
    (hback : ∀ i j : ℕ, h i ≤ C₁ + C₂ * η⁻¹ ^ j * h (i + s * j))
    {C₃ C₄ : ℝ} (hC₃ : 1 ≤ C₃) (hC₄ : 1 ≤ C₄)
    (hremL : ∀ i, h i ≤ C₃ * (1 + h (i + 1)))
    (hremU : ∀ i, h (i + 1) ≤ C₄ * (1 + h i))
    (hunb : ¬ BddAbove (Set.range h)) :
    Tendsto h atTop atTop ∧
      (∃ J N₀ : ℕ, 0 < J ∧ ∀ n ≥ N₀, 2 * h n ≤ h (n + J)) ∧
      (∃ M : ℝ, 0 < M ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁,
        ∑ j ∈ Finset.range n, (1 + h j) ≤ M * h n) := by
  have hh_nn : ∀ i, 0 ≤ h i := fun i => by linarith [hh i]
  have hη_pos : 0 < η := by linarith
  have hfwd : ∀ i j : ℕ, (h i - C₁) * η ^ j ≤ C₂ * h (i + s * j) := by
    intro i j
    have hηj_pos : 0 < η ^ j := pow_pos hη_pos j
    have hb := hback i j
    have hmul := mul_le_mul_of_nonneg_right hb hηj_pos.le
    have hcancel : C₂ * η⁻¹ ^ j * h (i + s * j) * η ^ j = C₂ * h (i + s * j) := by
      have h1 : η⁻¹ ^ j * η ^ j = 1 := by rw [inv_pow, inv_mul_cancel₀ hηj_pos.ne']
      calc C₂ * η⁻¹ ^ j * h (i + s * j) * η ^ j
          = C₂ * (η⁻¹ ^ j * η ^ j) * h (i + s * j) := by ring
        _ = C₂ * h (i + s * j) := by rw [h1, mul_one]
    linarith
  obtain ⟨J, hJ_pos, hJ_ge⟩ : ∃ J : ℕ, 0 < J ∧ 4 * C₂ ≤ η ^ J := by
    let δ : ℝ := η - 1
    have hδ : 0 < δ := sub_pos.mpr hη
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * C₂ / δ)
    refine ⟨N + 1, Nat.succ_pos N, ?_⟩
    have hb : (1 : ℝ) + ((N + 1 : ℕ) : ℝ) * δ ≤ (1 + δ) ^ (N + 1) :=
      one_add_mul_le_pow (by linarith) (N + 1)
    have hNle : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hgt : 4 * C₂ < ((N + 1 : ℕ) : ℝ) * δ := by
      have := (div_lt_iff₀ hδ).mp hN
      nlinarith
    have heq : (1 + δ) ^ (N + 1) = η ^ (N + 1) := by dsimp [δ]; ring_nf
    linarith
  have hstep_double : ∀ i, 4 * C₁ ≤ h i → 2 * h i ≤ h (i + s * J) := by
    intro i hi
    have h1 := hfwd i J
    have hhi : 1 ≤ h i := hh i
    have hηj_pos : 0 < η ^ J := pow_pos hη_pos J
    have h2 : 3 * (h i * η ^ J) ≤ η ^ J * h (i + s * J) := by
      have ha : 3 * h i ≤ 4 * (h i - C₁) := by linarith
      have hb : 3 * h i * η ^ J ≤ 4 * (h i - C₁) * η ^ J :=
        mul_le_mul_of_nonneg_right ha hηj_pos.le
      have hc : 4 * (h i - C₁) * η ^ J ≤ 4 * (C₂ * h (i + s * J)) := by
        have : 4 * (h i - C₁) * η ^ J = 4 * ((h i - C₁) * η ^ J) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      have hd : 4 * (C₂ * h (i + s * J)) ≤ η ^ J * h (i + s * J) := by
        have : 4 * (C₂ * h (i + s * J)) = (4 * C₂) * h (i + s * J) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hJ_ge (by linarith [hh (i + s * J)])
      linarith
    have h3 : 3 * h i ≤ h (i + s * J) := by
      have h4 : η ^ J * (3 * h i) ≤ η ^ J * h (i + s * J) := by
        have : η ^ J * (3 * h i) = 3 * (h i * η ^ J) := by ring
        linarith
      exact le_of_mul_le_mul_left h4 hηj_pos
    linarith
  have hex_start : ∃ i₀ : ℕ, 4 * C₁ ≤ h i₀ := by
    by_contra hno
    push Not at hno
    apply hunb
    refine ⟨4 * C₁, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (hno i).le
  obtain ⟨i₀, hi₀⟩ := hex_start
  let step := s * J
  have hstep_pos : 0 < step := Nat.mul_pos hs hJ_pos
  have hdouble_seq : ∀ t : ℕ, 2 ^ t * h i₀ ≤ h (i₀ + step * t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hge : 4 * C₁ ≤ h (i₀ + step * t) := by
        have hpow : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
        have : h i₀ ≤ 2 ^ t * h i₀ := le_mul_of_one_le_left (by linarith [hh i₀]) hpow
        linarith
      have hst := hstep_double (i₀ + step * t) hge
      have hidx : i₀ + step * t + step = i₀ + step * (t + 1) := by ring
      rw [hidx] at hst
      have hpow : (2 : ℝ) ^ (t + 1) * h i₀ = 2 * (2 ^ t * h i₀) := by rw [pow_succ']; ring
      rw [hpow]
      have h2le : 2 * (2 ^ t * h i₀) ≤ 2 * h (i₀ + step * t) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      linarith
  have hunb_last : ∀ B : ℝ, ∃ q : ℕ, B < h (s - 1 + s * q) := by
    intro B
    let k := (s - 1) + (s - 1 - i₀ % s)
    have hk_lt : k + 1 ≤ 2 * s := by
      have hlt_mod : i₀ % s < s := Nat.mod_lt i₀ hs
      dsimp [k]; omega
    let C_big : ℝ := (2 * C₃ ^ 2) ^ (2 * s)
    have hCbig_pos : 0 < C_big := by dsimp [C_big]; positivity
    obtain ⟨t', ht'⟩ : ∃ t' : ℕ, C_big * (B + 1) < 2 ^ t' * h i₀ := by
      have hhi0 : 0 < h i₀ := by linarith [hh i₀]
      have htend : Tendsto (fun t' : ℕ => (2 : ℝ) ^ t' * h i₀) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hhi0
      exact (htend.eventually (eventually_gt_atTop (C_big * (B + 1)))).exists
    refine ⟨i₀ / s + 1 + J * t', ?_⟩
    have hge_t' : 2 ^ t' * h i₀ ≤ h (i₀ + step * t') := hdouble_seq t'
    have hstep_t' := step_iter_right hh_nn hC₃ hremL k (i₀ + step * t')
    have hidx_t' : i₀ + step * t' + (k + 1) = s - 1 + s * (i₀ / s + 1 + J * t') := by
      have hdm := Nat.div_add_mod i₀ s
      have hlt_mod : i₀ % s < s := Nat.mod_lt i₀ hs
      calc i₀ + step * t' + (k + 1)
          = (s * (i₀ / s) + i₀ % s) + s * J * t' + (s - 1 + (s - 1 - i₀ % s) + 1) := by
            dsimp only [step, k]
            rw [hdm]
        _ = s - 1 + (s * (i₀ / s) + s + s * J * t') := by omega
        _ = s - 1 + s * (i₀ / s + 1 + J * t') := by ring
    rw [hidx_t'] at hstep_t'
    have hpow_le : (2 * C₃) ^ (k + 1) ≤ C_big := by
      calc (2 * C₃) ^ (k + 1) ≤ (2 * C₃) ^ (2 * s) := pow_le_pow_right₀ (by linarith) hk_lt
        _ = 2 ^ (2 * s) * C₃ ^ (2 * s) := mul_pow 2 C₃ (2 * s)
        _ ≤ (2 * C₃) ^ (2 * s) * C₃ ^ (2 * s) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by norm_num) (by linarith) (2 * s))
              (pow_nonneg (by linarith) _)
        _ = (2 * C₃ ^ 2) ^ (2 * s) := by
            rw [← mul_pow]; congr 1; ring
    have h2 : h (i₀ + step * t') ≤ C_big * (1 + h (s - 1 + s * (i₀ / s + 1 + J * t'))) :=
      hstep_t'.trans (mul_le_mul_of_nonneg_right hpow_le
        (by linarith [hh (s - 1 + s * (i₀ / s + 1 + J * t'))]))
    have h3 : C_big * (B + 1) < C_big * (1 + h (s - 1 + s * (i₀ / s + 1 + J * t'))) := by
      linarith
    have h4 := lt_of_mul_lt_mul_left h3 hCbig_pos.le
    linarith
  have hunb_class : ∀ r : ℕ, r < s → ∀ B : ℝ, ∃ q : ℕ, B < h (r + s * q) := by
    suffices ∀ d r, r < s → s - 1 - r = d → ∀ B : ℝ, ∃ q : ℕ, B < h (r + s * q) from
      fun r hr B => this (s - 1 - r) r hr rfl B
    intro d
    induction d with
    | zero =>
      intro r hr hd B
      have hr_eq : r = s - 1 := by omega
      rw [hr_eq]
      exact hunb_last B
    | succ d ih =>
      intro r hr hd B
      by_cases hlast : r = s - 1
      · rw [hlast]; exact hunb_last B
      · wlog hB : 0 ≤ B generalizing B
        · obtain ⟨q, hq⟩ := this 0 le_rfl
          exact ⟨q, by linarith⟩
        obtain ⟨q, hq⟩ := ih (r + 1) (by omega) (by omega) (C₄ * (B + 1))
        refine ⟨q, ?_⟩
        have hidx : r + s * q + 1 = r + 1 + s * q := by omega
        have hle1 : h (r + s * q + 1) ≤ C₄ * (1 + h (r + s * q)) := hremU (r + s * q)
        rw [hidx] at hle1
        have hC4B : (0 : ℝ) < C₄ := by linarith
        have hgt : C₄ * (B + 1) < C₄ * (1 + h (r + s * q)) := by linarith
        have hBlt := lt_of_mul_lt_mul_left hgt hC4B.le
        linarith
  have hmono_J : ∀ i, 4 * C₁ ≤ h i → ∀ t : ℕ, h i ≤ h (i + s * J * t) := by
    intro i hi t
    induction t with
    | zero => simp
    | succ t ih =>
      have hge : 4 * C₁ ≤ h (i + s * J * t) := hi.trans ih
      have hst := hstep_double (i + s * J * t) hge
      have hidx : i + s * J * t + s * J = i + s * J * (t + 1) := by ring
      rw [hidx] at hst
      linarith [hh (i + s * J * t)]
  have htend : Tendsto h atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    let B' := max B (4 * C₁)
    have hN_r : ∀ r : Fin s, ∃ N_r : ℕ, ∀ q ≥ N_r, B' ≤ h (r.val + s * q) := by
      intro r
      obtain ⟨q₀, hq₀⟩ := hunb_class r.val r.isLt (4 * C₁)
      let seq : ℕ → ℝ := fun t => h (r.val + s * (q₀ + J * t))
      have hseq_ge : ∀ t : ℕ, 4 * C₁ ≤ seq t := fun t => by
        dsimp only [seq]
        have h1 := hmono_J (r.val + s * q₀) hq₀.le t
        have hidx : r.val + s * q₀ + s * J * t = r.val + s * (q₀ + J * t) := by ring
        exact hq₀.le.trans (hidx ▸ h1)
      have hseq_double : ∀ t : ℕ, 2 ^ t * seq 0 ≤ seq t := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          have hst := hstep_double (r.val + s * (q₀ + J * t)) (hseq_ge t)
          have hidx : r.val + s * (q₀ + J * t) + s * J = r.val + s * (q₀ + J * (t + 1)) := by ring
          rw [hidx] at hst
          have hpow : (2 : ℝ) ^ (t + 1) * seq 0 = 2 * (2 ^ t * seq 0) := by rw [pow_succ']; ring
          have h2 : 2 * (2 ^ t * seq 0) ≤ 2 * seq t := mul_le_mul_of_nonneg_left ih (by norm_num)
          dsimp only [seq] at h2 hst ⊢
          linarith
      let M_h : ℝ := (2 * C₃) ^ (s * J) * (2 * max C₃ (1 + C₄))
      have hMpos : (0 : ℝ) < M_h := by
        have : (1 : ℝ) ≤ max C₃ (1 + C₄) := le_trans hC₃ (le_max_left _ _)
        dsimp only [M_h]; positivity
      obtain ⟨T, hT⟩ : ∃ T : ℕ, M_h * (B' + 1) < 2 ^ T * seq 0 := by
        have hseq0_pos : 0 < seq 0 := by
          have h0 := hseq_ge 0
          dsimp only [seq] at h0 ⊢
          linarith [hh (r.val + s * (q₀ + J * 0))]
        have htend_seq : Tendsto (fun t : ℕ => (2 : ℝ) ^ t * seq 0) atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hseq0_pos
        exact (htend_seq.eventually (eventually_gt_atTop (M_h * (B' + 1)))).exists
      refine ⟨q₀ + J * T, fun q hq => ?_⟩
      let t : ℕ := (q - q₀) / J
      let d : ℕ := (q - q₀) % J
      have hdm : J * t + d = q - q₀ := Nat.div_add_mod (q - q₀) J
      have hd_lt : d < J := Nat.mod_lt (q - q₀) hJ_pos
      have hq_eq : q = q₀ + J * t + d := by omega
      have ht_ge : T ≤ t := (Nat.le_div_iff_mul_le hJ_pos).mpr (by rw [mul_comm]; omega)
      have hstep_d := step_iter_right hh_nn hC₃ hremL (s * d) (r.val + s * (q₀ + J * t))
      have hidx_d : r.val + s * (q₀ + J * t) + (s * d + 1) = r.val + s * q + 1 := by
        have : q₀ + J * t + d = q := by omega
        calc r.val + s * (q₀ + J * t) + (s * d + 1)
            = r.val + s * (q₀ + J * t + d) + 1 := by ring
          _ = r.val + s * q + 1 := by rw [this]
      rw [hidx_d] at hstep_d
      have hpow_d : (2 * C₃) ^ (s * d + 1) ≤ (2 * C₃) ^ (s * J) :=
        pow_le_pow_right₀ (by linarith) (Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_left hd_lt hs))
      have hn_q : 1 + h (r.val + s * q + 1) ≤ (2 * max C₃ (1 + C₄)) * (1 + h (r.val + s * q)) := by
        have hrem_q : h (r.val + s * q + 1) ≤ C₄ * (1 + h (r.val + s * q)) := hremU (r.val + s * q)
        have hm : (1 : ℝ) ≤ max C₃ (1 + C₄) := le_trans hC₃ (le_max_left _ _)
        have h1C4 : 1 + C₄ ≤ 2 * max C₃ (1 + C₄) := by
          have : 1 + C₄ ≤ max C₃ (1 + C₄) := le_max_right _ _
          linarith
        have hL : C₄ * (1 + h (r.val + s * q)) = C₄ + C₄ * h (r.val + s * q) := by ring
        have hR : (2 * max C₃ (1 + C₄)) * (1 + h (r.val + s * q)) =
            2 * max C₃ (1 + C₄) + 2 * max C₃ (1 + C₄) * h (r.val + s * q) := by ring
        rw [hL] at hrem_q; rw [hR]
        have hC4le : C₄ ≤ 2 * max C₃ (1 + C₄) := by linarith
        have hC4h : C₄ * h (r.val + s * q) ≤ 2 * max C₃ (1 + C₄) * h (r.val + s * q) :=
          mul_le_mul_of_nonneg_right hC4le (hh_nn _)
        linarith
      have h1 : 2 ^ T * seq 0 ≤ M_h * (1 + h (r.val + s * q)) := by
        calc 2 ^ T * seq 0 ≤ 2 ^ t * seq 0 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht_ge) (by linarith [hseq_ge 0])
          _ ≤ seq t := hseq_double t
          _ = h (r.val + s * (q₀ + J * t)) := rfl
          _ ≤ (2 * C₃) ^ (s * d + 1) * (1 + h (r.val + s * q + 1)) := hstep_d
          _ ≤ (2 * C₃) ^ (s * J) * ((2 * max C₃ (1 + C₄)) * (1 + h (r.val + s * q))) :=
              mul_le_mul hpow_d hn_q (by linarith [hh (r.val + s * q + 1)]) (by positivity)
          _ = M_h * (1 + h (r.val + s * q)) := by dsimp only [M_h]; ring
      have h2 := lt_of_mul_lt_mul_left (hT.trans_le h1) hMpos.le
      linarith
    choose N_r hN_r using hN_r
    let N_max : ℕ := (Finset.univ.image N_r).max' (by
      refine ⟨N_r ⟨0, hs⟩, Finset.mem_image.mpr ⟨⟨0, hs⟩, Finset.mem_univ _, rfl⟩⟩)
    refine ⟨s * N_max, fun n hn => ?_⟩
    let r : Fin s := ⟨n % s, Nat.mod_lt n hs⟩
    have hNr_le : N_r r ≤ N_max :=
      Finset.le_max' _ _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
    have hnq : N_r r ≤ n / s := by
      have hdm := Nat.div_add_mod n s
      have hml : s * N_r r ≤ s * N_max := Nat.mul_le_mul_left s hNr_le
      have hlt : n % s < s := Nat.mod_lt n hs
      have h2 : s * N_r r < s * (n / s + 1) := by
        have : s * (n / s + 1) = s * (n / s) + s := Nat.mul_add_one s (n / s)
        omega
      have h3 : N_r r < n / s + 1 := Nat.lt_of_mul_lt_mul_left h2
      omega
    have hdiv : n = r.val + s * (n / s) := by
      have hdm := Nat.div_add_mod n s
      dsimp [r]; omega
    rw [hdiv]
    exact (le_max_left B (4 * C₁)).trans (hN_r r (n / s) hnq)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend.eventually (eventually_ge_atTop (4 * C₁)))
  have hexp : ∃ J' N₀' : ℕ, 0 < J' ∧ ∀ n ≥ N₀', 2 * h n ≤ h (n + J') :=
    ⟨step, N₀, hstep_pos, fun n hn => hstep_double n (hN₀ n hn)⟩
  have hsum_step : ∀ n ≥ s,
      ∑ j ∈ Finset.range n, (1 + h j) ≤
        (n : ℝ) * (1 + C₁) + (s : ℝ) * (1 + C₁) +
          (s : ℝ) * (C₂ * (1 - η⁻¹)⁻¹) *
            ((2 * max C₃ (1 + C₄)) ^ (s + 2) * (1 + h n)) := by
    intro n hn
    let C_top : ℝ := max C₃ (1 + C₄)
    have hCtop_ge1 : 1 ≤ C_top := le_trans hC₃ (le_max_left _ _)
    have hCtop_ge1C4 : 1 + C₄ ≤ C_top := le_max_right _ _
    let K : Fin s → ℕ := fun r => if r.val < n then (n - 1 - r.val) / s + 1 else 0
    have hK_ge : ∀ r : Fin s, r.val < n →
        1 ≤ K r ∧ s * (K r - 1) + r.val < n ∧ n ≤ s * K r + r.val ∧ s * K r + r.val < n + s := by
      intro r hr
      simp only [K, hr, ↓reduceIte]
      have hdiv := Nat.div_add_mod (n - 1 - r.val) s
      have hmul_add : s * ((n - 1 - r.val) / s + 1) = s * ((n - 1 - r.val) / s) + s :=
        Nat.mul_add_one s _
      have hkm1 : (n - 1 - r.val) / s + 1 - 1 = (n - 1 - r.val) / s := Nat.add_sub_cancel _ 1
      refine ⟨Nat.succ_pos _, ?_, ?_, ?_⟩
      · rw [hkm1]; omega
      · rw [hmul_add]
        have hlt_mod : (n - 1 - r.val) % s < s := Nat.mod_lt _ hs
        omega
      · rw [hmul_add]; omega
    have hpart : ∑ j ∈ Finset.range n, (1 + h j) =
        ∑ r : Fin s, ∑ q ∈ Finset.range (K r), (1 + h (s * q + r.val)) := by
      have hsig : (∑ r : Fin s, ∑ q ∈ Finset.range (K r), (1 + h (s * q + r.val))) =
          ∑ p ∈ (Finset.univ : Finset (Fin s)).sigma (fun r => Finset.range (K r)),
            (1 + h (s * p.2 + p.1.val)) :=
        Finset.sum_sigma' (Finset.univ : Finset (Fin s)) (fun r => Finset.range (K r))
          (fun r q => 1 + h (s * q + r.val))
      rw [hsig]
      refine Finset.sum_nbij (fun j => (⟨⟨j % s, Nat.mod_lt j hs⟩, j / s⟩ : Σ _ : Fin s, ℕ))
        ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_range] at hj
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and]
        have hrm : j % s < n := lt_of_le_of_lt (Nat.mod_le j s) hj
        simp only [K, hrm, ↓reduceIte]
        have hdm := Nat.div_add_mod j s
        have hsub_le : j / s ≤ (n - 1 - j % s) / s :=
          (Nat.le_div_iff_mul_le hs).mpr (by rw [mul_comm]; omega)
        omega
      · intro j₁ _ j₂ _ heq
        have h1 : j₁ % s = j₂ % s := by
          have := congrArg (fun p : Σ _ : Fin s, ℕ => p.1.val) heq
          simpa using this
        have h2 : j₁ / s = j₂ / s := by
          have := congrArg (fun p : Σ _ : Fin s, ℕ => p.2) heq
          simpa using this
        have hdm1 := Nat.div_add_mod j₁ s
        have hdm2 := Nat.div_add_mod j₂ s
        rw [h1, h2] at hdm1
        omega
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_range] at hp
        by_cases hr : p.1.val < n
        · obtain ⟨hK1, hprev, hn_le, _⟩ := hK_ge p.1 hr
          refine ⟨s * p.2 + p.1.val, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_range]
            have h1 : p.2 ≤ K p.1 - 1 := by omega
            have h2 : s * p.2 ≤ s * (K p.1 - 1) := Nat.mul_le_mul_left s h1
            omega
          · apply Sigma.ext
            · exact Fin.ext (by
                dsimp only
                rw [mul_comm s p.2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.1.isLt])
            · exact heq_of_eq (by
                dsimp only
                rw [Nat.mul_add_div hs, Nat.div_eq_of_lt p.1.isLt, add_zero])
        · simp only [K, hr, ↓reduceIte] at hp
          exact absurd hp.2 (Nat.not_lt_zero _)
      · intro j _
        dsimp only
        rw [Nat.div_add_mod]
    rw [hpart]
    have hclass_sum : ∀ r : Fin s,
        ∑ q ∈ Finset.range (K r), (1 + h (s * q + r.val)) ≤
          (K r : ℝ) * (1 + C₁) +
            C₂ * (1 - η⁻¹)⁻¹ * ((2 * C_top) ^ (s + 2) * (1 + h n)) := by
      intro r
      by_cases hr : r.val < n
      · obtain ⟨hK1, hprev, hn_le, _⟩ := hK_ge r hr
        have hterm : ∀ q ∈ Finset.range (K r),
            1 + h (s * q + r.val) ≤
              (1 + C₁) + C₂ * η⁻¹ ^ (K r - 1 - q) * h (s * (K r - 1) + r.val) := by
          intro q hq
          rw [Finset.mem_range] at hq
          have hb := hback (s * q + r.val) (K r - 1 - q)
          have hidx : s * q + r.val + s * (K r - 1 - q) = s * (K r - 1) + r.val := by
            rw [Nat.mul_sub_left_distrib]
            have hle : s * q ≤ s * (K r - 1) := Nat.mul_le_mul_left s (by omega)
            omega
          rw [hidx] at hb
          linarith
        have hsum1 := Finset.sum_le_sum hterm
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one] at hsum1
        have hrhs : ∑ q ∈ Finset.range (K r),
            ((1 + C₁) + C₂ * η⁻¹ ^ (K r - 1 - q) * h (s * (K r - 1) + r.val)) =
            (K r : ℝ) * (1 + C₁) +
              C₂ * (∑ q ∈ Finset.range (K r), η⁻¹ ^ (K r - 1 - q)) *
                h (s * (K r - 1) + r.val) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.sum_mul, ← Finset.mul_sum]
        rw [hrhs] at hsum1
        have hgeom_rev : ∑ q ∈ Finset.range (K r), η⁻¹ ^ (K r - 1 - q) =
            ∑ t ∈ Finset.range (K r), η⁻¹ ^ t := by
          refine Finset.sum_nbij (fun q => K r - 1 - q) ?_ ?_ ?_ ?_
          · intro q hq; simp only [Finset.mem_range] at hq ⊢; omega
          · intro q₁ hq₁ q₂ hq₂ heq
            simp only [Finset.mem_coe, Finset.mem_range] at hq₁ hq₂
            dsimp only at heq
            omega
          · intro t ht
            simp only [Finset.mem_coe, Finset.mem_range] at ht
            refine ⟨K r - 1 - t, ?_, ?_⟩
            · simp only [Finset.mem_coe, Finset.mem_range]; omega
            · dsimp only; omega
          · intro _ _; rfl
        rw [hgeom_rev] at hsum1
        have hgeom := geom_inv_sum_le hη (K r)
        have hh_pos : 0 ≤ h (s * (K r - 1) + r.val) := hh_nn _
        have hterm2 : C₂ * (∑ t ∈ Finset.range (K r), η⁻¹ ^ t) * h (s * (K r - 1) + r.val) ≤
            C₂ * (1 - η⁻¹)⁻¹ * ((2 * C_top) ^ (s + 2) * (1 + h n)) := by
          have h1 : C₂ * (∑ t ∈ Finset.range (K r), η⁻¹ ^ t) ≤ C₂ * (1 - η⁻¹)⁻¹ :=
            mul_le_mul_of_nonneg_left hgeom hC₂.le
          have h2 : h (s * (K r - 1) + r.val) ≤ (2 * C_top) ^ (s + 2) * (1 + h n) := by
            have hle_n : s * (K r - 1) + r.val ≤ n := hprev.le
            let d := n - (s * (K r - 1) + r.val)
            have hd_le : d ≤ s := by
              have hmul_k : s * (K r - 1) + s = s * K r := by
                rw [← Nat.mul_add_one, Nat.sub_add_cancel hK1]
              omega
            have hiter := step_iter_right hh_nn hC₃ hremL d (s * (K r - 1) + r.val)
            have hidx' : s * (K r - 1) + r.val + (d + 1) = n + 1 := by
              calc s * (K r - 1) + r.val + (d + 1)
                  = (s * (K r - 1) + r.val + d) + 1 := by ring
                _ = n + 1 := by rw [Nat.add_sub_of_le hle_n]
            rw [hidx'] at hiter
            have hn1 : 1 + h (n + 1) ≤ C_top * (1 + h n) := by
              have hrem_n : h (n + 1) ≤ C₄ * (1 + h n) := hremU n
              have h1C4 : 1 + C₄ ≤ C_top := hCtop_ge1C4
              have hL : C₄ * (1 + h n) = C₄ + C₄ * h n := by ring
              have hR : C_top * (1 + h n) = C_top + C_top * h n := by ring
              rw [hL] at hrem_n; rw [hR]
              have hC4le : C₄ ≤ C_top := by linarith
              have hC4h : C₄ * h n ≤ C_top * h n := mul_le_mul_of_nonneg_right hC4le (hh_nn n)
              linarith
            have hprod_le : (2 * C₃) ^ (d + 1) * C_top ≤ (2 * C_top) ^ (s + 2) := by
              have h2C3_le : 2 * C₃ ≤ 2 * C_top :=
                mul_le_mul_of_nonneg_left (le_max_left C₃ (1 + C₄)) (by norm_num)
              have hA : (2 * C₃) ^ (d + 1) ≤ (2 * C_top) ^ (s + 1) :=
                (pow_le_pow_left₀ (by linarith) h2C3_le (d + 1)).trans
                  (pow_le_pow_right₀ (by linarith) (by omega))
              calc (2 * C₃) ^ (d + 1) * C_top
                  ≤ (2 * C_top) ^ (s + 1) * (2 * C_top) :=
                    mul_le_mul hA (by linarith) (by linarith) (by positivity)
                _ = (2 * C_top) ^ (s + 2) := (pow_succ (2 * C_top) (s + 1)).symm
            have hh_n_nn : 0 ≤ 1 + h n := by linarith [hh n]
            calc h (s * (K r - 1) + r.val)
                ≤ (2 * C₃) ^ (d + 1) * (1 + h (n + 1)) := hiter
              _ ≤ (2 * C₃) ^ (d + 1) * (C_top * (1 + h n)) :=
                  mul_le_mul_of_nonneg_left hn1 (pow_nonneg (by linarith) _)
              _ = ((2 * C₃) ^ (d + 1) * C_top) * (1 + h n) := by ring
              _ ≤ (2 * C_top) ^ (s + 2) * (1 + h n) :=
                  mul_le_mul_of_nonneg_right hprod_le hh_n_nn
          exact mul_le_mul h1 h2 hh_pos
            (mul_nonneg hC₂.le (inv_nonneg.mpr (by linarith [inv_lt_one_of_one_lt₀ hη])))
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        linarith
      · have hK0 : K r = 0 := by simp [K, hr]
        rw [hK0, Finset.range_zero, Finset.sum_empty]
        have h1 : 0 ≤ (K r : ℝ) * (1 + C₁) := by rw [hK0]; simp
        have h2 : 0 ≤ C₂ * (1 - η⁻¹)⁻¹ * ((2 * C_top) ^ (s + 2) * (1 + h n)) := by
          have : 0 ≤ 1 - η⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hη]
          have : 0 ≤ (2 * C_top) ^ (s + 2) := by positivity
          have : 0 ≤ 1 + h n := by linarith [hh n]
          positivity
        linarith
    have hK_sum : ∑ r : Fin s, K r ≤ n + s := by
      calc ∑ r : Fin s, K r ≤ ∑ _r : Fin s, (n / s + 1) := by
            refine Finset.sum_le_sum fun r _ => ?_
            simp only [K]
            split_ifs with hr
            · have : (n - 1 - r.val) / s ≤ n / s := Nat.div_le_div_right (by omega)
              omega
            · exact Nat.zero_le _
        _ = s * (n / s + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ n + s := by
            have hdm := Nat.div_add_mod n s
            have hml : s * (n / s + 1) = s * (n / s) + s := Nat.mul_add_one s (n / s)
            omega
    have hK_real : (∑ r : Fin s, (K r : ℝ)) ≤ (n : ℝ) + (s : ℝ) := by exact_mod_cast hK_sum
    calc ∑ r : Fin s, ∑ q ∈ Finset.range (K r), (1 + h (s * q + r.val))
        ≤ ∑ r : Fin s, ((K r : ℝ) * (1 + C₁) +
            C₂ * (1 - η⁻¹)⁻¹ * ((2 * C_top) ^ (s + 2) * (1 + h n))) :=
          Finset.sum_le_sum fun r _ => hclass_sum r
      _ = (∑ r : Fin s, (K r : ℝ)) * (1 + C₁) +
            (s : ℝ) * (C₂ * (1 - η⁻¹)⁻¹) * ((2 * C_top) ^ (s + 2) * (1 + h n)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
          ring
      _ ≤ ((n : ℝ) + (s : ℝ)) * (1 + C₁) +
            (s : ℝ) * (C₂ * (1 - η⁻¹)⁻¹) * ((2 * C_top) ^ (s + 2) * (1 + h n)) :=
          add_le_add_left (mul_le_mul_of_nonneg_right hK_real (by linarith)) _
      _ = (n : ℝ) * (1 + C₁) + (s : ℝ) * (1 + C₁) +
            (s : ℝ) * (C₂ * (1 - η⁻¹)⁻¹) * ((2 * C_top) ^ (s + 2) * (1 + h n)) := by ring
  let B_const : ℝ := (s : ℝ) * (C₂ * (1 - η⁻¹)⁻¹) * (2 * max C₃ (1 + C₄)) ^ (s + 2)
  have hB_pos : 0 < B_const := by
    have : 0 < 1 - η⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hη)
    have h2max : (0 : ℝ) < 2 * max C₃ (1 + C₄) := by
      have : (1 : ℝ) ≤ max C₃ (1 + C₄) := le_trans hC₃ (le_max_left _ _)
      linarith
    have : 0 < (2 * max C₃ (1 + C₄)) ^ (s + 2) := pow_pos h2max _
    dsimp [B_const]; positivity
  have hB_nn : 0 ≤ B_const := hB_pos.le
  let M : ℝ := 1 + 3 * B_const
  have hM_pos : 0 < M := by dsimp [M]; linarith
  let C_fac : ℝ := (2 * C₃) ^ (s * J + 1) * (4 * max C₃ (1 + C₄))
  have hCfac_pos : 0 < C_fac := by
    have h2C3 : (1 : ℝ) ≤ 2 * C₃ := by linarith
    have hm : (1 : ℝ) ≤ max C₃ (1 + C₄) := le_trans hC₃ (le_max_left _ _)
    exact mul_pos (pow_pos (by linarith) _) (by linarith)
  let A_exp : ℝ := 2 * (step : ℝ) * (1 + C₁) / (B_const / C_fac)
  obtain ⟨Q_exp, hQ_exp⟩ := exists_mul_le_two_pow A_exp
  let N_big : ℕ := max i₀ (i₀ + step * Q_exp)
  let R_const : ℝ := 2 * ((i₀ + s + step : ℕ) * (1 + C₁)) / B_const + 1
  obtain ⟨N₂, hN₂⟩ := (htend.eventually (eventually_ge_atTop R_const)).exists_forall_of_atTop
  refine ⟨htend, hexp, M, hM_pos, max (max N_big s) N₂, fun n hn => ?_⟩
  have hn_ms : max N_big s ≤ n := (le_max_left _ _).trans hn
  have hn_big : N_big ≤ n := (le_max_left _ _).trans hn_ms
  have hn_i0 : i₀ ≤ n := (le_max_left _ _).trans hn_big
  have hn_Nbig2 : i₀ + step * Q_exp ≤ n := (le_max_right _ _).trans hn_big
  have hn_s : s ≤ n := (le_max_right _ _).trans hn_ms
  have hn_N₂ : N₂ ≤ n := (le_max_right _ _).trans hn
  have hlin_le : (n : ℝ) * (1 + C₁) + (s : ℝ) * (1 + C₁) ≤ B_const * h n := by
    let q : ℕ := (n - i₀) / step
    let r : ℕ := (n - i₀) % step
    have hdm : step * q + r = n - i₀ := Nat.div_add_mod (n - i₀) step
    have hr_lt : r < step := Nat.mod_lt (n - i₀) hstep_pos
    have hn_eq : n = i₀ + step * q + r := by omega
    have hq_ge : Q_exp ≤ q := (Nat.le_div_iff_mul_le hstep_pos).mpr (by rw [mul_comm]; omega)
    have h2q_le : A_exp * (q : ℝ) ≤ (2 : ℝ) ^ q * h i₀ := by
      have h1 : A_exp * (q : ℝ) ≤ (2 : ℝ) ^ q := hQ_exp q hq_ge
      have h2 : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ q * h i₀ := le_mul_of_one_le_right (by positivity) (hh i₀)
      exact h1.trans h2
    have h2q_hn : (2 : ℝ) ^ q * h i₀ ≤ C_fac * h n := by
      have hA : (2 : ℝ) ^ q * h i₀ ≤ h (i₀ + step * q) := hdouble_seq q
      have hstep_r := step_iter_right hh_nn hC₃ hremL r (i₀ + step * q)
      have hidx_r : i₀ + step * q + (r + 1) = n + 1 := by omega
      rw [hidx_r] at hstep_r
      have hpow_r : (2 * C₃) ^ (r + 1) ≤ (2 * C₃) ^ (s * J + 1) :=
        pow_le_pow_right₀ (by linarith) (by dsimp only [step] at hr_lt; omega)
      have hn1 : 1 + h (n + 1) ≤ (4 * max C₃ (1 + C₄)) * h n := by
        have hrem_n : h (n + 1) ≤ C₄ * (1 + h n) := hremU n
        have hm : (1 : ℝ) ≤ max C₃ (1 + C₄) := le_trans hC₃ (le_max_left _ _)
        have h1C4 : 1 + C₄ ≤ 2 * max C₃ (1 + C₄) := by
          have : 1 + C₄ ≤ max C₃ (1 + C₄) := le_max_right _ _
          linarith
        have hstep1 : 1 + h (n + 1) ≤ (1 + C₄) * (1 + h n) := by
          have hnn : 0 ≤ h n := hh_nn n
          have hmul_L : C₄ * (1 + h n) = C₄ + C₄ * h n := by ring
          have hmul_R : (1 + C₄) * (1 + h n) = 1 + C₄ * (1 + h n) + h n := by ring
          linarith
        have hstep2 : (1 + C₄) * (1 + h n) ≤ (2 * max C₃ (1 + C₄)) * (1 + h n) :=
          mul_le_mul_of_nonneg_right h1C4 (by linarith [hh n])
        have hstep3 : (2 * max C₃ (1 + C₄)) * (1 + h n) ≤ (2 * max C₃ (1 + C₄)) * (2 * h n) :=
          mul_le_mul_of_nonneg_left (by linarith [hh n]) (by linarith)
        linarith
      have hB : h (i₀ + step * q) ≤
          (2 * C₃) ^ (s * J + 1) * ((4 * max C₃ (1 + C₄)) * h n) :=
        hstep_r.trans (mul_le_mul hpow_r hn1 (by linarith [hh (n + 1)]) (by positivity))
      exact hA.trans (hB.trans_eq (by dsimp only [C_fac]; ring))
    have hq_div : (step : ℝ) * (1 + C₁) * (q : ℝ) ≤ (B_const / 2) * h n := by
      have hpos2C : 0 < B_const / (2 * C_fac) := div_pos hB_pos (by linarith)
      have hmul := mul_le_mul_of_nonneg_right (h2q_le.trans h2q_hn) hpos2C.le
      have hL : A_exp * (q : ℝ) * (B_const / (2 * C_fac)) = (step : ℝ) * (1 + C₁) * (q : ℝ) := by
        dsimp only [A_exp]
        have hne1 : B_const / C_fac ≠ 0 := (div_pos hB_pos hCfac_pos).ne'
        have hne2 : C_fac ≠ 0 := hCfac_pos.ne'
        field_simp [hne1, hne2]
      have hR : C_fac * h n * (B_const / (2 * C_fac)) = (B_const / 2) * h n := by
        have hne2 : C_fac ≠ 0 := hCfac_pos.ne'
        field_simp [hne2]
      rw [hL, hR] at hmul
      exact hmul
    have hNbig_R : R_const ≤ h n := hN₂ n hn_N₂
    have hsplit_n : (n : ℝ) * (1 + C₁) + (s : ℝ) * (1 + C₁) =
        ((i₀ + s + r : ℕ) : ℝ) * (1 + C₁) + (step : ℝ) * (1 + C₁) * (q : ℝ) := by
      have hnat : n + s = (i₀ + s + r) + step * q := by omega
      have hcast : (n : ℝ) + (s : ℝ) = ((i₀ + s + r + step * q : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [← add_mul, hcast]; push_cast; ring
    have hr_le : i₀ + s + r ≤ i₀ + s + step := by omega
    have hr_real : ((i₀ + s + r : ℕ) : ℝ) * (1 + C₁) ≤ ((i₀ + s + step : ℕ) : ℝ) * (1 + C₁) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hr_le) (by linarith)
    have h1 : 2 * (((i₀ + s + step : ℕ) : ℝ) * (1 + C₁)) / B_const ≤ h n := by
      dsimp only [R_const] at hNbig_R; linarith
    have h2 : (B_const / 2) * (2 * (((i₀ + s + step : ℕ) : ℝ) * (1 + C₁)) / B_const) ≤
        (B_const / 2) * h n :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (B_const / 2) * (2 * (((i₀ + s + step : ℕ) : ℝ) * (1 + C₁)) / B_const) =
        ((i₀ + s + step : ℕ) : ℝ) * (1 + C₁) := by
      have hne : B_const ≠ 0 := hB_pos.ne'
      field_simp [hne]
    rw [hsplit_n]
    rw [h3] at h2
    linarith
  have hsum := hsum_step n hn_s
  have h1 : (s : ℝ) * (C₂ * (1 - η⁻¹)⁻¹) *
      ((2 * max C₃ (1 + C₄)) ^ (s + 2) * (1 + h n)) = B_const * (1 + h n) := by
    dsimp [B_const]; ring
  rw [h1] at hsum
  have hhn1 : 1 ≤ h n := hh n
  have h2 : B_const * (1 + h n) = B_const + B_const * h n := by ring
  have h3 : B_const ≤ B_const * h n := le_mul_of_one_le_right hB_nn hhn1
  have hfinal : ∑ j ∈ Finset.range n, (1 + h j) ≤ M * h n := by
    rw [h2] at hsum
    have h4 : M * h n = h n + 3 * (B_const * h n) := by dsimp only [M]; ring
    calc ∑ j ∈ Finset.range n, (1 + h j)
        ≤ (n : ℝ) * (1 + C₁) + (s : ℝ) * (1 + C₁) + (B_const + B_const * h n) := hsum
      _ ≤ B_const * h n + (B_const * h n + B_const * h n) := by linarith [hlin_le, h3]
      _ ≤ h n + 3 * (B_const * h n) := by linarith [hh_nn n]
      _ = M * h n := h4.symm
  exact hfinal

/-- Combined corollary (`eq:sumheight` directly from `eq:expand` + `DML.Sparse` + remainder bounds). -/
theorem sum_height_of_sparse_steps {E : ℕ → Prop} (hE : DML.Sparse E) {s : ℕ} (hs : 0 < s)
    {h : ℕ → ℝ} (hh : ∀ i, 1 ≤ h i) {θ c C : ℝ} (hθ : 1 < θ) (hc : 0 < c) (hC : 0 ≤ C)
    (hstep : ∀ i, (if E i then c else θ) * h i - C ≤ h (i + s))
    {C₃ C₄ : ℝ} (hC₃ : 1 ≤ C₃) (hC₄ : 1 ≤ C₄)
    (hremL : ∀ i, h i ≤ C₃ * (1 + h (i + 1)))
    (hremU : ∀ i, h (i + 1) ≤ C₄ * (1 + h i))
    (hunb : ¬ BddAbove (Set.range h)) :
    Tendsto h atTop atTop ∧
      ∃ M : ℝ, 0 < M ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁,
        ∑ j ∈ Finset.range n, (1 + h j) ≤ M * h n := by
  obtain ⟨C₁, C₂, η, hC₁, hC₂, hη, hback⟩ :=
    backward_geometric_height_bound hE hs (fun i => by linarith [hh i]) hθ hc hC hstep
  obtain ⟨htend, _, M, hM, N₁, hsum⟩ :=
    exponential_growth_and_sum_height hh hs hC₁ hC₂ hη hback hC₃ hC₄ hremL hremU hunb
  exact ⟨htend, M, hM, N₁, hsum⟩

/-! ### Part 2: Algebraic nonvanishing via radix substitution (`lem:specialize` core) -/

/-- Base-`B` uniqueness: if `m₁ i < B` and `m₂ i < B` for all `i : Fin r`, then
`∑ i, m₁ i * B ^ i.val = ∑ i, m₂ i * B ^ i.val` implies `m₁ = m₂`. -/
private lemma radix_sum_injective {r B : ℕ} (hB : 1 < B) :
    Function.Injective (fun m : {m : Fin r → ℕ // ∀ i, m i < B} =>
      ∑ i : Fin r, m.val i * B ^ i.val) := by
  have hpos : ∀ k : ℕ, 0 < B ^ k := fun k => pow_pos (by omega) k
  have hgeom : ∀ m : ℕ, ∑ i : Fin m, (B - 1) * B ^ i.val = B ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ k ihk =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ihk]
      have hpk : 1 ≤ B ^ k := Nat.one_le_pow k B (by omega)
      have hle : B ^ k ≤ B * B ^ k := Nat.le_mul_of_pos_left _ (by omega)
      rw [Nat.sub_mul, one_mul, pow_succ']
      omega
  suffices ∀ n : ℕ, ∀ f g : Fin n → ℕ, (∀ i, f i < B) → (∀ i, g i < B) →
      ∑ i : Fin n, f i * B ^ i.val = ∑ i : Fin n, g i * B ^ i.val → f = g by
    intro m₁ m₂ heq
    apply Subtype.ext
    exact this r m₁.val m₂.val m₁.property m₂.property heq
  intro n
  induction n with
  | zero => intro f g _ _ _; funext i; exact Fin.elim0 i
  | succ n ih =>
    intro f g hf hg heq
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at heq
    simp only [Fin.val_castSucc, Fin.val_last] at heq
    have hf0 : f (Fin.last n) = g (Fin.last n) := by
      by_contra hne
      wlog hlt : f (Fin.last n) < g (Fin.last n) generalizing f g
      · exact this g f hg hf heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
      have hsum_lt : ∑ i : Fin n, f i.castSucc * B ^ i.val < B ^ n := by
        have hle : ∑ i : Fin n, f i.castSucc * B ^ i.val ≤ ∑ i : Fin n, (B - 1) * B ^ i.val := by
          refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ ?_
          have := hf i.castSucc; omega
        rw [hgeom n] at hle
        have := hpos n
        omega
      have hmul : B ^ n ≤ (g (Fin.last n) - f (Fin.last n)) * B ^ n :=
        Nat.le_mul_of_pos_left _ (by omega)
      have h2 : (g (Fin.last n) - f (Fin.last n)) * B ^ n =
          g (Fin.last n) * B ^ n - f (Fin.last n) * B ^ n := Nat.mul_sub_right_distrib _ _ _
      have h3 : f (Fin.last n) * B ^ n < g (Fin.last n) * B ^ n :=
        Nat.mul_lt_mul_of_pos_right hlt (hpos n)
      omega
    have hsum_eq : ∑ i : Fin n, f i.castSucc * B ^ i.val =
        ∑ i : Fin n, g i.castSucc * B ^ i.val := by
      rw [hf0] at heq; omega
    have hpre := ih (fun i => f i.castSucc) (fun i => g i.castSucc)
      (fun i => hf i.castSucc) (fun i => hg i.castSucc) hsum_eq
    funext i
    refine Fin.lastCases hf0 (fun j => congrFun hpre j) i

/-- Over a number field `k`, `X^p - 2` is irreducible over `ℚ` for every prime `p`,
giving an element `α` in `AlgebraicClosure k` with `[k(α) : k] > D`. -/
private lemma exists_alg_large_degree (k : Type) [Field k] [NumberField k] (D : ℕ) :
    ∃ α : AlgebraicClosure k, D < Module.finrank k (IntermediateField.adjoin k ({α} : Set (AlgebraicClosure k))) := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (Module.finrank ℚ k * (D + 1) + 1)
  have hp_gt_two : 2 ≤ p := hp_prime.two_le
  have hp_pos : 0 < p := hp_prime.pos
  let f : Polynomial ℤ := Polynomial.X ^ p - Polynomial.C 2
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C (2 : ℤ) hp_pos.ne'
  have hf_deg : f.natDegree = p := Polynomial.natDegree_X_pow_sub_C
  have hf_irred : Irreducible f := by
    let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
    have h2_prime : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
    have hP_prime : P.IsPrime :=
      (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr h2_prime
    refine Polynomial.irreducible_of_eisenstein_criterion hP_prime ?_ ?_ ?_ ?_ hf_monic.isPrimitive
    · rw [hf_monic.leadingCoeff]
      intro h
      have : (2 : ℤ) ∣ 1 := Ideal.mem_span_singleton.mp h
      omega
    · intro n hn
      rw [Polynomial.degree_eq_natDegree hf_monic.ne_zero, Nat.cast_lt, hf_deg] at hn
      rw [Ideal.mem_span_singleton]
      dsimp [f]
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      by_cases h0 : n = 0
      · simp [h0, show (0 : ℕ) ≠ p by omega]
      · simp [h0, show n ≠ p by omega]
    · rw [Polynomial.degree_eq_natDegree hf_monic.ne_zero, Nat.cast_pos, hf_deg]; omega
    · intro hmem
      have hP2_le : P ^ 2 ≤ Ideal.span {(4 : ℤ)} := by
        rw [sq]
        refine Ideal.mul_le.mpr fun a ha b hb => ?_
        obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton.mp ha
        obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hb
        rw [Ideal.mem_span_singleton]
        exact ⟨x * y, by ring⟩
      have h4 : (4 : ℤ) ∣ f.coeff 0 := Ideal.mem_span_singleton.mp (hP2_le hmem)
      dsimp [f] at h4
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C] at h4
      simp only [show (0 : ℕ) ≠ p by omega, ↓reduceIte, zero_sub] at h4
      omega
  let fQ : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  have hfQ_monic : fQ.Monic := hf_monic.map _
  have hfQ_irred : Irreducible fQ :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf_monic.isPrimitive).mp hf_irred
  have hfQ_deg : fQ.natDegree = p := by
    rw [Polynomial.natDegree_map_eq_of_injective Rat.intCast_injective, hf_deg]
  let ι : ℚ →+* AlgebraicClosure k := (algebraMap k (AlgebraicClosure k)).comp (algebraMap ℚ k)
  let fAC : Polynomial (AlgebraicClosure k) := fQ.map ι
  have hfAC_deg : fAC.natDegree = p := by
    rw [Polynomial.natDegree_map_eq_of_injective ι.injective, hfQ_deg]
  have hfAC_deg_ne : fAC.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hfAC_deg; omega)]
    rw [hfAC_deg]; exact_mod_cast hp_pos.ne'
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root fAC hfAC_deg_ne
  have hfQ_eval : Polynomial.eval₂ ι α fQ = 0 := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hα_root
    exact hα_root
  have hα_int_Q : IsIntegral ℚ α := by
    refine ⟨fQ, hfQ_monic, ?_⟩
    change Polynomial.eval₂ (algebraMap ℚ (AlgebraicClosure k)) α fQ = 0
    have hι_eq : algebraMap ℚ (AlgebraicClosure k) = ι := by ext x; rfl
    rw [hι_eq]
    exact hfQ_eval
  have hmin_eval : Polynomial.eval₂ ι α (minpoly ℚ α) = 0 := by
    have h1 := minpoly.aeval ℚ α
    rw [Polynomial.aeval_def] at h1
    have hι_eq : algebraMap ℚ (AlgebraicClosure k) = ι := by ext x; rfl
    rw [hι_eq] at h1
    exact h1
  have hmin_irred : Irreducible (minpoly ℚ α) := minpoly.irreducible hα_int_Q
  have hfQ_dvd_min : fQ ∣ minpoly ℚ α := by
    let g := EuclideanDomain.gcd fQ (minpoly ℚ α)
    obtain ⟨w, hw⟩ := EuclideanDomain.gcd_dvd_left fQ (minpoly ℚ α)
    have hg_not_unit : ¬ IsUnit g := by
      intro hunit
      have hbez : g = fQ * EuclideanDomain.gcdA fQ (minpoly ℚ α) +
          minpoly ℚ α * EuclideanDomain.gcdB fQ (minpoly ℚ α) :=
        EuclideanDomain.gcd_eq_gcd_ab fQ (minpoly ℚ α)
      have hg0 : Polynomial.eval₂ ι α g = 0 := by
        rw [hbez, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
          hfQ_eval, hmin_eval, zero_mul, zero_mul, add_zero]
      obtain ⟨u, hu⟩ := hunit.exists_right_inv
      have hu_eval := congrArg (Polynomial.eval₂ ι α) hu
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_one, hg0, zero_mul] at hu_eval
      norm_num at hu_eval
    have hwu : IsUnit w := (hfQ_irred.isUnit_or_isUnit hw).resolve_left hg_not_unit
    obtain ⟨w', hw'⟩ := hwu.exists_right_inv
    have hfQ_dvd_g : fQ ∣ g := ⟨w', by rw [hw, mul_assoc, hw', mul_one]⟩
    exact hfQ_dvd_g.trans (EuclideanDomain.gcd_dvd_right fQ (minpoly ℚ α))
  have hmin_eq_fQ : minpoly ℚ α = fQ := by
    obtain ⟨u, hu⟩ := hfQ_dvd_min
    rcases hmin_irred.isUnit_or_isUnit hu with hfu | hu_unit
    · exact (hfQ_irred.not_isUnit hfu).elim
    · have hu_deg : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu_unit
      have hu_eq : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu_deg
      have h1 : (minpoly ℚ α).leadingCoeff = fQ.leadingCoeff * u.coeff 0 := by
        conv_lhs => rw [hu, hu_eq]
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      have hmin_monic : (minpoly ℚ α).Monic := minpoly.monic hα_int_Q
      rw [hmin_monic.leadingCoeff, hfQ_monic.leadingCoeff, one_mul] at h1
      have hu1 : u = 1 := by rw [hu_eq, ← h1, map_one]
      rw [hu, hu1, mul_one]
  have hmin_deg_Q : (minpoly ℚ α).natDegree = p := by
    rw [hmin_eq_fQ, hfQ_deg]
  let Qα : IntermediateField ℚ (AlgebraicClosure k) := IntermediateField.adjoin ℚ {α}
  let kα : IntermediateField k (AlgebraicClosure k) := IntermediateField.adjoin k {α}
  have hsub : Qα ≤ kα.restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact IntermediateField.subset_adjoin k ({α} : Set (AlgebraicClosure k)) rfl
  have hα_int_k : IsIntegral k α := Algebra.IsIntegral.isIntegral α
  have hfin_k : Module.Finite k kα := (IntermediateField.adjoin.powerBasis hα_int_k).finite
  have htower_inst : IsScalarTower ℚ k kα := IsScalarTower.of_algebraMap_eq (fun x => by simp)
  have hfin_Q : Module.Finite ℚ (kα.restrictScalars ℚ) :=
    @Module.Finite.trans ℚ k kα _ _ _ _ _ _ htower_inst inferInstance hfin_k
  have hle_fin : Module.finrank ℚ Qα ≤ Module.finrank ℚ (kα.restrictScalars ℚ) := by
    have hinj : Function.Injective (IntermediateField.inclusion hsub).toLinearMap :=
      (IntermediateField.inclusion hsub).injective
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hQα_rank : Module.finrank ℚ Qα = p := by
    rw [IntermediateField.adjoin.finrank hα_int_Q, hmin_deg_Q]
  have hkα_rank : Module.finrank k kα = (minpoly k α).natDegree :=
    IntermediateField.adjoin.finrank hα_int_k
  have htower : Module.finrank ℚ k * Module.finrank k kα =
      Module.finrank ℚ (kα.restrictScalars ℚ) :=
    @Module.finrank_mul_finrank ℚ k kα _ _ _ _ _ _ htower_inst _ _ _ _
  have hgt : Module.finrank ℚ k * (D + 1) < Module.finrank ℚ k * Module.finrank k kα := by
    have h1 : Module.finrank ℚ k * (D + 1) < p := hp_ge
    have h2 : p ≤ Module.finrank ℚ (kα.restrictScalars ℚ) := hQα_rank ▸ hle_fin
    omega
  have hD_lt : D + 1 < Module.finrank k kα := Nat.lt_of_mul_lt_mul_left hgt
  exact ⟨α, hkα_rank ▸ (by omega)⟩

private lemma pow_sum_fin {α : Type*} [CommMonoid α] {ι : Type*} (s : Finset ι) (a : α)
    (f : ι → ℕ) : a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, pow_add, ih]

/-- **Algebraic nonvanishing via radix power substitution** (`main.tex` lines 3850–3856):
For any number field `k` and nonzero polynomial `Q ∈ k[X₀, ..., X_{r-1}]`, there exists an
algebraic tuple `a : Fin r → AlgebraicClosure k` such that `MvPolynomial.aeval a Q ≠ 0`. -/
theorem exists_algebraic_nonvanishing (k : Type) [Field k] [NumberField k] {r : ℕ}
    {Q : MvPolynomial (Fin r) k} (hQ : Q ≠ 0) :
    ∃ a : Fin r → AlgebraicClosure k, MvPolynomial.aeval a Q ≠ 0 := by
  classical
  let B : ℕ := Q.totalDegree + 2
  have hB_gt : 1 < B := by
    dsimp [B]
    exact Nat.succ_lt_succ (Nat.succ_pos Q.totalDegree)
  let weight : (Fin r →₀ ℕ) → ℕ := fun m => ∑ i : Fin r, m i * B ^ i.val
  let q : Polynomial k := MvPolynomial.aeval (fun i : Fin r => Polynomial.X ^ (B ^ i.val)) Q
  have hq_eq : q = ∑ m ∈ Q.support, Polynomial.C (Q.coeff m) * Polynomial.X ^ (weight m) := by
    change MvPolynomial.aeval (fun i : Fin r => Polynomial.X ^ (B ^ i.val)) Q = _
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.algebraMap_eq]

    congr 1
    dsimp only [weight]
    rw [pow_sum_fin]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm (B ^ i.val) (m i)]
  have hq_ne : q ≠ 0 := by
    obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hQ
    have hcoeff_lt : ∀ m ∈ Q.support, ∀ i : Fin r, m i < B := by
      intro m hm i
      have h1 : m i ≤ m.sum (fun _ e => e) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 : m.sum (fun _ e => e) ≤ Q.totalDegree := MvPolynomial.le_totalDegree hm
      omega
    have hweight_inj : ∀ m₁ ∈ Q.support, ∀ m₂ ∈ Q.support, weight m₁ = weight m₂ → m₁ = m₂ := by
      intro m₁ hm₁ m₂ hm₂ heq
      have h1 := radix_sum_injective hB_gt
        (a₁ := ⟨fun i => m₁ i, hcoeff_lt m₁ hm₁⟩)
        (a₂ := ⟨fun i => m₂ i, hcoeff_lt m₂ hm₂⟩) heq
      exact Finsupp.ext (congrFun (congrArg Subtype.val h1))
    have hcoeff_eq : q.coeff (weight m₀) = Q.coeff m₀ := by
      rw [hq_eq, Polynomial.finsetSum_coeff]
      have hterm : ∀ m ∈ Q.support,
          (Polynomial.C (Q.coeff m) * Polynomial.X ^ (weight m)).coeff (weight m₀) =
            if m = m₀ then Q.coeff m else 0 := by
        intro m hm
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases h : m = m₀
        · subst h; simp
        · have hne : weight m₀ ≠ weight m := fun heq => h (hweight_inj m hm m₀ hm₀ heq.symm)
          simp [h, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [hm₀]
    intro hq0
    have h0 : q.coeff (weight m₀) = 0 := by rw [hq0, Polynomial.coeff_zero]
    rw [hcoeff_eq] at h0
    exact MvPolynomial.mem_support_iff.mp hm₀ h0
  obtain ⟨α, hα_deg⟩ := exists_alg_large_degree k q.natDegree
  refine ⟨fun i => α ^ (B ^ i.val), ?_⟩
  have hev_eq : MvPolynomial.aeval (fun i : Fin r => α ^ (B ^ i.val)) Q =
      Polynomial.aeval α q := by
    conv_lhs => rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    conv_rhs => rw [hq_eq, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    congr 1
    dsimp only [weight]
    rw [pow_sum_fin]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm (B ^ i.val) (m i)]
  rw [hev_eq]
  intro hzero
  have hα_int_k : IsIntegral k α := Algebra.IsIntegral.isIntegral α
  have hdvd : minpoly k α ∣ q := minpoly.dvd k α hzero
  have hle := Polynomial.natDegree_le_of_dvd hdvd hq_ne
  have hmin_deg : (minpoly k α).natDegree =
      Module.finrank k (IntermediateField.adjoin k ({α} : Set (AlgebraicClosure k))) :=
    (IntermediateField.adjoin.finrank hα_int_k).symm
  omega

end DML.ChoosingReductionCycle

/-! ### Part 3: Number-field specialization preserving finitely many nonzero elements (`lem:specialize`) -/

namespace DML.HeightGrowth
section NumberFieldSpecialization

/-- **Closed-point number-field specialization avoiding finitely many nonzero elements**
(core algebraic step of `lem:specialize`, `main.tex` lines 3824–3857).

Given a number field `k`, an arbitrary field extension `K / k` (of arbitrary finite or positive
transcendence degree, covering geometric function fields `k(Z)`), a finite-type `k`-subalgebra
`R : Subalgebra k K`, and a finite set `W : Finset K` of nonzero elements in `R` (encoding a
prescribed nonempty Zariski open, orbit distinctness `x_i - x_j`, orbit step denominators, and
avoidance of finitely many closed conditions), there exist a number field `k' / k` and a
`k`-algebra homomorphism `ev : R →ₐ[k] k'` such that `ev ⟨w, hW_mem w hw⟩ ≠ 0` for all `w ∈ W`. -/
theorem exists_numberField_specialization {k K : Type} [Field k] [NumberField k]
    [Field K] [Algebra k K] (R : Subalgebra k K) [Algebra.FiniteType k R]
    (W : Finset K) (hW_ne : ∀ w ∈ W, w ≠ 0) (hW_mem : ∀ w ∈ W, w ∈ R) :
    ∃ (k' : Type) (_ : Field k') (_ : Algebra k k') (_ : NumberField k') (ev : R →ₐ[k] k'),
      ∀ (w : K) (hw : w ∈ W), ev ⟨w, hW_mem w hw⟩ ≠ 0 := by
  classical
  let P : K := ∏ w ∈ W, w
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr hW_ne
  let R' : Subalgebra k K := Algebra.adjoin k (insert P⁻¹ (R : Set K))
  have hR_le_R' : R ≤ R' := fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
  have hR'_ft : Algebra.FiniteType k R' := by
    obtain ⟨sR, hsR⟩ := Algebra.FiniteType.out (R := k) (A := R)
    let s' : Finset K := insert P⁻¹ (sR.image Subtype.val)
    have hR'_eq : R' = Algebra.adjoin k (s' : Set K) := by
      apply le_antisymm
      · refine Algebra.adjoin_le fun x hx => ?_
        rcases Set.mem_insert_iff.mp hx with rfl | hxR
        · exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self P⁻¹ _))
        · have hx_top : (⟨x, hxR⟩ : R) ∈ (⊤ : Subalgebra k R) := trivial
          rw [← hsR] at hx_top
          refine Algebra.adjoin_induction
            (p := fun (y : R) _ => (y : K) ∈ Algebra.adjoin k (s' : Set K))
            ?_ ?_ ?_ ?_ hx_top
          · intro y hy
            exact Algebra.subset_adjoin
              (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))))
          · intro r
            have : ((algebraMap k R r : R) : K) = algebraMap k K r := rfl
            rw [this]
            exact Subalgebra.algebraMap_mem _ r
          · intro a b _ _ ha hb; exact Subalgebra.add_mem _ ha hb
          · intro a b _ _ ha hb; exact Subalgebra.mul_mem _ ha hb
      · refine Algebra.adjoin_le fun x hx => ?_
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxs
        · exact Algebra.subset_adjoin (Set.mem_insert _ _)
        · rcases Finset.mem_image.mp (Finset.mem_coe.mp hxs) with ⟨y, _, rfl⟩
          exact hR_le_R' y.2
    rw [hR'_eq]
    exact Algebra.FiniteType.adjoin_of_finite s'.finite_toSet
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal R'
  let k' : Type := R' ⧸ 𝔪
  let _ : Field k' := Ideal.Quotient.field 𝔪
  have : Algebra.FiniteType k k' :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k 𝔪) Ideal.Quotient.mk_surjective
  have : Module.Finite k k' := finite_of_finite_type_of_isJacobsonRing k k'
  have hcz : CharZero k' := ⟨fun {n m} h => by
    have h1 : algebraMap k k' (n : k) = algebraMap k k' (m : k) := by
      rw [map_natCast, map_natCast]; exact h
    exact Nat.cast_injective (RingHom.injective (algebraMap k k') h1)⟩
  have hfinQ : FiniteDimensional ℚ k' :=
    haveI : CharZero k' := hcz
    Module.Finite.trans k k'
  have hNF : NumberField k' :=
    haveI : CharZero k' := hcz
    @NumberField.mk k' _ hcz hfinQ
  let incl : R →ₐ[k] R' := Subalgebra.inclusion hR_le_R'
  let ev : R →ₐ[k] k' := (Ideal.Quotient.mkₐ k 𝔪).comp incl
  refine ⟨k', inferInstance, inferInstance, hNF, ev, ?_⟩
  intro w hw
  let wR : R := ⟨w, hW_mem w hw⟩
  let Q : R := ⟨∏ x ∈ W.erase w, x,
    Subalgebra.prod_mem R (fun x hx => hW_mem x (Finset.mem_of_mem_erase hx))⟩
  let Pinv : R' := ⟨P⁻¹, Algebra.subset_adjoin (Set.mem_insert P⁻¹ _)⟩
  have hunit : ev wR * Ideal.Quotient.mkₐ k 𝔪 (incl Q) *
      Ideal.Quotient.mkₐ k 𝔪 Pinv = 1 := by
    have h1 : wR * Q = ⟨P, Subalgebra.prod_mem R hW_mem⟩ := by
      apply Subtype.ext
      exact Finset.mul_prod_erase W id hw
    have h2 : (⟨P, Subalgebra.prod_mem R' (fun x hx => hR_le_R' (hW_mem x hx))⟩ : R') * Pinv = 1 := by
      apply Subtype.ext
      exact mul_inv_cancel₀ hP_ne
    have hmul_mk : ∀ a b : R', Ideal.Quotient.mkₐ k 𝔪 (a * b) =
        Ideal.Quotient.mkₐ k 𝔪 a * Ideal.Quotient.mkₐ k 𝔪 b :=
      fun a b => map_mul (Ideal.Quotient.mkₐ k 𝔪).toRingHom a b
    have h1' : incl wR * incl Q = incl ⟨P, Subalgebra.prod_mem R hW_mem⟩ := by
      rw [← map_mul]; exact congrArg incl h1
    calc ev wR * Ideal.Quotient.mkₐ k 𝔪 (incl Q) * Ideal.Quotient.mkₐ k 𝔪 Pinv
        = Ideal.Quotient.mkₐ k 𝔪 (incl wR * incl Q * Pinv) := by
            dsimp only [ev, AlgHom.comp_apply]; rw [hmul_mk, hmul_mk]
      _ = Ideal.Quotient.mkₐ k 𝔪 (incl (wR * Q) * Pinv) :=
            congrArg (Ideal.Quotient.mkₐ k 𝔪) (congrArg (· * Pinv) (map_mul incl wR Q).symm)
      _ = Ideal.Quotient.mkₐ k 𝔪 (incl ⟨P, Subalgebra.prod_mem R hW_mem⟩ * Pinv) :=
            congrArg (Ideal.Quotient.mkₐ k 𝔪) (congrArg (· * Pinv) (congrArg incl h1))
      _ = Ideal.Quotient.mkₐ k 𝔪 1 := congrArg (Ideal.Quotient.mkₐ k 𝔪) h2
      _ = 1 := map_one _
  intro hzero
  rw [hzero, zero_mul, zero_mul] at hunit
  exact zero_ne_one hunit

open Classical in
/-- Convenience wrapper for `exists_numberField_specialization` taking a finite generating set
`G : Finset K` and specializing `Algebra.adjoin k ((G ∪ W) : Set K) →ₐ[k] k'`. -/
theorem exists_numberField_specialization_finset {k K : Type} [Field k] [NumberField k]
    [Field K] [Algebra k K] (G W : Finset K) (hW_ne : ∀ w ∈ W, w ≠ 0) :
    let R : Subalgebra k K := Algebra.adjoin k ((G ∪ W : Finset K) : Set K)
    ∃ (k' : Type) (_ : Field k') (_ : Algebra k k') (_ : NumberField k') (ev : R →ₐ[k] k'),
      ∀ (w : K) (hw : w ∈ W),
        ev ⟨w, Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_right G hw))⟩ ≠ 0 := by
  let R : Subalgebra k K := Algebra.adjoin k ((G ∪ W : Finset K) : Set K)
  have : Algebra.FiniteType k R := Algebra.FiniteType.adjoin_of_finite (G ∪ W).finite_toSet
  exact exists_numberField_specialization R W hW_ne
    (fun w hw => Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_right G hw)))

end NumberFieldSpecialization

/-! ### Part 4: `eq:sumheight` via Northcott and full `lem:specialize` -/

/-- From Northcott's finiteness property (`{x : α | h x ≤ B}.Finite` for every `B : ℝ`), an
injective orbit `orbit : ℕ → α`, and the one-step height upper bound
`h (orbit (n + 1)) ≤ C₄ * (1 + h (orbit n))`, the height sequence `h ∘ orbit` is unbounded above. -/
theorem unbounded_of_northcott {α : Type*} (h : α → ℝ) (orbit : ℕ → α)
    (hinj : Function.Injective orbit)
    (hnorth : ∀ B : ℝ, {x : α | h x ≤ B}.Finite)
    {C₄ : ℝ} (hC₄ : 1 ≤ C₄) (hstep : ∀ n : ℕ, h (orbit (n + 1)) ≤ C₄ * (1 + h (orbit n))) :
    ¬ BddAbove (Set.range (fun n => h (orbit n))) := by
  classical
  rintro ⟨B, hB⟩
  have hstep_all : ∀ n : ℕ, h (orbit n) ≤ max B (C₄ * (1 + max B 0)) := by
    intro n
    cases n with
    | zero => exact le_trans (hB ⟨0, rfl⟩) (le_max_left _ _)
    | succ m =>
      have hm : h (orbit m) ≤ max B 0 := le_trans (hB ⟨m, rfl⟩) (le_max_left _ _)
      calc h (orbit (m + 1)) ≤ C₄ * (1 + h (orbit m)) := hstep m
        _ ≤ C₄ * (1 + max B 0) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ ≤ max B (C₄ * (1 + max B 0)) := le_max_right _ _
  have hfin : {x : α | h x ≤ max B (C₄ * (1 + max B 0))}.Finite :=
    hnorth (max B (C₄ * (1 + max B 0)))
  have hsub : Set.range orbit ⊆ {x : α | h x ≤ max B (C₄ * (1 + max B 0))} := by
    rintro _ ⟨n, rfl⟩
    exact hstep_all n
  have hfin_range : (Set.range orbit).Finite := hfin.subset hsub
  have hinf_range : (Set.range orbit).Infinite := Set.infinite_range_of_injective hinj
  exact hinf_range hfin_range

/-- Post-specialization `eq:sumheight`: given a height sequence `h : ℕ → ℝ` on a number-field orbit
satisfying `1 ≤ h (orbit i)`, `h (orbit i) ≤ C₃ * (1 + h (orbit (i + 1)))`,
`h (orbit (i + 1)) ≤ C₄ * (1 + h (orbit i))`, Northcott finiteness (so `h` is unbounded), and the
specialized `eq:expand` backward geometric bound
`h (orbit i) ≤ C₁ + C₂ * η⁻¹ ^ j * h (orbit (i + s * j))`, there exist `M > 0` and `N₁ : ℕ` such
that `∑ j ∈ Finset.range n, (1 + h (orbit j)) ≤ M * h (orbit n)` for all `n ≥ N₁` (`eq:sumheight`). -/
theorem specialized_sum_height_of_northcott {α : Type*} (h : α → ℝ) (orbit : ℕ → α)
    (hinj : Function.Injective orbit)
    (hnorth : ∀ B : ℝ, {x : α | h x ≤ B}.Finite)
    (hh1 : ∀ n : ℕ, 1 ≤ h (orbit n))
    {C₃ C₄ : ℝ} (hC₃ : 1 ≤ C₃) (hC₄ : 1 ≤ C₄)
    (hremL : ∀ n : ℕ, h (orbit n) ≤ C₃ * (1 + h (orbit (n + 1))))
    (hremU : ∀ n : ℕ, h (orbit (n + 1)) ≤ C₄ * (1 + h (orbit n)))
    {s : ℕ} (hs : 0 < s) {C₁ C₂ η : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hη : 1 < η)
    (hback : ∀ i j : ℕ, h (orbit i) ≤ C₁ + C₂ * η⁻¹ ^ j * h (orbit (i + s * j))) :
    ∃ M : ℝ, 0 < M ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁,
      ∑ j ∈ Finset.range n, (1 + h (orbit j)) ≤ M * h (orbit n) := by
  have hunb : ¬ BddAbove (Set.range (fun n => h (orbit n))) :=
    unbounded_of_northcott h orbit hinj hnorth hC₄ hremU
  obtain ⟨_, ⟨_, _, _, _⟩, M, hM_pos, N₁, hsum_le⟩ :=
    DML.ChoosingReductionCycle.exponential_growth_and_sum_height (h := fun n => h (orbit n)) hh1
      hs hC₁ hC₂ hη hback hC₃ hC₄ hremL hremU hunb
  exact ⟨M, hM_pos, N₁, hsum_le⟩

/-- **`lem:specialize` (`main.tex` lines 3825–3869)**:
Given a number field `k`, an arbitrary field extension `K / k`, a finite-type `k`-subalgebra
`R : Subalgebra k K`, and a finite set `W : Finset K` of nonzero elements in `R` (encoding a
prescribed nonempty Zariski open `U`, all orbit-step denominators, distinctness of finitely many
orbit points, and avoidance of finitely many closed conditions), there exist a number field
`k' / k` and a `k`-algebra homomorphism `ev : R →ₐ[k] k'` such that:
1. Every `w ∈ W` specializes to a nonzero element `ev ⟨w, hW_mem w hw⟩ ≠ 0`.
2. Any orbit `orbit : ℕ → α` in `k'`-points whose height function `h : α → ℝ` satisfies Northcott
   finiteness, `1 ≤ h (orbit n)`, `h (orbit n) ≤ C₃ * (1 + h (orbit (n + 1)))`,
   `h (orbit (n + 1)) ≤ C₄ * (1 + h (orbit n))`, and the specialized backward growth bound
   automatically satisfies `eq:sumheight`:
   `∃ M > 0, ∃ N₁ : ℕ, ∀ n ≥ N₁, ∑ j ∈ Finset.range n, (1 + h (orbit j)) ≤ M * h (orbit n)`. -/
theorem lem_specialize {k K : Type} [Field k] [NumberField k]
    [Field K] [Algebra k K] (R : Subalgebra k K) [Algebra.FiniteType k R]
    (W : Finset K) (hW_ne : ∀ w ∈ W, w ≠ 0) (hW_mem : ∀ w ∈ W, w ∈ R) :
    ∃ (k' : Type) (_ : Field k') (_ : Algebra k k') (_ : NumberField k') (ev : R →ₐ[k] k'),
      (∀ (w : K) (hw : w ∈ W), ev ⟨w, hW_mem w hw⟩ ≠ 0) ∧
      ∀ {α : Type} (h : α → ℝ) (orbit : ℕ → α),
        Function.Injective orbit →
        (∀ B : ℝ, {x : α | h x ≤ B}.Finite) →
        (∀ n : ℕ, 1 ≤ h (orbit n)) →
        ∀ {C₃ C₄ : ℝ}, 1 ≤ C₃ → 1 ≤ C₄ →
        (∀ n : ℕ, h (orbit n) ≤ C₃ * (1 + h (orbit (n + 1)))) →
        (∀ n : ℕ, h (orbit (n + 1)) ≤ C₄ * (1 + h (orbit n))) →
        ∀ {s : ℕ}, 0 < s → ∀ {C₁ C₂ η : ℝ}, 0 ≤ C₁ → 0 < C₂ → 1 < η →
        (∀ i j : ℕ, h (orbit i) ≤ C₁ + C₂ * η⁻¹ ^ j * h (orbit (i + s * j))) →
        ∃ M : ℝ, 0 < M ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁,
          ∑ j ∈ Finset.range n, (1 + h (orbit j)) ≤ M * h (orbit n) := by
  obtain ⟨k', hF, hA, hNF, ev, hevW⟩ := exists_numberField_specialization R W hW_ne hW_mem
  refine ⟨k', hF, hA, hNF, ev, hevW, ?_⟩
  intro α h orbit hinj hnorth hh1 C₃ C₄ hC₃ hC₄ hremL hremU s hs C₁ C₂ η hC₁ hC₂ hη hback
  exact specialized_sum_height_of_northcott h orbit hinj hnorth hh1 hC₃ hC₄ hremL hremU hs hC₁ hC₂ hη hback

end DML.HeightGrowth
