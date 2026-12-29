import CartierCriterion
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Classes on all blowups: BFJ Hilbert space, spectral limits, rapid and slow cases (§14.3)

Formalizes §14.3 (`main.tex` lines 2997–3086):
- Part 1: Concrete BFJ Hilbert space `BFJSpace V₀ := WithLp 2 (V₀ × ℓ²(ℕ, ℝ))` with continuous
  symmetric Lorentzian intersection form `BFJForm B₀`, abstract `LorentzHilbertSpace` with
  positive-class Hodge index & norm comparison, reverse Cauchy–Schwarz, closed positive cone
  rigidity, and the concrete `bfjLorentz` construction.
- Part 2: `BFJSystem` spectral limits (`eq:BFJ`, lines 3020–3024),
  `isotropic_fstar_v_eq_v` (lines 3027–3029), and `B² > C B H` for `v² ≠ 0` (lines 3035–3036).
- Part 3: Rapid height-growth regime (`eq:rapid`, lines 3031–3056): subexponential density of
  slow blocks, `eq:fullblock` exponential lower bound, and deduction of `v² = 0` and `f^* v = v`.
- Part 4: Slow height-growth regime (`eq:slow`, lines 3058–3085): `w · u = 0` from `(eq:slow)`
  and `(eq:BFJ)`, rigidity `w = θ = (H u)⁻¹ u`, Cantor diagonalization & coordinatewise weak
  compactness in `BFJSpace V₀`, and convergence of normalized trace classes `eq:trace`.
-/

noncomputable section

namespace DML.BlowupClasses

open Filter Set Topology

private theorem clm_add_apply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : E →L[ℝ] F) (x : E) :
    (f + g) x = f x + g x := rfl

private theorem clm_sub_apply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : E →L[ℝ] F) (x : E) :
    (f - g) x = f x - g x := rfl

private theorem clm_smul_apply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) (f : E →L[ℝ] F) (x : E) :
    (c • f) x = c • f x := rfl

private theorem clm_mul_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E →L[ℝ] E) (x : E) : (f * g) x = f (g x) := rfl

private theorem real_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hle a (Finset.mem_insert_self a s))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hle i (Finset.mem_insert_of_mem hi)))
      hs0 (le_trans ha0 (hle a (Finset.mem_insert_self a s)))

/-! ### Part 1: Concrete BFJ Hilbert space `V₀ × ℓ²(ℕ, ℝ)` and `LorentzHilbertSpace` -/

/-- The concrete BFJ Hilbert space `ℬ = V₀ × ℓ²(ℕ, ℝ)` with the `L²` product inner product. -/
abbrev BFJSpace (V₀ : Type) [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] :=
  WithLp 2 (V₀ × lp (fun _ : ℕ => ℝ) 2)

private theorem bfj_norm_sq_eq {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
    (z : BFJSpace V₀) :
    ‖z‖ ^ 2 = ‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2 := by
  have h1 : ‖z‖ ^ 2 = inner ℝ z z := (real_inner_self_eq_norm_sq z).symm
  rw [h1]
  change inner ℝ (WithLp.ofLp z).1 (WithLp.ofLp z).1 +
      inner ℝ (WithLp.ofLp z).2 (WithLp.ofLp z).2 =
      ‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

private theorem bfj_fst_norm_le {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
    (z : BFJSpace V₀) : ‖(WithLp.ofLp z).1‖ ≤ ‖z‖ := by
  have h := bfj_norm_sq_eq z
  nlinarith [norm_nonneg (WithLp.ofLp z).1, norm_nonneg (WithLp.ofLp z).2, norm_nonneg z]

private theorem bfj_snd_norm_le {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
    (z : BFJSpace V₀) : ‖(WithLp.ofLp z).2‖ ≤ ‖z‖ := by
  have h := bfj_norm_sq_eq z
  nlinarith [norm_nonneg (WithLp.ofLp z).1, norm_nonneg (WithLp.ofLp z).2, norm_nonneg z]

/-- First projection `BFJSpace V₀ →L[ℝ] V₀` (finite-dimensional `N¹(S)` component). -/
def bfjFst (V₀ : Type) [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] :
    BFJSpace V₀ →L[ℝ] V₀ :=
  LinearMap.mkContinuous
    { toFun := fun z => (WithLp.ofLp z).1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun z => by change ‖(WithLp.ofLp z).1‖ ≤ 1 * ‖z‖; simpa only [one_mul] using bfj_fst_norm_le z)

/-- Second projection `BFJSpace V₀ →L[ℝ] ℓ²(ℕ, ℝ)` (exceptional divisor component). -/
def bfjSnd (V₀ : Type) [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] :
    BFJSpace V₀ →L[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun z => (WithLp.ofLp z).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun z => by change ‖(WithLp.ofLp z).2‖ ≤ 1 * ‖z‖; simpa only [one_mul] using bfj_snd_norm_le z)

/-- Continuous bilinear map associated to a bilinear form on a finite-dimensional real normed space. -/
private def b0CLM {V₀ : Type} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    [FiniteDimensional ℝ V₀] (B₀ : V₀ →ₗ[ℝ] V₀ →ₗ[ℝ] ℝ) : V₀ →L[ℝ] V₀ →L[ℝ] ℝ := by
  let b := Module.finBasis ℝ V₀
  let coord : Fin (Module.finrank ℝ V₀) → (V₀ →L[ℝ] ℝ) :=
    fun i => LinearMap.toContinuousLinearMap (b.coord i)
  let M : ℝ := 1 + ∑ i, ‖coord i‖
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ i, ‖coord i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    linarith
  let C : ℝ := ∑ i, ∑ j, M * M * ‖B₀ (b i) (b j)‖
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  refine LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun x y => B₀ x y)
    (fun x₁ x₂ y => by simp) (fun c x y => by simp)
    (fun x y₁ y₂ => by simp) (fun c x y => by simp)) C fun x y => ?_
  change ‖B₀ x y‖ ≤ C * ‖x‖ * ‖y‖
  have hx : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
  have hy : y = ∑ j, b.repr y j • b j := (b.sum_repr y).symm
  have hcoord_x : ∀ i, ‖b.repr x i‖ ≤ M * ‖x‖ := fun i => by
    have h1 : ‖b.repr x i‖ = ‖coord i x‖ := rfl
    rw [h1]
    have h2 : ‖coord i‖ ≤ M := by
      calc ‖coord i‖ ≤ ∑ j, ‖coord j‖ :=
            Finset.single_le_sum (fun j _ => norm_nonneg (coord j)) (Finset.mem_univ i)
        _ ≤ M := by dsimp only [M]; linarith
    exact (coord i).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg x))
  have hcoord_y : ∀ j, ‖b.repr y j‖ ≤ M * ‖y‖ := fun j => by
    have h1 : ‖b.repr y j‖ = ‖coord j y‖ := rfl
    rw [h1]
    have h2 : ‖coord j‖ ≤ M := by
      calc ‖coord j‖ ≤ ∑ k, ‖coord k‖ :=
            Finset.single_le_sum (fun k _ => norm_nonneg (coord k)) (Finset.mem_univ j)
        _ ≤ M := by dsimp only [M]; linarith
    exact (coord j).le_opNorm y |>.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg y))
  have hB_exp : B₀ x y = ∑ i, ∑ j, b.repr x i * b.repr y j * B₀ (b i) (b j) := by
    conv_lhs => rw [hx, hy]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hB_exp, Real.norm_eq_abs]
  calc |∑ i, ∑ j, b.repr x i * b.repr y j * B₀ (b i) (b j)|
      ≤ ∑ i, |∑ j, b.repr x i * b.repr y j * B₀ (b i) (b j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |b.repr x i * b.repr y j * B₀ (b i) (b j)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, M * M * ‖B₀ (b i) (b j)‖ * ‖x‖ * ‖y‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        have h1 : |b.repr x i| * |b.repr y j| ≤ (M * ‖x‖) * (M * ‖y‖) :=
          mul_le_mul (hcoord_x i) (hcoord_y j) (abs_nonneg _) (by positivity)
        have h2 : |b.repr x i| * |b.repr y j| * |B₀ (b i) (b j)| ≤
            (M * ‖x‖) * (M * ‖y‖) * ‖B₀ (b i) (b j)‖ :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        linarith
    _ = C * ‖x‖ * ‖y‖ := by
        dsimp only [C]
        simp only [Finset.sum_mul]

/-- The canonical BFJ intersection pairing `B ((x₀, e), (y₀, e')) = B₀ x₀ y₀ - ⟪e, e'⟫`
as a continuous bilinear map on `BFJSpace V₀`. -/
def BFJForm {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
    [FiniteDimensional ℝ V₀]
    (B₀ : V₀ →ₗ[ℝ] V₀ →ₗ[ℝ] ℝ) : BFJSpace V₀ →L[ℝ] BFJSpace V₀ →L[ℝ] ℝ := by
  let L₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ := b0CLM B₀
  let C₀ : ℝ := ‖L₀‖
  have hC₀_nn : 0 ≤ C₀ := norm_nonneg L₀
  let Llin : BFJSpace V₀ →ₗ[ℝ] BFJSpace V₀ →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ
      (fun x y => B₀ (WithLp.ofLp x).1 (WithLp.ofLp y).1 -
        inner ℝ (WithLp.ofLp x).2 (WithLp.ofLp y).2)
      (fun x₁ x₂ y => by
        change B₀ (x₁ + x₂).ofLp.1 y.ofLp.1 - inner ℝ (x₁ + x₂).ofLp.2 y.ofLp.2 =
          (B₀ x₁.ofLp.1 y.ofLp.1 - inner ℝ x₁.ofLp.2 y.ofLp.2) +
          (B₀ x₂.ofLp.1 y.ofLp.1 - inner ℝ x₂.ofLp.2 y.ofLp.2)
        change B₀ (x₁.ofLp.1 + x₂.ofLp.1) y.ofLp.1 - inner ℝ (x₁.ofLp.2 + x₂.ofLp.2) y.ofLp.2 = _
        rw [map_add, LinearMap.add_apply, inner_add_left]; ring)
      (fun c x y => by
        change B₀ (c • x).ofLp.1 y.ofLp.1 - inner ℝ (c • x).ofLp.2 y.ofLp.2 =
          c • (B₀ x.ofLp.1 y.ofLp.1 - inner ℝ x.ofLp.2 y.ofLp.2)
        change B₀ (c • x.ofLp.1) y.ofLp.1 - inner ℝ (c • x.ofLp.2) y.ofLp.2 = _
        rw [map_smul, LinearMap.smul_apply, real_inner_smul_left, smul_eq_mul]; ring)
      (fun x y₁ y₂ => by
        change B₀ x.ofLp.1 (y₁ + y₂).ofLp.1 - inner ℝ x.ofLp.2 (y₁ + y₂).ofLp.2 =
          (B₀ x.ofLp.1 y₁.ofLp.1 - inner ℝ x.ofLp.2 y₁.ofLp.2) +
          (B₀ x.ofLp.1 y₂.ofLp.1 - inner ℝ x.ofLp.2 y₂.ofLp.2)
        change B₀ x.ofLp.1 (y₁.ofLp.1 + y₂.ofLp.1) - inner ℝ x.ofLp.2 (y₁.ofLp.2 + y₂.ofLp.2) = _
        rw [map_add, inner_add_right]; ring)
      (fun c x y => by
        change B₀ x.ofLp.1 (c • y).ofLp.1 - inner ℝ x.ofLp.2 (c • y).ofLp.2 =
          c • (B₀ x.ofLp.1 y.ofLp.1 - inner ℝ x.ofLp.2 y.ofLp.2)
        change B₀ x.ofLp.1 (c • y.ofLp.1) - inner ℝ x.ofLp.2 (c • y.ofLp.2) = _
        rw [map_smul, real_inner_smul_right, smul_eq_mul]; ring)
  refine LinearMap.mkContinuous₂ Llin (C₀ + 1) fun x y => ?_
  have hL0_bd : ‖B₀ (WithLp.ofLp x).1 (WithLp.ofLp y).1‖ ≤
      C₀ * ‖(WithLp.ofLp x).1‖ * ‖(WithLp.ofLp y).1‖ := by
    have h1 := (L₀ (WithLp.ofLp x).1).le_opNorm (WithLp.ofLp y).1
    have h2 := L₀.le_opNorm (WithLp.ofLp x).1
    calc ‖B₀ (WithLp.ofLp x).1 (WithLp.ofLp y).1‖
        ≤ ‖L₀ (WithLp.ofLp x).1‖ * ‖(WithLp.ofLp y).1‖ := h1
      _ ≤ (‖L₀‖ * ‖(WithLp.ofLp x).1‖) * ‖(WithLp.ofLp y).1‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = C₀ * ‖(WithLp.ofLp x).1‖ * ‖(WithLp.ofLp y).1‖ := rfl
  have hL0_x : ‖B₀ (WithLp.ofLp x).1 (WithLp.ofLp y).1‖ ≤ C₀ * ‖x‖ * ‖y‖ := by
    calc ‖B₀ (WithLp.ofLp x).1 (WithLp.ofLp y).1‖
        ≤ C₀ * ‖(WithLp.ofLp x).1‖ * ‖(WithLp.ofLp y).1‖ := hL0_bd
      _ ≤ C₀ * ‖x‖ * ‖y‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (bfj_fst_norm_le x) hC₀_nn)
            (bfj_fst_norm_le y) (norm_nonneg _) (by positivity)
  have hin_bd : ‖inner ℝ (WithLp.ofLp x).2 (WithLp.ofLp y).2‖ ≤ 1 * ‖x‖ * ‖y‖ := by
    rw [one_mul]
    calc ‖inner ℝ (WithLp.ofLp x).2 (WithLp.ofLp y).2‖
        ≤ ‖(WithLp.ofLp x).2‖ * ‖(WithLp.ofLp y).2‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * ‖y‖ := mul_le_mul (bfj_snd_norm_le x) (bfj_snd_norm_le y) (norm_nonneg _) (norm_nonneg _)
  calc ‖Llin x y‖
      = ‖B₀ (WithLp.ofLp x).1 (WithLp.ofLp y).1 - inner ℝ (WithLp.ofLp x).2 (WithLp.ofLp y).2‖ := rfl
    _ ≤ ‖B₀ (WithLp.ofLp x).1 (WithLp.ofLp y).1‖ + ‖inner ℝ (WithLp.ofLp x).2 (WithLp.ofLp y).2‖ :=
        norm_sub_le _ _
    _ ≤ C₀ * ‖x‖ * ‖y‖ + 1 * ‖x‖ * ‖y‖ := add_le_add hL0_x hin_bd
    _ = (C₀ + 1) * ‖x‖ * ‖y‖ := by ring

private theorem bfjForm_apply {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
    [FiniteDimensional ℝ V₀] (B₀ : V₀ →ₗ[ℝ] V₀ →ₗ[ℝ] ℝ) (x y : BFJSpace V₀) :
    BFJForm B₀ x y = B₀ (WithLp.ofLp x).1 (WithLp.ofLp y).1 -
      inner ℝ (WithLp.ofLp x).2 (WithLp.ofLp y).2 := rfl

/-- Helper: on a finite-dimensional real inner product space `K`, a continuous 2-homogeneous
function `q` strictly positive on the unit sphere satisfies `c * ‖x‖ ^ 2 ≤ q x` everywhere. -/
private theorem exists_pos_mul_norm_sq_le_on_sphere {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    {q : K → ℝ} (hq_cont : Continuous q)
    (hq_hom : ∀ (r : ℝ) (x : K), q (r • x) = r ^ 2 * q x)
    (hq_pos : ∀ x : K, ‖x‖ = 1 → 0 < q x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : K, c * ‖x‖ ^ 2 ≤ q x := by
  have hq0 : q 0 = 0 := by
    have := hq_hom 0 0
    simpa using this
  by_contra h
  push Not at h
  have hex : ∀ n : ℕ, ∃ x : K, ‖x‖ = 1 ∧ q x < (1 : ℝ) / ((n : ℝ) + 1) := by
    intro n
    have hcn : 0 < (1 : ℝ) / ((n : ℝ) + 1) := div_pos one_pos (by positivity)
    obtain ⟨x, hx_lt⟩ := h ((1 : ℝ) / ((n : ℝ) + 1)) hcn
    have hx_pos : 0 < ‖x‖ := by
      by_contra h0
      have hxeq : ‖x‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg x)
      rw [hxeq] at hx_lt
      have hx0 : x = 0 := norm_eq_zero.mp hxeq
      rw [hx0, hq0] at hx_lt
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hx_lt
      exact lt_irrefl (0 : ℝ) hx_lt
    let u : K := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx_pos.ne']
    have hu_lt : q u < (1 : ℝ) / ((n : ℝ) + 1) := by
      dsimp only [u]
      rw [hq_hom, inv_pow]
      have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hx_pos
      calc (‖x‖ ^ 2)⁻¹ * q x < (‖x‖ ^ 2)⁻¹ * (((1 : ℝ) / ((n : ℝ) + 1)) * ‖x‖ ^ 2) :=
            mul_lt_mul_of_pos_left hx_lt (inv_pos.mpr hsq_pos)
        _ = (1 : ℝ) / ((n : ℝ) + 1) := by field_simp [hsq_pos.ne']
    exact ⟨u, hu_norm, hu_lt⟩
  choose x hx_norm hx_lt using hex
  have hmem : ∀ n, x n ∈ Metric.closedBall (0 : K) 1 := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, hx_norm n]
  obtain ⟨x₀, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall (0 : K) 1).tendsto_subseq hmem
  have hx₀_norm : ‖x₀‖ = 1 := by
    have h1 : Tendsto (fun k => ‖x (φ k)‖) atTop (nhds ‖x₀‖) := hφ_lim.norm
    have h2 : Tendsto (fun k => ‖x (φ k)‖) atTop (nhds 1) := by
      simp_rw [hx_norm]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hq0_nonneg : 0 ≤ q x₀ := by
    have h1 : Tendsto (fun k => q (x (φ k))) atTop (nhds (q x₀)) :=
      (hq_cont.tendsto x₀).comp hφ_lim
    have hge : ∀ k, 0 ≤ q (x (φ k)) := fun k => (hq_pos (x (φ k)) (hx_norm (φ k))).le
    exact ge_of_tendsto h1 (Eventually.of_forall hge)
  have hq0_le : q x₀ ≤ 0 := by
    have h1 : Tendsto (fun k => q (x (φ k))) atTop (nhds (q x₀)) :=
      (hq_cont.tendsto x₀).comp hφ_lim
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto h1 hinv (Eventually.of_forall fun k => (hx_lt (φ k)).le)
  have hq0' : q x₀ = 0 := le_antisymm hq0_le hq0_nonneg
  linarith [hq_pos x₀ hx₀_norm]

/-- Abstract Lorentzian Hilbert space axioms satisfied by the BFJ space `ℬ` on all blowups. -/
structure LorentzHilbertSpace where
  H : Type
  [normedAddCommGroup : NormedAddCommGroup H]
  [innerProductSpace : InnerProductSpace ℝ H]
  [completeSpace : CompleteSpace H]
  B : H →L[ℝ] H →L[ℝ] ℝ
  symm : ∀ x y, B x y = B y x
  Hvec : H
  H_sq_pos : 0 < B Hvec Hvec
  hodge_index : ∀ x, B x Hvec = 0 → B x x ≤ 0
  norm_bound : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ z, ‖z‖ ^ 2 ≤ C₁ * (B z Hvec) ^ 2 + C₂ * (-B z z)

attribute [instance] LorentzHilbertSpace.normedAddCommGroup LorentzHilbertSpace.innerProductSpace
  LorentzHilbertSpace.completeSpace

namespace LorentzHilbertSpace

variable (L : LorentzHilbertSpace)

/-- Nondegeneracy of `B` on `L.H` follows from `norm_bound`. -/
theorem nondeg : ∀ x : L.H, (∀ y, L.B x y = 0) → x = 0 := by
  intro x hx
  obtain ⟨C₁, C₂, _, _, hbd⟩ := L.norm_bound
  have h1 := hbd x
  rw [hx L.Hvec, hx x] at h1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    neg_zero] at h1
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg x])

/-- Every nonzero vector orthogonal to `H` has strictly negative self-intersection. -/
theorem sq_neg_of_perp_H_ne_zero {w : L.H} (hwH : L.B w L.Hvec = 0) (hw0 : w ≠ 0) :
    L.B w w < 0 := by
  have hle : L.B w w ≤ 0 := L.hodge_index w hwH
  by_contra hge
  push Not at hge
  have h0 : L.B w w = 0 := le_antisymm hle hge
  obtain ⟨C₁, C₂, _, _, hbd⟩ := L.norm_bound
  have h1 := hbd w
  rw [hwH, h0] at h1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    neg_zero] at h1
  exact hw0 (norm_eq_zero.mp (by nlinarith [norm_nonneg w]))

/-- Every isotropic vector is nonzero iff its `H`-degree is nonzero. -/
theorem dot_H_ne_zero_of_isotropic_ne_zero {w : L.H} (hww : L.B w w = 0) (hw0 : w ≠ 0) :
    L.B w L.Hvec ≠ 0 := fun hwH => hw0 (by
  obtain ⟨C₁, C₂, _, _, hbd⟩ := L.norm_bound
  have h1 := hbd w
  rw [hwH, hww] at h1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    neg_zero] at h1
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg w]))

/-- **Reverse Cauchy–Schwarz in Lorentzian signature**: for any `x : L.H`,
`(B x H)^2 ≥ (B H H) * (B x x)`. -/
theorem reverse_cauchy_schwarz (x : L.H) :
    L.B L.Hvec L.Hvec * L.B x x ≤ (L.B x L.Hvec) ^ 2 := by
  let z : L.H := (L.B x L.Hvec) • L.Hvec - (L.B L.Hvec L.Hvec) • x
  have hzH : L.B z L.Hvec = 0 := by
    dsimp only [z]
    simp only [map_sub, map_smul, clm_sub_apply, clm_smul_apply, smul_eq_mul]
    ring
  have hle : L.B z z ≤ 0 := L.hodge_index z hzH
  have hexp : L.B z z = L.B L.Hvec L.Hvec *
      (L.B L.Hvec L.Hvec * L.B x x - (L.B x L.Hvec) ^ 2) := by
    dsimp only [z]
    simp only [map_sub, map_smul, clm_sub_apply, clm_smul_apply, smul_eq_mul, L.symm L.Hvec x]
    ring
  rw [hexp] at hle
  have hmul : L.B L.Hvec L.Hvec * L.B x x - (L.B x L.Hvec) ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hle L.H_sq_pos
  linarith

/-- **Closed positive cone rigidity (`main.tex`, lines 3082–3084)**:
if `u` is nonzero isotropic (`B u u = 0`, `0 < B u H`) and `w` lies in the closed positive cone
(`0 ≤ B w w`, `0 < B w H`) with `B w u = 0`, then `w = (B w H / B u H) • u`. -/
theorem closed_positive_cone_rigidity {u w : L.H}
    (huu : L.B u u = 0) (huH : 0 < L.B u L.Hvec)
    (hww : 0 ≤ L.B w w) (_hwH : 0 < L.B w L.Hvec)
    (hwu : L.B w u = 0) :
    w = (L.B w L.Hvec / L.B u L.Hvec) • u := by
  let t : ℝ := L.B w L.Hvec / L.B u L.Hvec
  let z : L.H := w - t • u
  have hzH : L.B z L.Hvec = 0 := by
    dsimp only [z, t]
    simp only [map_sub, map_smul, clm_sub_apply, clm_smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ huH.ne', sub_self]
  have hz_sq : L.B z z = L.B w w := by
    dsimp only [z]
    simp only [map_sub, map_smul, clm_sub_apply, clm_smul_apply, smul_eq_mul, L.symm u w, hwu, huu]
    ring
  have hz_le : L.B z z ≤ 0 := L.hodge_index z hzH
  have hww0 : L.B w w = 0 := by linarith
  have hz0 : z = 0 := by
    by_contra hne
    linarith [L.sq_neg_of_perp_H_ne_zero hzH hne]
  exact sub_eq_zero.mp hz0

/-- **Hodge Index holds for every positive-cone class `e` (`B e e > 0`, `B e H > 0`)**:
if `B e e > 0` and `B e H > 0`, then `B x e = 0 → B x x ≤ 0`. -/
theorem hodge_index_of_pos_class {e : L.H} (hee : 0 < L.B e e) (heH : 0 < L.B e L.Hvec)
    {x : L.H} (hxe : L.B x e = 0) : L.B x x ≤ 0 := by
  by_contra hpos
  push Not at hpos
  let y : L.H := (-(L.B x L.Hvec)) • e + (L.B e L.Hvec) • x
  have hyH : L.B y L.Hvec = 0 := by
    dsimp only [y]
    simp only [map_add, map_smul, clm_add_apply, clm_smul_apply, smul_eq_mul]
    ring
  have hle3 : L.B y y ≤ 0 := L.hodge_index y hyH
  have hexp3 : L.B y y = (L.B x L.Hvec) ^ 2 * L.B e e + (L.B e L.Hvec) ^ 2 * L.B x x := by
    dsimp only [y]
    simp only [map_add, map_smul, clm_add_apply, clm_smul_apply, smul_eq_mul, L.symm e x, hxe]
    ring
  rw [hexp3] at hle3
  have h1 : 0 ≤ (L.B x L.Hvec) ^ 2 * L.B e e := mul_nonneg (sq_nonneg _) hee.le
  have h2 : 0 < (L.B e L.Hvec) ^ 2 * L.B x x := mul_pos (sq_pos_of_pos heH) hpos
  linarith

/-- **Norm comparison for any positive-cone class `e` (`B e e > 0`, `B e H > 0`)**:
`‖z‖ ^ 2 ≤ C₁ * (B z e) ^ 2 + C₂ * (-B z z)` for all `z : L.H`. -/
theorem norm_bound_of_pos_class {e : L.H} (hee : 0 < L.B e e) (heH : 0 < L.B e L.Hvec) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ z : L.H, ‖z‖ ^ 2 ≤ C₁ * (L.B z e) ^ 2 + C₂ * (-L.B z z) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbd⟩ := L.norm_bound
  let a : ℝ := L.B L.Hvec e / L.B e e
  let hp : L.H := L.Hvec - a • e
  have hpe : L.B hp e = 0 := by
    dsimp only [hp, a]
    simp only [map_sub, map_smul, clm_sub_apply, clm_smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ hee.ne', sub_self]
  have hp_le : L.B hp hp ≤ 0 := L.hodge_index_of_pos_class hee heH hpe
  let K : ℝ := -L.B hp hp
  have hK_nn : 0 ≤ K := neg_nonneg.mpr hp_le
  have hCS : ∀ z : L.H, (L.B z hp) ^ 2 ≤ K * (-L.B z z + (L.B z e) ^ 2 / L.B e e) := by
    intro z
    let c : ℝ := L.B z e / L.B e e
    let ze : L.H := z - c • e
    have hze : L.B ze e = 0 := by
      dsimp only [ze, c]
      simp only [map_sub, map_smul, clm_sub_apply, clm_smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ hee.ne', sub_self]
    have hzep : L.B ze hp = L.B z hp := by
      dsimp only [ze]
      simp only [map_sub, map_smul, clm_sub_apply, clm_smul_apply, smul_eq_mul,
        L.symm e hp, hpe, mul_zero, sub_zero]
    have hze_sq : L.B ze ze = L.B z z - (L.B z e) ^ 2 / L.B e e := by
      dsimp only [ze, c]
      simp only [map_sub, map_smul, clm_sub_apply, clm_smul_apply, smul_eq_mul, L.symm e z]
      field_simp [hee.ne']; ring
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * K - 2 * t * L.B z hp + (-L.B z z + (L.B z e) ^ 2 / L.B e e) := by
      intro t
      have hle := L.hodge_index_of_pos_class hee heH (x := t • hp + ze) (by
        simp only [map_add, map_smul, clm_add_apply, clm_smul_apply, smul_eq_mul,
          hpe, mul_zero, zero_add, hze])
      have hexp : L.B (t • hp + ze) (t • hp + ze) =
          t ^ 2 * L.B hp hp + 2 * t * L.B hp ze + L.B ze ze := by
        simp only [map_add, map_smul, clm_add_apply, clm_smul_apply, smul_eq_mul, L.symm ze hp]
        ring
      rw [hexp, L.symm hp ze, hzep, hze_sq] at hle
      have hneg_eq : t ^ 2 * K - 2 * t * L.B z hp + (-L.B z z + (L.B z e) ^ 2 / L.B e e) =
          -(t ^ 2 * L.B hp hp + 2 * t * L.B z hp + (L.B z z - (L.B z e) ^ 2 / L.B e e)) := by
        dsimp only [K]; ring
      linarith
    by_cases hK0 : K = 0
    · rw [hK0, zero_mul]
      by_cases hbp : L.B z hp = 0
      · rw [hbp, zero_pow two_ne_zero]
      · have hneg := hquad ((-(L.B z z - (L.B z e) ^ 2 / L.B e e) + 1) / (2 * L.B z hp))
        rw [hK0] at hneg
        simp only [mul_zero, zero_sub] at hneg
        have hEq : -(2 * ((-(L.B z z - (L.B z e) ^ 2 / L.B e e) + 1) / (2 * L.B z hp)) * L.B z hp) +
            (-(L.B z) z + (L.B z e) ^ 2 / L.B e e) = -1 := by
          field_simp [hbp]; ring
        rw [hEq] at hneg
        exact absurd hneg (not_le_of_gt (by norm_num : (-1 : ℝ) < 0))
    · have hK_pos : 0 < K := lt_of_le_of_ne hK_nn (Ne.symm hK0)
      have hq := hquad (L.B z hp / K)
      have hid : (L.B z hp / K) ^ 2 * K - 2 * (L.B z hp / K) * L.B z hp +
          (-L.B z z + (L.B z e) ^ 2 / L.B e e) =
          -(L.B z hp) ^ 2 / K + (-L.B z z + (L.B z e) ^ 2 / L.B e e) := by
        field_simp [hK_pos.ne']; ring
      rw [hid, neg_div] at hq
      have hle : (L.B z hp) ^ 2 / K ≤ -L.B z z + (L.B z e) ^ 2 / L.B e e := by linarith
      have hmul := (div_le_iff₀ hK_pos).mp hle
      linarith
  let K₁ : ℝ := 2 * C₁ * (a ^ 2 + K / L.B e e)
  let K₂ : ℝ := C₂ + 2 * C₁ * K
  have hK₁_nn : 0 ≤ K₁ := by positivity
  have hK₂_nn : 0 ≤ K₂ := by positivity
  refine ⟨K₁, K₂, hK₁_nn, hK₂_nn, fun z => ?_⟩
  have hstep1 : ‖z‖ ^ 2 ≤ C₁ * (L.B z L.Hvec) ^ 2 + C₂ * (-L.B z z) := hbd z
  have hH_eq : L.B z L.Hvec = L.B z hp + a * L.B z e := by
    have h1 : L.B z L.Hvec = L.B z hp + L.B z (a • e) := by
      rw [← map_add]; congr 1; dsimp only [hp]; rw [sub_add_cancel]
    rw [h1, map_smul, smul_eq_mul]
  have hH_sq : (L.B z L.Hvec) ^ 2 ≤ 2 * (L.B z hp) ^ 2 + 2 * a ^ 2 * (L.B z e) ^ 2 := by
    rw [hH_eq]
    have := sq_nonneg (L.B z hp - a * L.B z e)
    linarith
  have hCS_z := hCS z
  have hCS_mul : C₁ * (L.B z hp) ^ 2 ≤ C₁ * K * (-L.B z z) + (C₁ * K / L.B e e) * (L.B z e) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hCS_z hC₁
    have hrew : C₁ * (K * (-L.B z z + (L.B z e) ^ 2 / L.B e e)) =
        C₁ * K * (-L.B z z) + (C₁ * K / L.B e e) * (L.B z e) ^ 2 := by ring
    linarith
  have hK1_eq : C₁ * (2 * a ^ 2 * (L.B z e) ^ 2) + 2 * (C₁ * K / L.B e e) * (L.B z e) ^ 2 =
      K₁ * (L.B z e) ^ 2 := by
    dsimp only [K₁]; ring
  have hK2_eq : C₂ * (-L.B z z) + 2 * (C₁ * K * (-L.B z z)) = K₂ * (-L.B z z) := by
    dsimp only [K₂]; ring
  nlinarith [hstep1, hH_sq, hCS_mul, hK1_eq, hK2_eq]

/-- **Norm convergence criterion with any positive-cone class `e` (`B e e > 0`, `B e H > 0`)**:
if `B (z n) (z n) → 0` and `B (z n) e → 0`, then `z n → 0` in Hilbert norm. -/
theorem tendsto_zero_of_pos_class_tendsto_zero {e : L.H} (hee : 0 < L.B e e)
    (heH : 0 < L.B e L.Hvec) {z : ℕ → L.H}
    (hsq : Tendsto (fun n => L.B (z n) (z n)) atTop (nhds 0))
    (he : Tendsto (fun n => L.B (z n) e) atTop (nhds 0)) :
    Tendsto z atTop (nhds 0) := by
  obtain ⟨C₁, C₂, _, _, hbd⟩ := L.norm_bound_of_pos_class hee heH
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq_norm : Tendsto (fun n => ‖z n‖ ^ 2) atTop (nhds 0) := by
    have hup : Tendsto (fun n => C₁ * (L.B (z n) e) ^ 2 + C₂ * (-L.B (z n) (z n)))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun n => C₁ * (L.B (z n) e) ^ 2) atTop (nhds 0) := by
        simpa using (he.pow 2).const_mul C₁
      have h2 : Tendsto (fun n => C₂ * (-L.B (z n) (z n))) atTop (nhds 0) := by
        simpa using hsq.neg.const_mul C₂
      simpa using h1.add h2
    exact squeeze_zero (fun n => sq_nonneg ‖z n‖) (fun n => hbd (z n)) hup
  have hhalf : Tendsto (fun n => Real.sqrt (‖z n‖ ^ 2)) atTop (nhds 0) := by
    have h1 : Tendsto (Real.sqrt ∘ fun n => ‖z n‖ ^ 2) atTop (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq_norm
    rw [Real.sqrt_zero] at h1
    exact h1
  exact hhalf.congr fun n => Real.sqrt_sq (norm_nonneg (z n))

end LorentzHilbertSpace

/-- Concrete `LorentzHilbertSpace` structure on `BFJSpace V₀` associated to a finite-dimensional
nondegenerate Hodge-index bilinear form `B₀` on `V₀` with ample class `H₀`. -/
def bfjLorentz {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
    [FiniteDimensional ℝ V₀]
    (B₀ : V₀ →ₗ[ℝ] V₀ →ₗ[ℝ] ℝ) (hB₀_symm : ∀ x y, B₀ x y = B₀ y x)
    (H₀ : V₀) (hH₀ : 0 < B₀ H₀ H₀)
    (hB₀_hodge : ∀ x : V₀, B₀ x H₀ = 0 → B₀ x x ≤ 0)
    (hB₀_nondeg : ∀ x : V₀, (∀ y, B₀ x y = 0) → x = 0) :
    LorentzHilbertSpace := by
  have hK_neg : ∀ x : LinearMap.ker (B₀.flip H₀), x ≠ 0 → B₀ x.1 x.1 < 0 := by
    intro x hx0
    by_contra hge
    push Not at hge
    have hxH : B₀ x.1 H₀ = 0 := LinearMap.mem_ker.mp x.2
    have hle := hB₀_hodge x.1 hxH
    have h0 : B₀ x.1 x.1 = 0 := le_antisymm hle hge
    have horth : ∀ y : V₀, B₀ y H₀ = 0 → B₀ x.1 y = 0 := by
      intro y hyH
      by_contra hxy
      have hxy_ne : B₀ x.1 y ≠ 0 := hxy
      have hquad : ∀ t : ℝ, 2 * t * B₀ x.1 y + B₀ y y ≤ 0 := by
        intro t
        have hth : B₀ (t • x.1 + y) H₀ = 0 := by
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            hxH, mul_zero, zero_add, hyH]
        have h := hB₀_hodge (t • x.1 + y) hth
        have hexp : B₀ (t • x.1 + y) (t • x.1 + y) =
            t ^ 2 * B₀ x.1 x.1 + 2 * t * B₀ x.1 y + B₀ y y := by
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            hB₀_symm y x.1]; ring
        rw [hexp, h0] at h; linarith
      have h1 := hquad ((1 - B₀ y y) / (2 * B₀ x.1 y))
      have hEq : 2 * ((1 - B₀ y y) / (2 * B₀ x.1 y)) * B₀ x.1 y + B₀ y y = 1 := by
        field_simp [hxy_ne]; ring
      rw [hEq] at h1
      exact absurd h1 (not_le_of_gt zero_lt_one)
    have hall : ∀ y : V₀, B₀ x.1 y = 0 := by
      intro y
      let y₀ : V₀ := y - (B₀ y H₀ / B₀ H₀ H₀) • H₀
      have hy₀H : B₀ y₀ H₀ = 0 := by
        dsimp only [y₀]
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hH₀.ne', sub_self]
      have hxy₀ := horth y₀ hy₀H
      dsimp only [y₀] at hxy₀
      simp only [map_sub, map_smul, smul_eq_mul, hxH, mul_zero, sub_zero] at hxy₀
      exact hxy₀
    exact hx0 (Subtype.ext (hB₀_nondeg x.1 hall))
  have hK_cont : Continuous (fun x : LinearMap.ker (B₀.flip H₀) => -B₀ x.1 x.1) := by
    have hB_cont : Continuous (fun p : V₀ × V₀ => B₀ p.1 p.2) := (b0CLM B₀).continuous₂
    exact (hB_cont.comp (continuous_subtype_val.prodMk continuous_subtype_val)).neg
  let hSph := exists_pos_mul_norm_sq_le_on_sphere hK_cont
    (fun r x => by simp only [Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun x hx => neg_pos.mpr (hK_neg x (norm_pos_iff.mp (by rw [hx]; exact zero_lt_one))))
  let cK : ℝ := Classical.choose hSph
  have hcK_spec : 0 < cK ∧ ∀ x : LinearMap.ker (B₀.flip H₀), cK * ‖x‖ ^ 2 ≤ -B₀ x.1 x.1 :=
    Classical.choose_spec hSph
  have hcK_pos : 0 < cK := hcK_spec.1
  have hcK_bd : ∀ x : LinearMap.ker (B₀.flip H₀), cK * ‖x‖ ^ 2 ≤ -B₀ x.1 x.1 := hcK_spec.2
  let C₁ : ℝ := 2 * ‖H₀‖ ^ 2 / (B₀ H₀ H₀) ^ 2 + (2 / cK + 1) / B₀ H₀ H₀
  let C₂ : ℝ := 2 / cK + 1
  refine
    { H := BFJSpace V₀
      B := BFJForm B₀
      symm := fun x y => by
        rw [bfjForm_apply, bfjForm_apply, hB₀_symm, real_inner_comm]
      Hvec := WithLp.toLp 2 (H₀, 0)
      H_sq_pos := by
        rw [bfjForm_apply]
        change 0 < B₀ H₀ H₀ - inner ℝ (0 : lp (fun _ : ℕ => ℝ) 2) 0
        simp [hH₀]
      hodge_index := fun x hx => by
        rw [bfjForm_apply] at hx ⊢
        change B₀ (WithLp.ofLp x).1 H₀ -
            inner ℝ (WithLp.ofLp x).2 (0 : lp (fun _ : ℕ => ℝ) 2) = 0 at hx
        simp only [inner_zero_right, sub_zero] at hx
        have h1 : B₀ (WithLp.ofLp x).1 (WithLp.ofLp x).1 ≤ 0 := hB₀_hodge _ hx
        have h2 : 0 ≤ inner ℝ (WithLp.ofLp x).2 (WithLp.ofLp x).2 := real_inner_self_nonneg
        linarith
      norm_bound := ⟨C₁, C₂, by positivity, by positivity, fun z => ?_⟩ }
  let x₀ : V₀ := (WithLp.ofLp z).1
  let e : lp (fun _ : ℕ => ℝ) 2 := (WithLp.ofLp z).2
  let a : ℝ := B₀ x₀ H₀ / B₀ H₀ H₀
  let xp : V₀ := x₀ - a • H₀
  have hxp_H : B₀ xp H₀ = 0 := by
    dsimp only [xp, a]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ hH₀.ne', sub_self]
  have hxp_mem : xp ∈ LinearMap.ker (B₀.flip H₀) := LinearMap.mem_ker.mpr hxp_H
  have hxp_sq : B₀ xp xp = B₀ x₀ x₀ - (B₀ x₀ H₀) ^ 2 / B₀ H₀ H₀ := by
    dsimp only [xp, a]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hB₀_symm H₀ x₀]
    field_simp [hH₀.ne']; ring
  have hxp_norm : cK * ‖xp‖ ^ 2 ≤ -B₀ xp xp := hcK_bd ⟨xp, hxp_mem⟩
  have hx₀_norm_le : ‖x₀‖ ^ 2 ≤ 2 * a ^ 2 * ‖H₀‖ ^ 2 + 2 * ‖xp‖ ^ 2 := by
    have hdecomp : x₀ = a • H₀ + xp := by
      dsimp only [xp]; rw [add_comm]; exact (sub_add_cancel x₀ (a • H₀)).symm
    have htri : ‖a • H₀‖ + ‖xp‖ ≤ |a| * ‖H₀‖ + ‖xp‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    have htri2 : ‖x₀‖ ≤ |a| * ‖H₀‖ + ‖xp‖ := by
      have h0 : ‖x₀‖ ≤ ‖a • H₀‖ + ‖xp‖ := by
        conv_lhs => rw [hdecomp]
        exact norm_add_le _ _
      linarith
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri2 2
    have h2 := sq_nonneg (|a| * ‖H₀‖ - ‖xp‖)
    have h3 : (|a| * ‖H₀‖) ^ 2 = a ^ 2 * ‖H₀‖ ^ 2 := by rw [mul_pow, sq_abs]
    linarith
  have hz_norm_sq : ‖z‖ ^ 2 = ‖x₀‖ ^ 2 + ‖e‖ ^ 2 := bfj_norm_sq_eq z
  have hB_H : BFJForm B₀ z (WithLp.toLp 2 (H₀, 0)) = B₀ x₀ H₀ := by
    rw [bfjForm_apply]; change B₀ x₀ H₀ - inner ℝ e 0 = B₀ x₀ H₀; simp
  have hB_zz : BFJForm B₀ z z = B₀ x₀ x₀ - ‖e‖ ^ 2 := by
    rw [bfjForm_apply]; change B₀ x₀ x₀ - inner ℝ e e = B₀ x₀ x₀ - ‖e‖ ^ 2
    rw [real_inner_self_eq_norm_sq]
  rw [hz_norm_sq, hB_H, hB_zz]
  have hxp_bd : ‖xp‖ ^ 2 ≤ (1 / cK) * (-B₀ x₀ x₀ + (B₀ x₀ H₀) ^ 2 / B₀ H₀ H₀) := by
    rw [hxp_sq] at hxp_norm
    have h1 : cK * ‖xp‖ ^ 2 ≤ -B₀ x₀ x₀ + (B₀ x₀ H₀) ^ 2 / B₀ H₀ H₀ := by linarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hcK_pos]
    linarith
  have hC1_id : 2 * a ^ 2 * ‖H₀‖ ^ 2 +
      (2 / cK + 1) * ((B₀ x₀ H₀) ^ 2 / B₀ H₀ H₀) = C₁ * (B₀ x₀ H₀) ^ 2 := by
    have h1 : 2 * a ^ 2 * ‖H₀‖ ^ 2 = (2 * ‖H₀‖ ^ 2 / (B₀ H₀ H₀) ^ 2) * (B₀ x₀ H₀) ^ 2 := by
      dsimp only [a]
      rw [div_pow]
      calc 2 * ((B₀ x₀ H₀) ^ 2 / (B₀ H₀ H₀) ^ 2) * ‖H₀‖ ^ 2
          = (2 * ‖H₀‖ ^ 2) * ((B₀ x₀ H₀) ^ 2 / (B₀ H₀ H₀) ^ 2) := by ring
        _ = (2 * ‖H₀‖ ^ 2) * (B₀ x₀ H₀) ^ 2 / (B₀ H₀ H₀) ^ 2 := (mul_div_assoc _ _ _).symm
        _ = (2 * ‖H₀‖ ^ 2 / (B₀ H₀ H₀) ^ 2) * (B₀ x₀ H₀) ^ 2 := by rw [div_mul_eq_mul_div, mul_comm]
    have h2 : (2 / cK + 1) * ((B₀ x₀ H₀) ^ 2 / B₀ H₀ H₀) =
        ((2 / cK + 1) / B₀ H₀ H₀) * (B₀ x₀ H₀) ^ 2 := by
      calc (2 / cK + 1) * ((B₀ x₀ H₀) ^ 2 / B₀ H₀ H₀)
          = (2 / cK + 1) * (B₀ x₀ H₀) ^ 2 / B₀ H₀ H₀ := (mul_div_assoc _ _ _).symm
        _ = ((2 / cK + 1) / B₀ H₀ H₀) * (B₀ x₀ H₀) ^ 2 := by rw [div_mul_eq_mul_div, mul_comm]
    rw [h1, h2, ← add_mul]
  have hX_le : -B₀ xp xp ≤ (B₀ x₀ H₀) ^ 2 / B₀ H₀ H₀ + (-(B₀ x₀ x₀ - ‖e‖ ^ 2)) := by
    rw [hxp_sq]; linarith [sq_nonneg ‖e‖]
  have hY_le : ‖e‖ ^ 2 ≤ (B₀ x₀ H₀) ^ 2 / B₀ H₀ H₀ + (-(B₀ x₀ x₀ - ‖e‖ ^ 2)) := by
    have hB₀_le : B₀ x₀ x₀ ≤ (B₀ x₀ H₀) ^ 2 / B₀ H₀ H₀ := by
      have : B₀ xp xp ≤ 0 := hB₀_hodge xp hxp_H
      linarith [hxp_sq]
    linarith
  have hcomb : (2 / cK) * (-B₀ xp xp) + ‖e‖ ^ 2 ≤
      (2 / cK + 1) * ((B₀ x₀ H₀) ^ 2 / B₀ H₀ H₀ + (-(B₀ x₀ x₀ - ‖e‖ ^ 2))) := by
    rcases le_total (-B₀ xp xp) (‖e‖ ^ 2) with hXY | hXY
    · have h1 : (2 / cK) * (-B₀ xp xp) + ‖e‖ ^ 2 ≤ (2 / cK + 1) * ‖e‖ ^ 2 := by
        have : 0 ≤ 2 / cK := div_nonneg (by norm_num) hcK_pos.le
        nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_left hY_le (by positivity))
    · have h1 : (2 / cK) * (-B₀ xp xp) + ‖e‖ ^ 2 ≤ (2 / cK + 1) * (-B₀ xp xp) := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hX_le (by positivity))
  calc ‖x₀‖ ^ 2 + ‖e‖ ^ 2
      ≤ (2 * a ^ 2 * ‖H₀‖ ^ 2 + 2 * ‖xp‖ ^ 2) + ‖e‖ ^ 2 := by linarith [hx₀_norm_le]
    _ ≤ 2 * a ^ 2 * ‖H₀‖ ^ 2 + (2 / cK) * (-B₀ xp xp) + ‖e‖ ^ 2 := by
        have h2xp' : 2 * ‖xp‖ ^ 2 ≤ (2 / cK) * (-B₀ xp xp) := by
          have h3 : cK * (2 * ‖xp‖ ^ 2) ≤ 2 * (-B₀ xp xp) := by linarith [hxp_norm]
          rw [div_mul_eq_mul_div, le_div_iff₀' hcK_pos]
          exact h3
        linarith
    _ ≤ 2 * a ^ 2 * ‖H₀‖ ^ 2 +
          (2 / cK + 1) * ((B₀ x₀ H₀) ^ 2 / B₀ H₀ H₀ + (-(B₀ x₀ x₀ - ‖e‖ ^ 2))) := by linarith [hcomb]
    _ = C₁ * (B₀ x₀ H₀) ^ 2 + C₂ * (-(B₀ x₀ x₀ - ‖e‖ ^ 2)) := by
        rw [mul_add, ← hC1_id]; dsimp only [C₂]; rw [add_assoc]

/-! ### Part 2: BFJ dynamical system, `eq:BFJ` spectral limits, and `v² = 0 ⇒ f^* v = v` -/

/-- A BFJ dynamical system on a `LorentzHilbertSpace`: a degree-`δ` pullback `fStar` and
pushforward `fStarAdj` (`δ > 1`, `f_* f^* = δ`) together with their isotropic spectral classes
`u, v` (`u^2 = v^2 = 0`, `f^* u = δ u`, `f_* u = u`, `f_* v = δ v`). -/
structure BFJSystem (L : LorentzHilbertSpace) where
  δ : ℝ
  hδ : 1 < δ
  u : L.H
  v : L.H
  fStar : L.H →L[ℝ] L.H
  fStarAdj : L.H →L[ℝ] L.H
  huu : L.B u u = 0
  hvv : L.B v v = 0
  huH : 0 < L.B u L.Hvec
  hvH : 0 < L.B v L.Hvec
  huv : 0 < L.B u v
  hadj : ∀ x y, L.B (fStar x) y = L.B x (fStarAdj y)
  hadj_comp : ∀ x, fStarAdj (fStar x) = δ • x
  hfStar_sq : ∀ x y, L.B (fStar x) (fStar y) = δ * L.B x y
  hfStarAdj_sq : ∀ x y, L.B (fStarAdj x) (fStarAdj y) = δ * L.B x y
  hfu : fStar u = δ • u
  hfu_adj : fStarAdj u = u
  hfv_adj : fStarAdj v = δ • v

namespace BFJSystem

variable {L : LorentzHilbertSpace} (sys : BFJSystem L)

/-- **Invariance of an isotropic eigenclass `v` (`main.tex`, lines 3027–3029)**:
if `w` is isotropic (`B w w = 0`) with `B w H > 0`, `B w u > 0`, and `f_* w = δ • w`,
then `f^* w = w`. -/
theorem isotropic_fstar_v_eq_v {w : L.H} (hww : L.B w w = 0) (hwH : 0 < L.B w L.Hvec)
    (hwu_pos : 0 < L.B w sys.u) (hfw_adj : sys.fStarAdj w = sys.δ • w) :
    sys.fStar w = w := by
  let x : L.H := sys.fStar w
  have hx_iso : L.B x x = 0 := by
    dsimp only [x]; rw [sys.hfStar_sq, hww, mul_zero]
  have hx_w : L.B x w = 0 := by
    dsimp only [x]
    calc L.B (sys.fStar w) w = L.B w (sys.fStarAdj w) := sys.hadj w w
      _ = L.B w (sys.δ • w) := by rw [hfw_adj]
      _ = sys.δ * L.B w w := by simp [map_smul, smul_eq_mul]
      _ = 0 := by rw [hww, mul_zero]
  have hx_u : L.B x sys.u = L.B w sys.u := by
    dsimp only [x]
    rw [sys.hadj, sys.hfu_adj]
  have hx_u_pos : 0 < L.B x sys.u := hx_u.symm ▸ hwu_pos
  have hx_ne : x ≠ 0 := by
    intro h0; rw [h0, map_zero] at hx_u_pos; exact lt_irrefl 0 hx_u_pos
  have hx_H_ne : L.B x L.Hvec ≠ 0 := L.dot_H_ne_zero_of_isotropic_ne_zero hx_iso hx_ne
  have hx_H_pos : 0 < L.B x L.Hvec := by
    by_contra hle
    push Not at hle
    have hx_H_neg : 0 < L.B (-x) L.Hvec := by
      rw [map_neg]
      exact neg_pos.mpr (lt_of_le_of_ne hle hx_H_ne)
    have hnx_iso : L.B (-x) (-x) = 0 := by simp [map_neg, hx_iso]
    have hnx_w : L.B (-x) w = 0 := by simp [map_neg, hx_w]
    have hw_nx : L.B w (-x) = 0 := by rw [L.symm w (-x), hnx_w]
    have hrig := L.closed_positive_cone_rigidity hnx_iso hx_H_neg hww.ge hwH hw_nx
    have h1 : L.B w sys.u = (L.B w L.Hvec / L.B (-x) L.Hvec) * L.B (-x) sys.u := by
      conv_lhs => rw [hrig]
      rw [map_smul]; rfl
    have h2 : L.B (-x) sys.u = -L.B x sys.u := by rw [map_neg]; rfl
    have hdiv_pos : 0 < L.B w L.Hvec / L.B (-x) L.Hvec := div_pos hwH hx_H_neg
    have h3 : (L.B w L.Hvec / L.B (-x) L.Hvec) * L.B (-x) sys.u < 0 := by
      rw [h2]
      exact mul_neg_of_pos_of_neg hdiv_pos (neg_lt_zero.mpr hx_u_pos)
    linarith [hwu_pos, h1, h3, hdiv_pos]
  have hprop : x = (L.B x L.Hvec / L.B w L.Hvec) • w :=
    L.closed_positive_cone_rigidity hww hwH hx_iso.ge hx_H_pos hx_w
  have hc : L.B x L.Hvec / L.B w L.Hvec = 1 := by
    have h1 : L.B w sys.u = (L.B x L.Hvec / L.B w L.Hvec) * L.B w sys.u := by
      calc L.B w sys.u = L.B x sys.u := hx_u.symm
        _ = L.B ((L.B x L.Hvec / L.B w L.Hvec) • w) sys.u := by conv_lhs => rw [hprop]
        _ = (L.B x L.Hvec / L.B w L.Hvec) * L.B w sys.u := by rw [map_smul]; rfl
    have h0 : (L.B x L.Hvec / L.B w L.Hvec - 1) * L.B w sys.u = 0 := by
      rw [sub_mul, one_mul]; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hwu_pos.ne')
  rw [hc, one_smul] at hprop
  exact hprop

theorem fv_eq_v : sys.fStar sys.v = sys.v :=
  sys.isotropic_fstar_v_eq_v sys.hvv sys.hvH (by rw [L.symm]; exact sys.huv) sys.hfv_adj

/-- Normalized pullback operator `T = δ⁻¹ • fStar`. -/
def T : L.H →L[ℝ] L.H := sys.δ⁻¹ • sys.fStar

/-- Normalized pushforward operator `S = δ⁻¹ • fStarAdj`. -/
def S : L.H →L[ℝ] L.H := sys.δ⁻¹ • sys.fStarAdj

/-- Normalized isotropic eigenclass `u₀ = (B u v)⁻¹ • u` satisfying `B u₀ v = 1`. -/
def u0 : L.H := (L.B sys.u sys.v)⁻¹ • sys.u

/-- Normalized isotropic eigenclass `v₀ = (B u v)⁻¹ • v` satisfying `B u v₀ = 1`. -/
def v0 : L.H := (L.B sys.u sys.v)⁻¹ • sys.v

theorem u0_v : L.B sys.u0 sys.v = 1 := by
  dsimp only [u0]
  rw [map_smul]; change (L.B sys.u sys.v)⁻¹ * L.B sys.u sys.v = 1
  exact inv_mul_cancel₀ sys.huv.ne'

theorem u_v0 : L.B sys.u sys.v0 = 1 := by
  dsimp only [v0]
  rw [map_smul]; change (L.B sys.u sys.v)⁻¹ * L.B sys.u sys.v = 1
  exact inv_mul_cancel₀ sys.huv.ne'

theorem u0_u0 : L.B sys.u0 sys.u0 = 0 := by
  dsimp only [u0]
  simp only [map_smul, clm_smul_apply, smul_eq_mul, sys.huu, mul_zero]

theorem v0_v0 : L.B sys.v0 sys.v0 = 0 := by
  dsimp only [v0]
  simp only [map_smul, clm_smul_apply, smul_eq_mul, sys.hvv, mul_zero]

theorem u0_H_pos : 0 < L.B sys.u0 L.Hvec := by
  dsimp only [u0]
  simp only [map_smul]
  exact mul_pos (inv_pos.mpr sys.huv) sys.huH

theorem v0_H_pos : 0 < L.B sys.v0 L.Hvec := by
  dsimp only [v0]
  simp only [map_smul]
  exact mul_pos (inv_pos.mpr sys.huv) sys.hvH

private theorem tendsto_inv_pow_zero {δ : ℝ} (hδ : 1 < δ) :
    Tendsto (fun n : ℕ => (δ⁻¹) ^ n) atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hδ)

private theorem pow_clm_smul {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (c : ℝ) (A : H →L[ℝ] H) : ∀ n : ℕ, ∀ x : H, ((c • A) ^ n) x = (c ^ n) • (A ^ n) x := by
  intro n x
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ((c • A) ^ (n + 1)) x = (c • A) (((c • A) ^ n) x) := by
      rw [pow_succ', clm_mul_apply]
    have h2 : (A ^ (n + 1)) x = A ((A ^ n) x) := by
      rw [pow_succ', clm_mul_apply]
    rw [h1, ih, map_smul, h2]
    simp only [clm_smul_apply, smul_smul, pow_succ']
    rw [mul_comm]

private theorem T_pow_smul (n : ℕ) (x : L.H) :
    (sys.T ^ n) x = (sys.δ⁻¹ ^ n) • (sys.fStar ^ n) x :=
  pow_clm_smul sys.δ⁻¹ sys.fStar n x

private theorem S_pow_smul (n : ℕ) (x : L.H) :
    (sys.S ^ n) x = (sys.δ⁻¹ ^ n) • (sys.fStarAdj ^ n) x :=
  pow_clm_smul sys.δ⁻¹ sys.fStarAdj n x

private theorem T_pow_B (n : ℕ) (x y : L.H) :
    L.B ((sys.T ^ n) x) ((sys.T ^ n) y) = (sys.δ⁻¹ ^ n) * L.B x y := by
  have hδ_ne : sys.δ ≠ 0 := by linarith [sys.hδ]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', clm_mul_apply, clm_mul_apply]
    have hstep : ∀ a b : L.H, L.B (sys.T a) (sys.T b) = sys.δ⁻¹ * L.B a b := by
      intro a b
      dsimp only [T]
      simp only [map_smul, clm_smul_apply, smul_eq_mul, sys.hfStar_sq]
      field_simp [hδ_ne]
    rw [hstep, ih, pow_succ]
    ring

private theorem S_pow_B (n : ℕ) (x y : L.H) :
    L.B ((sys.S ^ n) x) ((sys.S ^ n) y) = (sys.δ⁻¹ ^ n) * L.B x y := by
  have hδ_ne : sys.δ ≠ 0 := by linarith [sys.hδ]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', clm_mul_apply, clm_mul_apply]
    have hstep : ∀ a b : L.H, L.B (sys.S a) (sys.S b) = sys.δ⁻¹ * L.B a b := by
      intro a b
      dsimp only [S]
      simp only [map_smul, clm_smul_apply, smul_eq_mul, sys.hfStarAdj_sq]
      field_simp [hδ_ne]
    rw [hstep, ih, pow_succ]
    ring

private theorem T_pow_B_v (n : ℕ) (x : L.H) :
    L.B ((sys.T ^ n) x) sys.v = L.B x sys.v := by
  have hδ_ne : sys.δ ≠ 0 := by linarith [sys.hδ]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', clm_mul_apply]
    have hstep : L.B (sys.T ((sys.T ^ n) x)) sys.v = L.B ((sys.T ^ n) x) sys.v := by
      dsimp only [T]
      simp only [clm_smul_apply, map_smul, smul_eq_mul, sys.hadj, sys.hfv_adj]
      rw [← mul_assoc, inv_mul_cancel₀ hδ_ne, one_mul]
    rw [hstep, ih]

private theorem S_pow_B_u (n : ℕ) (x : L.H) :
    L.B ((sys.S ^ n) x) sys.u = L.B x sys.u := by
  have hδ_ne : sys.δ ≠ 0 := by linarith [sys.hδ]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', clm_mul_apply]
    have hstep : L.B (sys.S ((sys.S ^ n) x)) sys.u = L.B ((sys.S ^ n) x) sys.u := by
      change L.B (sys.δ⁻¹ • sys.fStarAdj ((sys.S ^ n) x)) sys.u = L.B ((sys.S ^ n) x) sys.u
      have hadj' : L.B (sys.fStarAdj ((sys.S ^ n) x)) sys.u =
          sys.δ * L.B ((sys.S ^ n) x) sys.u := by
        calc L.B (sys.fStarAdj ((sys.S ^ n) x)) sys.u
            = L.B sys.u (sys.fStarAdj ((sys.S ^ n) x)) := L.symm _ _
          _ = L.B (sys.fStar sys.u) ((sys.S ^ n) x) := (sys.hadj _ _).symm
          _ = L.B (sys.δ • sys.u) ((sys.S ^ n) x) := by rw [sys.hfu]
          _ = sys.δ * L.B sys.u ((sys.S ^ n) x) := by rw [map_smul]; rfl
          _ = sys.δ * L.B ((sys.S ^ n) x) sys.u := by rw [L.symm]
      rw [map_smul]
      change sys.δ⁻¹ * L.B (sys.fStarAdj ((sys.S ^ n) x)) sys.u = L.B ((sys.S ^ n) x) sys.u
      rw [hadj', ← mul_assoc, inv_mul_cancel₀ hδ_ne, one_mul]
    rw [hstep, ih]

private theorem T_pow_B_u0 (n : ℕ) (x : L.H) :
    L.B ((sys.T ^ n) x) sys.u0 = (sys.δ⁻¹ ^ n) * L.B x sys.u0 := by
  have hδ_ne : sys.δ ≠ 0 := by linarith [sys.hδ]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', clm_mul_apply]
    have hstep : L.B (sys.T ((sys.T ^ n) x)) sys.u0 = sys.δ⁻¹ * L.B ((sys.T ^ n) x) sys.u0 := by
      dsimp only [T, u0]
      simp only [clm_smul_apply, map_smul, smul_eq_mul, sys.hadj, sys.hfu_adj]
      ring
    rw [hstep, ih, pow_succ]
    ring

private theorem S_pow_B_v0 (n : ℕ) (x : L.H) :
    L.B ((sys.S ^ n) x) sys.v0 = (sys.δ⁻¹ ^ n) * L.B x sys.v0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', clm_mul_apply]
    have hstep : L.B (sys.S ((sys.S ^ n) x)) sys.v0 = sys.δ⁻¹ * L.B ((sys.S ^ n) x) sys.v0 := by
      change L.B (sys.δ⁻¹ • sys.fStarAdj ((sys.S ^ n) x)) sys.v0 = sys.δ⁻¹ * L.B ((sys.S ^ n) x) sys.v0
      dsimp only [v0]
      have hadj' : L.B (sys.fStarAdj ((sys.S ^ n) x)) sys.v = L.B ((sys.S ^ n) x) sys.v := by
        calc L.B (sys.fStarAdj ((sys.S ^ n) x)) sys.v
            = L.B sys.v (sys.fStarAdj ((sys.S ^ n) x)) := L.symm _ _
          _ = L.B (sys.fStar sys.v) ((sys.S ^ n) x) := (sys.hadj _ _).symm
          _ = L.B sys.v ((sys.S ^ n) x) := by rw [sys.fv_eq_v]
          _ = L.B ((sys.S ^ n) x) sys.v := L.symm _ _
      rw [map_smul, map_smul, map_smul]
      simp only [clm_smul_apply, smul_eq_mul]
      rw [hadj']
      ring
    rw [hstep, ih, pow_succ]
    ring

/-- **BFJ spectral limit for normalized pullbacks (`eq:BFJ`, `main.tex` lines 3021, 3025)**:
for every Cartier class `x : L.H`, `δ^{-n} (f^n)^* x → (B x v / B u v) • u` in Hilbert norm. -/
theorem bfj_limit_fstar (x : L.H) :
    Tendsto (fun n : ℕ => (sys.δ⁻¹ ^ n) • (sys.fStar ^ n) x) atTop
      (nhds ((L.B x sys.v / L.B sys.u sys.v) • sys.u)) := by
  let e : L.H := sys.v + sys.u0
  have hee : 0 < L.B e e := by
    have hexp : L.B e e = L.B sys.v sys.v + 2 * L.B sys.v sys.u0 + L.B sys.u0 sys.u0 := by
      dsimp only [e]
      simp only [map_add, clm_add_apply, L.symm sys.u0 sys.v]
      ring
    rw [hexp, sys.hvv, L.symm sys.v sys.u0, sys.u0_v, sys.u0_u0]
    norm_num
  have heH : 0 < L.B e L.Hvec := by
    dsimp only [e]
    rw [map_add]
    exact add_pos sys.hvH sys.u0_H_pos
  let z : ℕ → L.H := fun n => (sys.T ^ n) x - (L.B x sys.v) • sys.u0
  have hz_sq : ∀ n, L.B (z n) (z n) =
      (sys.δ⁻¹ ^ n) * (L.B x x - 2 * L.B x sys.v * L.B x sys.u0) := by
    intro n
    dsimp only [z]
    simp only [map_sub, map_smul, clm_sub_apply, clm_smul_apply, smul_eq_mul,
      sys.T_pow_B, sys.T_pow_B_u0, sys.u0_u0, L.symm sys.u0 ((sys.T ^ n) x)]
    ring
  have hz_e : ∀ n, L.B (z n) e = (sys.δ⁻¹ ^ n) * L.B x sys.u0 := by
    intro n
    have hu0v : L.B sys.u0 sys.v = 1 := sys.u0_v
    dsimp only [z, e]
    simp only [map_sub, map_smul, map_add, clm_sub_apply, clm_smul_apply,
      smul_eq_mul, sys.T_pow_B_v, sys.T_pow_B_u0, sys.u0_u0, hu0v, mul_one]
    ring
  have hinv0 := tendsto_inv_pow_zero sys.hδ
  have hz_sq_lim : Tendsto (fun n => L.B (z n) (z n)) atTop (nhds 0) := by
    have h := hinv0.mul_const (L.B x x - 2 * L.B x sys.v * L.B x sys.u0)
    simpa only [hz_sq, zero_mul] using h
  have hz_e_lim : Tendsto (fun n => L.B (z n) e) atTop (nhds 0) := by
    have h := hinv0.mul_const (L.B x sys.u0)
    simpa only [hz_e, zero_mul] using h
  have hz_lim : Tendsto z atTop (nhds 0) :=
    L.tendsto_zero_of_pos_class_tendsto_zero hee heH hz_sq_lim hz_e_lim
  have hsum := hz_lim.add_const ((L.B x sys.v) • sys.u0)
  have hfun : (fun n => z n + (L.B x sys.v) • sys.u0) =
      (fun n => (sys.δ⁻¹ ^ n) • (sys.fStar ^ n) x) := by
    funext n
    dsimp only [z]
    rw [sub_add_cancel, sys.T_pow_smul]
  have htgt : (0 : L.H) + (L.B x sys.v) • sys.u0 = (L.B x sys.v / L.B sys.u sys.v) • sys.u := by
    rw [zero_add]
    dsimp only [u0]
    rw [smul_smul, div_eq_mul_inv]
  rw [hfun, htgt] at hsum
  exact hsum

/-- **BFJ spectral limit for normalized pushforwards (`eq:BFJ`, `main.tex` lines 3022, 3025)**:
for every Cartier class `x : L.H`, `δ^{-n} (f^n)_* x → (B x u / B u v) • v` in Hilbert norm. -/
theorem bfj_limit_fstarAdj (x : L.H) :
    Tendsto (fun n : ℕ => (sys.δ⁻¹ ^ n) • (sys.fStarAdj ^ n) x) atTop
      (nhds ((L.B x sys.u / L.B sys.u sys.v) • sys.v)) := by
  let e : L.H := sys.u + sys.v0
  have hee : 0 < L.B e e := by
    have hexp : L.B e e = L.B sys.u sys.u + 2 * L.B sys.u sys.v0 + L.B sys.v0 sys.v0 := by
      dsimp only [e]
      simp only [map_add, clm_add_apply, L.symm sys.v0 sys.u]
      ring
    rw [hexp, sys.huu, sys.u_v0, sys.v0_v0]
    norm_num
  have heH : 0 < L.B e L.Hvec := by
    dsimp only [e]
    rw [map_add]
    exact add_pos sys.huH sys.v0_H_pos
  let z : ℕ → L.H := fun n => (sys.S ^ n) x - (L.B x sys.u) • sys.v0
  have hz_sq : ∀ n, L.B (z n) (z n) =
      (sys.δ⁻¹ ^ n) * (L.B x x - 2 * L.B x sys.u * L.B x sys.v0) := by
    intro n
    dsimp only [z]
    simp only [map_sub, map_smul, clm_sub_apply, clm_smul_apply, smul_eq_mul,
      sys.S_pow_B, sys.S_pow_B_v0, sys.v0_v0, L.symm sys.v0 ((sys.S ^ n) x)]
    ring
  have hz_e : ∀ n, L.B (z n) e = (sys.δ⁻¹ ^ n) * L.B x sys.v0 := by
    intro n
    have huv0 : L.B sys.u sys.v0 = 1 := sys.u_v0
    dsimp only [z, e]
    simp only [map_sub, map_smul, map_add, clm_sub_apply, clm_smul_apply,
      smul_eq_mul, sys.S_pow_B_u, sys.S_pow_B_v0, sys.v0_v0]
    rw [L.symm sys.v0 sys.u, huv0]
    ring
  have hinv0 := tendsto_inv_pow_zero sys.hδ
  have hz_sq_lim : Tendsto (fun n => L.B (z n) (z n)) atTop (nhds 0) := by
    have h := hinv0.mul_const (L.B x x - 2 * L.B x sys.u * L.B x sys.v0)
    simpa only [hz_sq, zero_mul] using h
  have hz_e_lim : Tendsto (fun n => L.B (z n) e) atTop (nhds 0) := by
    have h := hinv0.mul_const (L.B x sys.v0)
    simpa only [hz_e, zero_mul] using h
  have hz_lim : Tendsto z atTop (nhds 0) :=
    L.tendsto_zero_of_pos_class_tendsto_zero hee heH hz_sq_lim hz_e_lim
  have hsum := hz_lim.add_const ((L.B x sys.u) • sys.v0)
  have hfun : (fun n => z n + (L.B x sys.u) • sys.v0) =
      (fun n => (sys.δ⁻¹ ^ n) • (sys.fStarAdj ^ n) x) := by
    funext n
    dsimp only [z]
    rw [sub_add_cancel, sys.S_pow_smul]
  have htgt : (0 : L.H) + (L.B x sys.u) • sys.v0 = (L.B x sys.u / L.B sys.u sys.v) • sys.v := by
    rw [zero_add]
    dsimp only [v0]
    rw [smul_smul, div_eq_mul_inv]
  rw [hfun, htgt] at hsum
  exact hsum

/-- If `B v v ≠ 0`, then `0 < B v v` (from `(eq:BFJ)` and `H^2 > 0`). -/
theorem v_sq_pos_of_ne_zero (hv_ne : L.B sys.v sys.v ≠ 0) : 0 < L.B sys.v sys.v := by
  have hδ_pos : 0 < sys.δ := by linarith [sys.hδ]
  let c : ℝ := L.B L.Hvec sys.u / L.B sys.u sys.v
  have hc_pos : 0 < c := div_pos (by rw [L.symm]; exact sys.huH) sys.huv
  have hlim_norm := sys.bfj_limit_fstarAdj L.Hvec
  have hnum : Tendsto
      (fun n => L.B ((sys.δ⁻¹ ^ n) • (sys.fStarAdj ^ n) L.Hvec)
        ((sys.δ⁻¹ ^ n) • (sys.fStarAdj ^ n) L.Hvec))
      atTop (nhds (c ^ 2 * L.B sys.v sys.v)) := by
    have hcont : Continuous (fun p : L.H × L.H => L.B p.1 p.2) := (L.B).continuous₂
    have h1 : Tendsto (fun n => L.B ((sys.δ⁻¹ ^ n) • (sys.fStarAdj ^ n) L.Hvec)
        ((sys.δ⁻¹ ^ n) • (sys.fStarAdj ^ n) L.Hvec))
        atTop (nhds (L.B (c • sys.v) (c • sys.v))) :=
      (hcont.tendsto _).comp (hlim_norm.prodMk_nhds hlim_norm)
    have hval : L.B (c • sys.v) (c • sys.v) = c ^ 2 * L.B sys.v sys.v := by
      simp only [map_smul, clm_smul_apply, smul_eq_mul]; ring
    rwa [hval] at h1
  have hnn : ∀ n, 0 ≤ L.B ((sys.δ⁻¹ ^ n) • (sys.fStarAdj ^ n) L.Hvec)
      ((sys.δ⁻¹ ^ n) • (sys.fStarAdj ^ n) L.Hvec) := fun n => by
    rw [← sys.S_pow_smul n L.Hvec, sys.S_pow_B]
    exact mul_nonneg (pow_nonneg (inv_pos.mpr hδ_pos).le n) L.H_sq_pos.le
  have hge := ge_of_tendsto hnum (Eventually.of_forall hnn)
  by_contra hle
  push Not at hle
  have hneg : c ^ 2 * L.B sys.v sys.v < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_pos hc_pos) (lt_of_le_of_ne hle hv_ne)
  linarith

/-- **Existence of a large iterate `B = (f^l)_* H` with `B^2 > C B H` when `v^2 ≠ 0`
(`main.tex`, lines 3035–3036)**: the ratio `((f^n)_* H)^2 / ((f^n)_* H · H)` converges to `v^2 > 0`,
so for every `C < v^2` there exists `l : ℕ` with `C * B ((f_*^l) H) H < B ((f_*^l) H) ((f_*^l) H)`. -/
theorem exists_iterate_B_sq_gt_mul_BH_of_v_sq_ne_zero (hv_ne : L.B sys.v sys.v ≠ 0)
    {C : ℝ} (_hC_lt : C < L.B sys.v sys.v) :
    ∃ l : ℕ, 1 ≤ l ∧ C * L.B ((sys.fStarAdj ^ l) L.Hvec) L.Hvec <
      L.B ((sys.fStarAdj ^ l) L.Hvec) ((sys.fStarAdj ^ l) L.Hvec) := by
  have hδ_pos : 0 < sys.δ := by linarith [sys.hδ]
  let c : ℝ := L.B L.Hvec sys.u / L.B sys.u sys.v
  have hc_pos : 0 < c := div_pos (by rw [L.symm]; exact sys.huH) sys.huv
  have hlim_norm := sys.bfj_limit_fstarAdj L.Hvec
  have hden_raw : Tendsto
      (fun n => L.B ((sys.δ⁻¹ ^ n) • (sys.fStarAdj ^ n) L.Hvec) L.Hvec)
      atTop (nhds (c * L.B sys.v L.Hvec)) := by
    have h1 := ((L.B.flip L.Hvec).continuous.tendsto _).comp hlim_norm
    have hfun : (L.B.flip L.Hvec ∘ fun n => (sys.δ⁻¹ ^ n) • (sys.fStarAdj ^ n) L.Hvec) =
        (fun n => L.B ((sys.δ⁻¹ ^ n) • (sys.fStarAdj ^ n) L.Hvec) L.Hvec) := rfl
    rw [hfun] at h1
    have hval : L.B (c • sys.v) L.Hvec = c * L.B sys.v L.Hvec := by
      simp [map_smul, smul_eq_mul]
    change Tendsto _ atTop (nhds (L.B (c • sys.v) L.Hvec)) at h1
    rwa [hval] at h1
  have hnum : Tendsto
      (fun n => L.B ((sys.δ⁻¹ ^ n) • (sys.fStarAdj ^ n) L.Hvec)
        ((sys.δ⁻¹ ^ n) • (sys.fStarAdj ^ n) L.Hvec))
      atTop (nhds (c ^ 2 * L.B sys.v sys.v)) := by
    have hcont : Continuous (fun p : L.H × L.H => L.B p.1 p.2) := (L.B).continuous₂
    have h1 : Tendsto (fun n => L.B ((sys.δ⁻¹ ^ n) • (sys.fStarAdj ^ n) L.Hvec)
        ((sys.δ⁻¹ ^ n) • (sys.fStarAdj ^ n) L.Hvec))
        atTop (nhds (L.B (c • sys.v) (c • sys.v))) :=
      (hcont.tendsto _).comp (hlim_norm.prodMk_nhds hlim_norm)
    have hval : L.B (c • sys.v) (c • sys.v) = c ^ 2 * L.B sys.v sys.v := by
      simp only [map_smul, clm_smul_apply, smul_eq_mul]; ring
    rwa [hval] at h1
  have hden : Tendsto (fun n => (sys.δ⁻¹ ^ n) * L.B ((sys.fStarAdj ^ n) L.Hvec) L.Hvec)
      atTop (nhds (c * L.B sys.v L.Hvec)) :=
    hden_raw.congr fun n => by simp only [map_smul, clm_smul_apply, smul_eq_mul]
  have hratio_pos : Tendsto
      (fun n => L.B ((sys.δ⁻¹ ^ n) • (sys.fStarAdj ^ n) L.Hvec)
        ((sys.δ⁻¹ ^ n) • (sys.fStarAdj ^ n) L.Hvec) /
        L.B ((sys.δ⁻¹ ^ n) • (sys.fStarAdj ^ n) L.Hvec) L.Hvec)
      atTop (nhds (c * L.B sys.v sys.v / L.B sys.v L.Hvec)) := by
    have hdiv := hnum.div hden_raw (mul_pos hc_pos sys.hvH).ne'
    have hEq : (c ^ 2 * L.B sys.v sys.v) / (c * L.B sys.v L.Hvec) =
        c * L.B sys.v sys.v / L.B sys.v L.Hvec := by
      rw [sq, mul_assoc, mul_div_mul_left _ _ hc_pos.ne']
    rwa [hEq] at hdiv
  have hlim_pos : 0 < c * L.B sys.v sys.v / L.B sys.v L.Hvec :=
    div_pos (mul_pos hc_pos (sys.v_sq_pos_of_ne_zero hv_ne)) sys.hvH
  have hratio_top : Tendsto
      (fun n => L.B ((sys.fStarAdj ^ n) L.Hvec) ((sys.fStarAdj ^ n) L.Hvec) /
        L.B ((sys.fStarAdj ^ n) L.Hvec) L.Hvec)
      atTop atTop := by
    have hmul := hratio_pos.pos_mul_atTop hlim_pos (tendsto_pow_atTop_atTop_of_one_lt sys.hδ)
    refine hmul.congr' ?_
    filter_upwards [hden.eventually (eventually_gt_nhds (mul_pos hc_pos sys.hvH))] with n hn
    have hBH_pos : 0 < L.B ((sys.fStarAdj ^ n) L.Hvec) L.Hvec :=
      pos_of_mul_pos_right hn (pow_nonneg (inv_pos.mpr hδ_pos).le n)
    have hδn : sys.δ ^ n ≠ 0 := (pow_pos hδ_pos n).ne'
    have hnum_eq : L.B ((sys.δ⁻¹ ^ n) • (sys.fStarAdj ^ n) L.Hvec)
        ((sys.δ⁻¹ ^ n) • (sys.fStarAdj ^ n) L.Hvec) =
        (sys.δ⁻¹ ^ n) ^ 2 * L.B ((sys.fStarAdj ^ n) L.Hvec) ((sys.fStarAdj ^ n) L.Hvec) := by
      simp only [map_smul, clm_smul_apply, smul_eq_mul]; ring
    have hden_eq : L.B ((sys.δ⁻¹ ^ n) • (sys.fStarAdj ^ n) L.Hvec) L.Hvec =
        sys.δ⁻¹ ^ n * L.B ((sys.fStarAdj ^ n) L.Hvec) L.Hvec := by
      simp only [map_smul, clm_smul_apply, smul_eq_mul]
    rw [hnum_eq, hden_eq]
    simp only [inv_pow]
    field_simp [hδn, hBH_pos.ne']
  obtain ⟨l, ⟨hl, hlden⟩, hl1⟩ :=
    (((hratio_top.eventually (eventually_gt_atTop C)).and
      (hden.eventually (eventually_gt_nhds (mul_pos hc_pos sys.hvH)))).and
      (eventually_ge_atTop 1)).exists
  have hBH_pos : 0 < L.B ((sys.fStarAdj ^ l) L.Hvec) L.Hvec :=
    pos_of_mul_pos_right hlden (pow_nonneg (inv_pos.mpr hδ_pos).le l)
  exact ⟨l, hl1, (lt_div_iff₀ hBH_pos).mp hl⟩

end BFJSystem

/-! ### Part 3: Rapid height-growth regime (`eq:rapid`, `main.tex` lines 3031–3056) -/

section RapidCase

/-- **Subexponential density of slow blocks (`main.tex`, lines 3033–3034)**:
if `1 < δ`, `1 ≤ e j ≤ δ`, and for every `ε ∈ (0, δ - 1)` eventually `(δ - ε) ^ i ≤ ∏_{j < i} e j`,
then for every `η > 0` and `ρ > 0`, eventually `#{j < i | e j < δ - η} ≤ ρ * i`. -/
theorem rapid_subexponential_bad_blocks {δ : ℝ} (hδ : 1 < δ) {e : ℕ → ℝ}
    (he_ge : ∀ j, 1 ≤ e j) (he_le : ∀ j, e j ≤ δ)
    (hprod : ∀ ε : ℝ, 0 < ε → ε < δ - 1 → ∀ᶠ i in atTop,
      (δ - ε) ^ i ≤ ∏ j ∈ Finset.range i, e j) :
    ∀ η : ℝ, 0 < η → ∀ ρ : ℝ, 0 < ρ →
      ∀ᶠ i in atTop, ((Finset.range i).filter (fun j => e j < δ - η)).card ≤ ρ * (i : ℝ) := by
  intro η hη ρ hρ
  by_cases hρ1 : 1 ≤ ρ
  · refine Eventually.of_forall fun i => ?_
    have hcard : (((Finset.range i).filter (fun j => e j < δ - η)).card : ℝ) ≤ (i : ℝ) := by
      exact_mod_cast le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
    exact hcard.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) i])
  push Not at hρ1
  let η₀ : ℝ := min η ((δ - 1) / 2)
  have hη₀_pos : 0 < η₀ := lt_min hη (by linarith)
  have hη₀_lt : η₀ < δ - 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hδ_sub_pos : 0 < δ - η₀ := by linarith
  have hδ_sub_gt1 : 1 < δ - η₀ := by linarith
  have hlog_lt : Real.log (δ - η₀) < Real.log δ :=
    Real.log_lt_log hδ_sub_pos (by linarith)
  let L : ℝ := (1 - ρ) * Real.log δ + ρ * Real.log (δ - η₀)
  have hL_lt : L < Real.log δ := by
    dsimp only [L]
    have : ρ * (Real.log (δ - η₀) - Real.log δ) < 0 :=
      mul_neg_of_pos_of_neg hρ (sub_neg.mpr hlog_lt)
    linarith
  let M : ℝ := Real.exp L
  have hM_gt1 : 1 < M := by
    dsimp only [M]
    rw [← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    have h1 : 0 < Real.log (δ - η₀) := Real.log_pos hδ_sub_gt1
    have h2 : 0 < (1 - ρ) * (Real.log δ - Real.log (δ - η₀)) :=
      mul_pos (sub_pos.mpr hρ1) (sub_pos.mpr hlog_lt)
    have h3 : L = (1 - ρ) * (Real.log δ - Real.log (δ - η₀)) + Real.log (δ - η₀) := by
      dsimp only [L]; ring
    linarith
  have hM_lt : M < δ := by
    dsimp only [M]
    rw [← Real.exp_log (by linarith : 0 < δ)]
    exact Real.exp_lt_exp.mpr hL_lt
  let ε : ℝ := (δ - M) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hε_lt : ε < δ - 1 := by dsimp only [ε]; linarith
  have hL_lt_log : L < Real.log (δ - ε) := by
    have hM_pos : 0 < M := Real.exp_pos L
    have h1 : M < δ - ε := by dsimp only [ε]; linarith
    calc L = Real.log M := (Real.log_exp L).symm
      _ < Real.log (δ - ε) := Real.log_lt_log hM_pos h1
  by_contra hcon
  have hfreq : ∃ᶠ i : ℕ in atTop,
      ρ * (i : ℝ) < (((Finset.range i).filter (fun j => e j < δ - η)).card : ℝ) :=
    (Filter.not_eventually.mp hcon).mono fun i hi => not_le.mp hi
  have hpos_freq : ∃ᶠ i : ℕ in atTop,
      0 < i ∧
      ρ * (i : ℝ) < (((Finset.range i).filter (fun j => e j < δ - η)).card : ℝ) ∧
      (δ - ε) ^ i ≤ ∏ j ∈ Finset.range i, e j :=
    (hfreq.and_eventually ((eventually_gt_atTop 0).and (hprod ε hε_pos hε_lt))).mono
      fun i ⟨hc, hi, hp⟩ => ⟨hi, hc, hp⟩
  obtain ⟨i, hi_pos, hcard_gt, hprod_i⟩ := hpos_freq.exists
  let S := (Finset.range i).filter (fun j => e j < δ - η)
  let T := (Finset.range i).filter (fun j => ¬ e j < δ - η)
  have hdisj : Disjoint S T := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : S ∪ T = Finset.range i := by
    ext j; simp only [S, T, Finset.mem_union, Finset.mem_filter]; tauto
  have hcard_sum : S.card + T.card = i := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hprod_le : ∏ j ∈ Finset.range i, e j ≤ (δ - η₀) ^ S.card * δ ^ T.card := by
    rw [← hunion, Finset.prod_union hdisj]
    have hS : ∏ j ∈ S, e j ≤ ∏ _j ∈ S, (δ - η₀) :=
      real_prod_le_prod S e (fun _ => δ - η₀) (fun j _ => by linarith [he_ge j]) fun j hj => by
        have hlt : e j < δ - η := (Finset.mem_filter.mp hj).2
        have hmin : η₀ ≤ η := min_le_left _ _
        dsimp only [η₀]; linarith
    have hT : ∏ j ∈ T, e j ≤ ∏ _j ∈ T, δ :=
      real_prod_le_prod T e (fun _ => δ) (fun j _ => by linarith [he_ge j]) fun j _ => he_le j
    rw [Finset.prod_const] at hS
    rw [Finset.prod_const] at hT
    exact mul_le_mul hS hT (Finset.prod_nonneg fun j _ => by linarith [he_ge j]) (by positivity)
  have hlog_i := Real.log_le_log (pow_pos (by linarith : 0 < δ - ε) i) (hprod_i.trans hprod_le)
  rw [Real.log_pow, Real.log_mul (pow_pos hδ_sub_pos S.card).ne' (pow_pos (by linarith : 0 < δ) T.card).ne',
    Real.log_pow, Real.log_pow] at hlog_i
  have hcast_sum : (S.card : ℝ) + (T.card : ℝ) = (i : ℝ) := by exact_mod_cast hcard_sum
  have hlog_diff_pos : 0 < Real.log δ - Real.log (δ - η₀) := sub_pos.mpr hlog_lt
  have hScard_gt : ρ * (i : ℝ) < (S.card : ℝ) := hcard_gt
  have hi_pos' : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi_pos
  have hstrict : (i : ℝ) * Real.log (δ - ε) < (i : ℝ) * L := by
    have h1 : (S.card : ℝ) * (Real.log δ - Real.log (δ - η₀)) >
        ρ * (i : ℝ) * (Real.log δ - Real.log (δ - η₀)) :=
      mul_lt_mul_of_pos_right hScard_gt hlog_diff_pos
    have h2 : (i : ℝ) * Real.log (δ - ε) ≤
        (i : ℝ) * Real.log δ - (S.card : ℝ) * (Real.log δ - Real.log (δ - η₀)) := by
      have hT_eq : (T.card : ℝ) = (i : ℝ) - (S.card : ℝ) := by linarith
      rw [hT_eq] at hlog_i
      linarith
    dsimp only [L]
    nlinarith
  have hlt_L : Real.log (δ - ε) < L := lt_of_mul_lt_mul_left hstrict hi_pos'.le
  linarith

/-- If `bad i` is witnessed by one of `l` consecutive indices satisfying `e (i + k) < δ - η`
with `η > 0`, then `bad` also has sublinear density (`∀ ρ > 0, ∀ᶠ n, #{i < n | bad i} ≤ ρ * n`). -/
theorem rapid_block_density_zero {δ η : ℝ} (hη : 0 < η) {e : ℕ → ℝ} {bad : ℕ → Prop}
    [DecidablePred bad] {l : ℕ} (hl : 0 < l)
    (hsub : ∀ η' > 0, ∀ ρ > 0, ∀ᶠ n in atTop,
      ((Finset.range n).filter (fun j => e j < δ - η')).card ≤ ρ * (n : ℝ))
    (hwit : ∀ i, bad i → ∃ k < l, e (i + k) < δ - η) :
    ∀ ρ > 0, ∀ᶠ n in atTop,
      ((Finset.range n).filter (fun i => bad i)).card ≤ ρ * (n : ℝ) := by
  intro ρ hρ
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  let ρ' : ℝ := ρ / (2 * (l : ℝ))
  have hρ'_pos : 0 < ρ' := div_pos hρ (by positivity)
  have hshift : ∀ᶠ n in atTop,
      ((Finset.range (n + l)).filter (fun j => e j < δ - η)).card ≤ ρ' * ((n + l : ℕ) : ℝ) :=
    (tendsto_add_atTop_nat l).eventually (hsub η hη ρ' hρ'_pos)
  filter_upwards [hshift, eventually_ge_atTop (Nat.ceil (l : ℝ) + 1)] with n hEn hn_big
  let B := (Finset.range n).filter (fun i => bad i)
  let E := (Finset.range (n + l)).filter (fun j => e j < δ - η)
  have hB_sub : B ⊆ (E ×ˢ Finset.range l).image (fun p => p.1 - p.2) := by
    intro i hiB
    obtain ⟨hi_lt, hbi⟩ := Finset.mem_filter.mp hiB
    obtain ⟨k, hkl, hek⟩ := hwit i hbi
    refine Finset.mem_image.mpr ⟨(i + k, k), Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr hkl⟩,
      Nat.add_sub_cancel i k⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hi_lt; omega), hek⟩
  have hB_card : B.card ≤ l * E.card := by
    calc B.card ≤ ((E ×ˢ Finset.range l).image (fun p => p.1 - p.2)).card :=
          Finset.card_le_card hB_sub
      _ ≤ (E ×ˢ Finset.range l).card := Finset.card_image_le
      _ = E.card * l := by rw [Finset.card_product, Finset.card_range]
      _ = l * E.card := Nat.mul_comm _ _
  have hB_card_r : (B.card : ℝ) ≤ (l : ℝ) * (E.card : ℝ) := by exact_mod_cast hB_card
  have hEn_r : (E.card : ℝ) ≤ ρ' * ((n : ℝ) + (l : ℝ)) := by
    simpa [Nat.cast_add] using hEn
  have hbound : (B.card : ℝ) ≤ (ρ / 2) * (n : ℝ) + (ρ / 2) * (l : ℝ) := by
    have hmul : (l : ℝ) * (ρ' * ((n : ℝ) + (l : ℝ))) = (ρ / 2) * (n : ℝ) + (ρ / 2) * (l : ℝ) := by
      dsimp only [ρ']; field_simp [hl_pos.ne']
    calc (B.card : ℝ) ≤ (l : ℝ) * (E.card : ℝ) := hB_card_r
      _ ≤ (l : ℝ) * (ρ' * ((n : ℝ) + (l : ℝ))) :=
          mul_le_mul_of_nonneg_left hEn_r hl_pos.le
      _ = (ρ / 2) * (n : ℝ) + (ρ / 2) * (l : ℝ) := hmul
  have hl_lt_n : (l : ℝ) < (n : ℝ) := by
    have h1 : (Nat.ceil (l : ℝ) + 1 : ℕ) ≤ n := hn_big
    have h2 : (l : ℝ) ≤ (Nat.ceil (l : ℝ) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (l : ℝ) : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  nlinarith

/-- **Exponential lower bound from full-block growth (`eq:fullblock`, `main.tex` lines 3043–3056)**:
if `l ≥ 1`, `0 < c₁`, `0 < c_l`, `∀ i, 0 < D i`, `c₁ * D i ≤ D (i + 1)`, `c_l * D i ≤ D (i + l)`,
`¬ bad i → 2 * D i ≤ D (i + l)`, and `bad` has sublinear density, then there exist `c₀ > 0`
and `γ > 1` such that eventually `c₀ * γ ^ i ≤ D i`. -/
theorem rapid_fullblock_exponential_lower {D : ℕ → ℝ} {c₁ C₁ c_l : ℝ} {bad : ℕ → Prop}
    [DecidablePred bad] {l : ℕ} (hl : 0 < l)
    (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hc_l : 0 < c_l)
    (hD_pos : ∀ i, 0 < D i)
    (hstep1 : ∀ i, c₁ * D i ≤ D (i + 1))
    (hstep1_up : ∀ i, D (i + 1) ≤ C₁ * D i)
    (hstep_l : ∀ i, c_l * D i ≤ D (i + l))
    (hgood : ∀ i, ¬ bad i → 2 * D i ≤ D (i + l))
    (hdens : ∀ ρ > 0, ∀ᶠ n in atTop,
      ((Finset.range n).filter (fun i => bad i)).card ≤ ρ * (n : ℝ)) :
    ∃ c₀ γ : ℝ, 0 < c₀ ∧ 1 < γ ∧ ∀ᶠ i in atTop, c₀ * γ ^ i ≤ D i := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  let A₀ : ℝ := Real.log 2
  have hA₀_pos : 0 < A₀ := Real.log_pos one_lt_two
  let Δ : ℝ := |Real.log 2 - Real.log c_l| + 1
  have hΔ_pos : 0 < Δ := by positivity
  let ε : ℝ := min (1 / 2) (A₀ / (2 * Δ))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hA₀_pos (by positivity))
  have hε_le_A : ε * Δ ≤ A₀ / 2 := by
    have h1 : ε ≤ A₀ / (2 * Δ) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * Δ)).mp h1
    linarith
  let A : ℝ := A₀ - ε * Δ
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  let L : ℕ → ℝ := fun i => Real.log (D i)
  have hL_step : ∀ i, Real.log 2 - (if bad i then Δ else 0) ≤ L (i + l) - L i := by
    intro i
    by_cases hb : bad i
    · simp only [hb, ↓reduceIte]
      have hlog := Real.log_le_log (mul_pos hc_l (hD_pos i)) (hstep_l i)
      rw [Real.log_mul hc_l.ne' (hD_pos i).ne'] at hlog
      have h1 : Real.log 2 - Real.log c_l ≤ Δ := by
        dsimp only [Δ]; exact (le_abs_self _).trans (by linarith)
      dsimp only [L]
      linarith
    · simp only [hb, ↓reduceIte, sub_zero]
      have hlog := Real.log_le_log (mul_pos two_pos (hD_pos i)) (hgood i hb)
      rw [Real.log_mul two_ne_zero (hD_pos i).ne'] at hlog
      dsimp only [L]
      linarith
  have hL_tele : ∀ r q : ℕ,
      (q : ℝ) * Real.log 2 - (((Finset.range q).filter (fun k => bad (r + k * l))).card : ℝ) * Δ ≤
        L (r + q * l) - L r := by
    intro r q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show r + (q + 1) * l = (r + q * l) + l by ring]
      have hstep := hL_step (r + q * l)
      have hcard_succ : (((Finset.range (q + 1)).filter (fun k => bad (r + k * l))).card : ℝ) =
          (((Finset.range q).filter (fun k => bad (r + k * l))).card : ℝ) +
            if bad (r + q * l) then 1 else 0 := by
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (by simp)]; push_cast; rfl
        · simp
      rw [hcard_succ]
      by_cases hb : bad (r + q * l)
      · simp only [hb, ↓reduceIte] at hstep ⊢
        push_cast
        linarith
      · simp only [hb, ↓reduceIte, sub_zero] at hstep ⊢
        push_cast
        linarith
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp (hdens ε hε_pos)
  let m : ℝ := (Finset.range l).inf' (Finset.nonempty_range_iff.mpr hl.ne') L
  have hm_le : ∀ r < l, m ≤ L r := fun r hr =>
    Finset.inf'_le L (Finset.mem_range.mpr hr)
  have hex_r : ∀ q : ℕ, Q₀ ≤ q * l → ∃ r < l, A * (q : ℝ) + m ≤ L (q * l + r) := by
    intro q hq_big
    let Btot := (Finset.range (q * l)).filter (fun i => bad i)
    have hBtot_sum : Btot.card =
        ∑ r ∈ Finset.range l, ((Finset.range q).filter (fun k => bad (r + k * l))).card := by
      symm
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun (p : Sigma (fun _ : ℕ => ℕ)) _ => p.1 + p.2 * l) ?_ ?_ ?_
      · rintro ⟨r, k⟩ hp
        obtain ⟨hr, hk⟩ := Finset.mem_sigma.mp hp
        have hb : bad (r + k * l) := (Finset.mem_filter.mp hk).2
        have hk_lt : k < q := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        have hr_lt : r < l := Finset.mem_range.mp hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
          calc r + k * l < l + k * l := Nat.add_lt_add_right hr_lt _
            _ = (k + 1) * l := by ring
            _ ≤ q * l := Nat.mul_le_mul_right l hk_lt), hb⟩
      · rintro ⟨r₁, k₁⟩ hp₁ ⟨r₂, k₂⟩ hp₂ heq
        have hr₁ : r₁ < l := Finset.mem_range.mp (Finset.mem_sigma.mp hp₁).1
        have hr₂ : r₂ < l := Finset.mem_range.mp (Finset.mem_sigma.mp hp₂).1
        have hmod : (r₁ + k₁ * l) % l = (r₂ + k₂ * l) % l := congrArg (· % l) heq
        rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hmod
        subst hmod
        have hmul : k₁ * l = k₂ * l := Nat.add_left_cancel heq
        have hk : k₁ = k₂ := Nat.eq_of_mul_eq_mul_right hl hmul
        subst hk; rfl
      · intro i hi
        obtain ⟨hi_lt, hbi⟩ := Finset.mem_filter.mp hi
        have hi_lt' : i < q * l := Finset.mem_range.mp hi_lt
        refine ⟨⟨i % l, i / l⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt i hl), ?_⟩, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])),
            by rwa [Nat.mod_add_div' i l]⟩
        · exact Nat.mod_add_div' i l
    have hsum_le : (∑ r ∈ Finset.range l,
        (((Finset.range q).filter (fun k => bad (r + k * l))).card : ℝ)) ≤ ε * ((q : ℝ) * (l : ℝ)) := by
      have h1 : (∑ r ∈ Finset.range l,
          (((Finset.range q).filter (fun k => bad (r + k * l))).card : ℝ)) = (Btot.card : ℝ) := by
        rw [hBtot_sum, Nat.cast_sum]
      rw [h1]
      have h2 : (Btot.card : ℝ) ≤ ε * ((q * l : ℕ) : ℝ) := hQ₀ (q * l) hq_big
      simpa [Nat.cast_mul] using h2
    by_contra hnone
    push Not at hnone
    have hsum_gt : ∑ r ∈ Finset.range l, (L (q * l + r) - L r) < (l : ℝ) * (A * (q : ℝ)) := by
      calc ∑ r ∈ Finset.range l, (L (q * l + r) - L r)
          < ∑ _r ∈ Finset.range l, (A * (q : ℝ)) := by
            refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hl.ne') fun r hr => ?_
            have hrl : r < l := Finset.mem_range.mp hr
            have h1 : L (q * l + r) < A * (q : ℝ) + m := hnone r hrl
            have h2 : m ≤ L r := hm_le r hrl
            linarith
        _ = (l : ℝ) * (A * (q : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_tele : (l : ℝ) * ((q : ℝ) * A₀) -
        (∑ r ∈ Finset.range l, (((Finset.range q).filter (fun k => bad (r + k * l))).card : ℝ)) * Δ ≤
        ∑ r ∈ Finset.range l, (L (q * l + r) - L r) := by
      have h1 := Finset.sum_le_sum fun r (_ : r ∈ Finset.range l) => hL_tele r q
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      have hcomm : ∑ r ∈ Finset.range l, L (r + q * l) = ∑ r ∈ Finset.range l, L (q * l + r) :=
        Finset.sum_congr rfl fun r _ => by rw [add_comm]
      rw [hcomm, ← Finset.sum_sub_distrib] at h1
      dsimp only [A₀]
      rw [← mul_assoc]
      exact h1
    have hlow : (l : ℝ) * (A * (q : ℝ)) ≤ ∑ r ∈ Finset.range l, (L (q * l + r) - L r) := by
      have h1 := mul_le_mul_of_nonneg_right hsum_le hΔ_pos.le
      have h2 : (l : ℝ) * ((q : ℝ) * A₀) - ε * ((q : ℝ) * (l : ℝ)) * Δ =
          (l : ℝ) * (A * (q : ℝ)) := by
        dsimp only [A]; ring
      linarith
    linarith
  have hL_walk : ∀ i k : ℕ, L i + (k : ℝ) * Real.log c₁ ≤ L (i + k) := by
    intro i k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show i + (k + 1) = (i + k) + 1 by omega]
      have h1 := Real.log_le_log (mul_pos hc₁ (hD_pos (i + k))) (hstep1 (i + k))
      rw [Real.log_mul hc₁.ne' (hD_pos (i + k)).ne'] at h1
      push_cast
      dsimp only [L] at h1 ⊢
      linarith
  have hL_walk_down : ∀ i k : ℕ, L (i + k) - (k : ℝ) * Real.log C₁ ≤ L i := by
    intro i k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show i + (k + 1) = (i + k) + 1 by omega]
      have h1 := Real.log_le_log (hD_pos (i + k + 1)) (hstep1_up (i + k))
      rw [Real.log_mul hC₁.ne' (hD_pos (i + k)).ne'] at h1
      push_cast
      dsimp only [L] at h1 ⊢
      linarith
  let α : ℝ := A / (l : ℝ)
  have hα_pos : 0 < α := div_pos hA_pos hl_pos
  let γ : ℝ := Real.exp α
  have hγ_gt1 : 1 < γ := Real.one_lt_exp_iff.mpr hα_pos
  let β : ℝ := |Real.log c₁| + |Real.log C₁|
  have hβ_nn : 0 ≤ β := add_nonneg (abs_nonneg _) (abs_nonneg _)
  let K_walk : ℝ := (2 * α + β) * (l : ℝ) - m
  let c₀ : ℝ := Real.exp (-K_walk)
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  refine ⟨c₀, γ, hc₀_pos, hγ_gt1, ?_⟩
  filter_upwards [eventually_ge_atTop (max Q₀ l * l)] with i hi
  let q : ℕ := i / l
  have hq_ge : max Q₀ l ≤ q := (Nat.le_div_iff_mul_le hl).mpr hi
  have hQql : Q₀ ≤ q * l :=
    le_trans (le_max_left Q₀ l) (le_trans hq_ge (Nat.le_mul_of_pos_right q hl))
  obtain ⟨r, hrl, hrL⟩ := hex_r q hQql
  have hq_mul_le : q * l ≤ i := Nat.div_mul_le_self i l
  have hq_mul_gt : i < q * l + l := by
    have h := Nat.lt_mul_div_succ i hl
    rwa [Nat.mul_comm, Nat.add_mul, one_mul] at h
  have hjump_L : L (q * l + r) - (l : ℝ) * β ≤ L i := by
    by_cases hle : q * l + r ≤ i
    · have hwalk := hL_walk (q * l + r) (i - (q * l + r))
      rw [Nat.add_sub_of_le hle] at hwalk
      have hk_le : ((i - (q * l + r) : ℕ) : ℝ) ≤ (l : ℝ) :=
        Nat.cast_le.mpr (Nat.sub_le_of_le_add (by rw [Nat.add_comm]; omega))
      have h1 : -(l : ℝ) * |Real.log c₁| ≤
          ((i - (q * l + r) : ℕ) : ℝ) * Real.log c₁ :=
        calc -(l : ℝ) * |Real.log c₁|
            = -((l : ℝ) * |Real.log c₁|) := by ring
          _ ≤ -(((i - (q * l + r) : ℕ) : ℝ) * |Real.log c₁|) :=
              neg_le_neg (mul_le_mul_of_nonneg_right hk_le (abs_nonneg _))
          _ = ((i - (q * l + r) : ℕ) : ℝ) * (-|Real.log c₁|) := by ring
          _ ≤ ((i - (q * l + r) : ℕ) : ℝ) * Real.log c₁ :=
              mul_le_mul_of_nonneg_left (neg_abs_le _) (Nat.cast_nonneg _)
      have h2 : 0 ≤ (l : ℝ) * |Real.log C₁| := mul_nonneg hl_pos.le (abs_nonneg _)
      dsimp only [β]
      linarith
    · have hle' : i ≤ q * l + r := Nat.le_of_not_le hle
      have hwalk := hL_walk_down i (q * l + r - i)
      rw [Nat.add_sub_of_le hle'] at hwalk
      have hk_le : ((q * l + r - i : ℕ) : ℝ) ≤ (l : ℝ) :=
        Nat.cast_le.mpr (Nat.sub_le_of_le_add (by omega))
      have h1 : ((q * l + r - i : ℕ) : ℝ) * Real.log C₁ ≤ (l : ℝ) * |Real.log C₁| :=
        calc ((q * l + r - i : ℕ) : ℝ) * Real.log C₁
            ≤ ((q * l + r - i : ℕ) : ℝ) * |Real.log C₁| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
          _ ≤ (l : ℝ) * |Real.log C₁| :=
              mul_le_mul_of_nonneg_right hk_le (abs_nonneg _)
      have h2 : 0 ≤ (l : ℝ) * |Real.log c₁| :=
        mul_nonneg hl_pos.le (abs_nonneg _)
      dsimp only [β]
      linarith
  have hL_lower : α * (i : ℝ) - K_walk ≤ L i := by
    have hi_real : (i : ℝ) ≤ (q : ℝ) * (l : ℝ) + 2 * (l : ℝ) := by
      have h1 : i ≤ (q + 2) * l := by nlinarith
      have h2 : (i : ℝ) ≤ ((q + 2 : ℕ) : ℝ) * (l : ℝ) := by exact_mod_cast h1
      push_cast at h2
      linarith
    have hAq : α * ((q : ℝ) * (l : ℝ)) = A * (q : ℝ) := by
      dsimp only [α]; field_simp [hl_pos.ne']
    have hα2 : α * (2 * (l : ℝ)) = 2 * α * (l : ℝ) := by ring
    have hαi : α * (i : ℝ) ≤ A * (q : ℝ) + 2 * α * (l : ℝ) := by
      calc α * (i : ℝ) ≤ α * ((q : ℝ) * (l : ℝ) + 2 * (l : ℝ)) :=
            mul_le_mul_of_nonneg_left hi_real hα_pos.le
        _ = A * (q : ℝ) + 2 * α * (l : ℝ) := by rw [mul_add, hAq, hα2]
    dsimp only [K_walk]
    linarith [hrL, hjump_L, hαi]
  have hexp_le := Real.exp_le_exp.mpr hL_lower
  rw [Real.exp_log (hD_pos i), Real.exp_sub,
    show Real.exp (α * (i : ℝ)) = γ ^ i by
      dsimp only [γ]; rw [mul_comm α (i : ℝ), ← Real.exp_nat_mul]] at hexp_le
  have hc₀_eq : c₀ = (Real.exp K_walk)⁻¹ := by dsimp only [c₀]; rw [Real.exp_neg]
  rw [div_eq_mul_inv, ← hc₀_eq, mul_comm] at hexp_le
  exact hexp_le

/-- **Rapid case forces `v^2 = 0` and `f^* v = v` (`main.tex`, lines 3031–3056)**:
if `D i` grows subexponentially (`∀ ε > 0, ∀ᶠ i, D i ≤ (1 + ε) ^ i`),
satisfies `c₁ * D i ≤ D (i + 1)` and for every positive scaling `a > 0` and `l ≥ 1` there is
`c_{l,a} > 0` with `c_{l,a} * D i ≤ D (i + l)` and `2 * D i ≤ D (i + l)` outside a zero-density
bad set `bad_{l,a}` (for the scaled polarization `a • H` where `v^2 > 4 (a H)`), then
`B v v = 0` and `f^* v = v`. -/
theorem rapid_v_sq_zero {L : LorentzHilbertSpace} (sys : BFJSystem L)
    {D : ℕ → ℝ} {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁)
    (hD_pos : ∀ i, 0 < D i)
    (hstep1 : ∀ i, c₁ * D i ≤ D (i + 1))
    (hstep1_up : ∀ i, D (i + 1) ≤ C₁ * D i)
    (hrapid : ∀ ε > 0, ∀ᶠ i in atTop, D i ≤ (1 + ε) ^ i)
    (hblocks : ∀ (a : ℝ), 0 < a → ∀ l : ℕ, 0 < l → ∃ (c_l : ℝ) (bad : ℕ → Prop),
      0 < c_l ∧ (∀ i, c_l * D i ≤ D (i + l)) ∧
      (∀ ρ > 0, ∀ᶠ n in atTop, ((Finset.range n).filter (fun i => @decide (bad i) (Classical.decPred bad i))).card ≤ ρ * (n : ℝ)) ∧
      (∀ i, ¬ bad i → 2 * D i ≤ D (i + l))) :
    L.B sys.v sys.v = 0 ∧ sys.fStar sys.v = sys.v := by
  have hvv0 : L.B sys.v sys.v = 0 := by
    by_contra hv_ne
    have hv_pos : 0 < L.B sys.v sys.v := sys.v_sq_pos_of_ne_zero hv_ne
    let a : ℝ := L.B sys.v sys.v / 8
    have ha_pos : 0 < a := div_pos hv_pos (by norm_num)
    obtain ⟨l, hl1, hl_gt⟩ := sys.exists_iterate_B_sq_gt_mul_BH_of_v_sq_ne_zero hv_ne
      (by dsimp only [a]; linarith : 4 * a < L.B sys.v sys.v)
    have hl_pos : 0 < l := by omega
    obtain ⟨c_l, bad, hc_l, hstep_l, hdens, hgood⟩ := hblocks a ha_pos l hl_pos
    classical
    have hdens' : ∀ ρ > 0, ∀ᶠ n in atTop,
        ((Finset.range n).filter (fun i => bad i)).card ≤ ρ * (n : ℝ) := by
      intro ρ hρ
      filter_upwards [hdens ρ hρ] with n hn
      have hfeq : (Finset.range n).filter (fun i => bad i) =
          (Finset.range n).filter (fun i => @decide (bad i) (Classical.decPred bad i)) :=
        Finset.filter_congr fun i _ => by simp
      rw [hfeq]
      exact hn
    obtain ⟨c₀, γ, hc₀_pos, hγ_gt1, hexp_low⟩ :=
      rapid_fullblock_exponential_lower hl_pos hc₁ hC₁ hc_l hD_pos hstep1 hstep1_up hstep_l hgood hdens'
    let ε : ℝ := (γ - 1) / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    have h1ε_lt : 1 + ε < γ := by dsimp only [ε]; linarith
    have hup := hrapid ε hε_pos
    have hrat : Tendsto (fun i : ℕ => ((1 + ε) / γ) ^ i) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one (by linarith)).mpr h1ε_lt)
    obtain ⟨i, ⟨hlo, hhi⟩, hsmall⟩ := ((hexp_low.and hup).and
      (hrat.eventually (eventually_lt_nhds hc₀_pos))).exists
    have hγi : 0 < γ ^ i := pow_pos (by linarith) i
    have h1 : c₀ * γ ^ i ≤ (1 + ε) ^ i := hlo.trans hhi
    have h2 : (1 + ε) ^ i < c₀ * γ ^ i := by
      have hdiv : (1 + ε) ^ i / γ ^ i < c₀ := by
        rwa [div_pow] at hsmall
      exact (div_lt_iff₀ hγi).mp hdiv
    exact lt_irrefl ((1 + ε) ^ i) (lt_of_lt_of_le h2 h1)
  exact ⟨hvv0, sys.fv_eq_v⟩

end RapidCase

/-! ### Part 4: Slow height-growth regime (`eq:slow` ⇒ `eq:trace`, `main.tex` lines 3058–3085) -/

section SlowCase

/-- **Slow regime forces `w · u = 0` (`main.tex`, lines 3078–3082)**:
if `w` is nef on all `(f^j)^* H` and satisfies `(eq:slow)` `B w ((f^j)^* H) ≤ A_ε exp(ε j)`
for every `ε > 0`, then `B w u = 0`. -/
theorem slow_w_dot_u_eq_zero {L : LorentzHilbertSpace} (sys : BFJSystem L) {w : L.H}
    (hw_nef : ∀ j : ℕ, 0 ≤ L.B w ((sys.fStar ^ j) L.Hvec))
    (hslow : ∀ ε > 0, ∃ A : ℝ, 0 ≤ A ∧ ∀ j : ℕ, L.B w ((sys.fStar ^ j) L.Hvec) ≤ A * Real.exp (ε * j)) :
    L.B w sys.u = 0 := by
  have hδ_pos : 0 < sys.δ := by linarith [sys.hδ]
  let ε : ℝ := Real.log sys.δ / 2
  have hlog_pos : 0 < Real.log sys.δ := Real.log_pos sys.hδ
  have hε_pos : 0 < ε := half_pos hlog_pos
  obtain ⟨A, _, hA⟩ := hslow ε hε_pos
  have hlim_B : Tendsto (fun j : ℕ => L.B w ((sys.δ⁻¹ ^ j) • (sys.fStar ^ j) L.Hvec))
      atTop (nhds ((L.B L.Hvec sys.v / L.B sys.u sys.v) * L.B w sys.u)) := by
    have h1 := ((L.B w).continuous.tendsto _).comp (sys.bfj_limit_fstar L.Hvec)
    have hfun : (L.B w ∘ fun j : ℕ => (sys.δ⁻¹ ^ j) • (sys.fStar ^ j) L.Hvec) =
        (fun j : ℕ => L.B w ((sys.δ⁻¹ ^ j) • (sys.fStar ^ j) L.Hvec)) := rfl
    rw [hfun] at h1
    have hval : L.B w ((L.B L.Hvec sys.v / L.B sys.u sys.v) • sys.u) =
        (L.B L.Hvec sys.v / L.B sys.u sys.v) * L.B w sys.u := by
      simp [map_smul, smul_eq_mul]
    rw [hval] at h1
    exact h1
  let r : ℝ := Real.exp ε / sys.δ
  have hr_nn : 0 ≤ r := div_nonneg (Real.exp_pos ε).le hδ_pos.le
  have hr_lt1 : r < 1 := by
    have hε_lt : ε < Real.log sys.δ := half_lt_self hlog_pos
    dsimp only [r]
    rw [div_lt_one hδ_pos, ← Real.exp_log hδ_pos]
    exact Real.exp_lt_exp.mpr hε_lt
  have hup_lim : Tendsto (fun j : ℕ => A * r ^ j) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt1).const_mul A
  have hev : ∀ᶠ j in atTop, L.B w ((sys.δ⁻¹ ^ j) • (sys.fStar ^ j) L.Hvec) ≤ A * r ^ j := by
    refine Eventually.of_forall fun j => ?_
    rw [map_smul, smul_eq_mul]
    have hδj_pos : 0 < sys.δ ^ j := pow_pos hδ_pos j
    calc (sys.δ⁻¹ ^ j) * L.B w ((sys.fStar ^ j) L.Hvec)
        ≤ (sys.δ⁻¹ ^ j) * (A * Real.exp (ε * j)) :=
          mul_le_mul_of_nonneg_left (hA j) (pow_nonneg (inv_pos.mpr hδ_pos).le j)
      _ = A * r ^ j := by
          dsimp only [r]
          rw [inv_pow, mul_comm ε (j : ℝ), Real.exp_nat_mul, div_eq_mul_inv, mul_pow]
          ring
  have hle_zero : (L.B L.Hvec sys.v / L.B sys.u sys.v) * L.B w sys.u ≤ 0 :=
    le_of_tendsto_of_tendsto hlim_B hup_lim hev
  have hcoef_pos : 0 < L.B L.Hvec sys.v / L.B sys.u sys.v :=
    div_pos (by rw [L.symm]; exact sys.hvH) sys.huv
  have hwu_le : L.B w sys.u ≤ 0 := nonpos_of_mul_nonpos_right hle_zero hcoef_pos
  have hwu_ge : 0 ≤ L.B w sys.u := by
    have hnn : ∀ᶠ j in atTop, 0 ≤ L.B w ((sys.δ⁻¹ ^ j) • (sys.fStar ^ j) L.Hvec) := by
      refine Eventually.of_forall fun j => ?_
      rw [map_smul, smul_eq_mul]
      exact mul_nonneg (pow_nonneg (inv_pos.mpr hδ_pos).le j) (hw_nef j)
    have hlim_ge := ge_of_tendsto hlim_B hnn
    exact nonneg_of_mul_nonneg_right hlim_ge hcoef_pos
  exact le_antisymm hwu_le hwu_ge

/-- **Slow trace class equals `θ = (H · u)⁻¹ u` (`main.tex`, lines 3082–3084)**:
if `w` is in the closed positive cone (`0 ≤ B w w`, `B w H = 1`), is nef on all `(f^j)^* H`,
and satisfies `(eq:slow)`, then `w = (B u H)⁻¹ • u`, hence `f^* w = δ • w` and `f_* w = w`. -/
theorem slow_trace_eq_theta {L : LorentzHilbertSpace} (sys : BFJSystem L) {w : L.H}
    (hww : 0 ≤ L.B w w) (hwH : L.B w L.Hvec = 1)
    (hw_nef : ∀ j : ℕ, 0 ≤ L.B w ((sys.fStar ^ j) L.Hvec))
    (hslow : ∀ ε > 0, ∃ A : ℝ, 0 ≤ A ∧ ∀ j : ℕ, L.B w ((sys.fStar ^ j) L.Hvec) ≤ A * Real.exp (ε * j)) :
    w = (L.B sys.u L.Hvec)⁻¹ • sys.u ∧
      sys.fStar w = sys.δ • w ∧ sys.fStarAdj w = w := by
  have hwu : L.B w sys.u = 0 := slow_w_dot_u_eq_zero sys hw_nef hslow
  have hwH_pos : 0 < L.B w L.Hvec := by linarith
  have hw_eq : w = (L.B w L.Hvec / L.B sys.u L.Hvec) • sys.u :=
    L.closed_positive_cone_rigidity sys.huu sys.huH hww hwH_pos hwu
  rw [hwH, one_div] at hw_eq
  refine ⟨hw_eq, ?_, ?_⟩
  · rw [hw_eq, map_smul, sys.hfu, smul_comm]
  · rw [hw_eq, map_smul, sys.hfu_adj]

private noncomputable def cantorSubseq {R : ℝ} (f : ℕ → ℕ → ℝ)
    (hex : ∀ (n : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (θ : ℕ → ℕ) (x : ℝ), StrictMono θ ∧ |x| ≤ R ∧
        Tendsto (fun k => f (ψ (θ k)) n) atTop (nhds x)) :
    ℕ → {ψ : ℕ → ℕ // StrictMono ψ}
  | 0 => ⟨id, strictMono_id⟩
  | m + 1 =>
    let prev := cantorSubseq f hex m
    ⟨prev.1 ∘ (hex m prev.1 prev.2).choose,
      prev.2.comp (hex m prev.1 prev.2).choose_spec.choose_spec.1⟩

/-- Helper: Cantor diagonalization for a uniformly bounded sequence in `ℝ^ℕ`. -/
private theorem cantor_diagonalization_real {R : ℝ} (_hR : 0 ≤ R) (f : ℕ → ℕ → ℝ)
    (hbd : ∀ k n, |f k n| ≤ R) :
    ∃ (φ : ℕ → ℕ) (a : ℕ → ℝ), StrictMono φ ∧ (∀ n, |a n| ≤ R) ∧
      ∀ n, Tendsto (fun k => f (φ k) n) atTop (nhds (a n)) := by
  have hex : ∀ (n : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (θ : ℕ → ℕ) (x : ℝ), StrictMono θ ∧ |x| ≤ R ∧
        Tendsto (fun k => f (ψ (θ k)) n) atTop (nhds x) := by
    intro n ψ _
    have hmem : ∀ k, f (ψ k) n ∈ Metric.closedBall (0 : ℝ) R := by
      intro k
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact hbd (ψ k) n
    obtain ⟨x, hx, θ, hθ_mono, hθ_lim⟩ :=
      (isCompact_closedBall (0 : ℝ) R).tendsto_subseq hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
    exact ⟨θ, x, hθ_mono, hx, by simpa only [Function.comp_def, Real.dist_eq] using hθ_lim⟩
  let F := cantorSubseq f hex
  let a : ℕ → ℝ := fun n => (hex n (F n).1 (F n).2).choose_spec.choose
  let diag : ℕ → ℕ := fun k => (F k).1 k
  have hF_step_eq : ∀ m j : ℕ,
      (F (m + 1)).1 j = (F m).1 ((hex m (F m).1 (F m).2).choose j) := fun _ _ => rfl
  have hF_comp : ∀ {m k : ℕ}, m ≤ k → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∀ j, (F k).1 j = (F m).1 (ρ j) := by
    intro m k hmk
    induction hmk with
    | refl => exact ⟨id, strictMono_id, fun _ => rfl⟩
    | @step k _ ih =>
      obtain ⟨ρ, hρ, hEq⟩ := ih
      have hθ := (hex k (F k).1 (F k).2).choose_spec.choose_spec.1
      refine ⟨ρ ∘ (hex k (F k).1 (F k).2).choose, hρ.comp hθ, fun j => ?_⟩
      rw [hF_step_eq k j, hEq]; rfl
  have hdiag_mono : StrictMono diag := by
    intro m k hmk
    have h1 : (F m).1 m < (F m).1 k := (F m).2 hmk
    have h2 : ∀ {a b : ℕ}, a ≤ b → (F a).1 k ≤ (F b).1 k := by
      intro a b hab
      induction hab with
      | refl => exact le_refl _
      | @step b _ ih =>
        have hθ := (hex b (F b).1 (F b).2).choose_spec.choose_spec.1
        refine le_trans ih ?_
        rw [hF_step_eq b k]
        exact (F b).2.monotone (hθ.id_le k)
    exact lt_of_lt_of_le h1 (h2 hmk.le)
  have hdiag_lim : ∀ n, Tendsto (fun k => f (diag k) n) atTop (nhds (a n)) := by
    intro n
    have htail_eq : ∀ k : ℕ, n + 1 ≤ k →
        ∃ j : ℕ, k ≤ j ∧ diag k = (F (n + 1)).1 j := by
      intro k hk
      obtain ⟨ρ, hρ, hEq⟩ := hF_comp (m := n + 1) hk
      refine ⟨ρ k, hρ.id_le k, hEq k⟩
    let r : ℕ → ℕ := fun k => Classical.choose (htail_eq (k + (n + 1)) (Nat.le_add_left _ _))
    have hr_mono : StrictMono r := by
      intro k₁ k₂ hk
      have hd1 : diag (k₁ + (n + 1)) = (F (n + 1)).1 (r k₁) :=
        (Classical.choose_spec (htail_eq (k₁ + (n + 1)) (Nat.le_add_left _ _))).2
      have hd2 : diag (k₂ + (n + 1)) = (F (n + 1)).1 (r k₂) :=
        (Classical.choose_spec (htail_eq (k₂ + (n + 1)) (Nat.le_add_left _ _))).2
      have hlt_d : (F (n + 1)).1 (r k₁) < (F (n + 1)).1 (r k₂) := by
        rw [← hd1, ← hd2]
        exact hdiag_mono (Nat.add_lt_add_right hk (n + 1))
      exact ((F (n + 1)).2.lt_iff_lt).mp hlt_d
    have hr_lim : Tendsto (fun k => f ((F (n + 1)).1 (r k)) n) atTop (nhds (a n)) := by
      have h1 := (hex n (F n).1 (F n).2).choose_spec.choose_spec.2.2
      have h2 := h1.comp hr_mono.tendsto_atTop
      exact h2.congr fun k => congrArg (fun j => f j n) (hF_step_eq n (r k)).symm
    have hev : ∀ k, f (diag (k + (n + 1))) n = f ((F (n + 1)).1 (r k)) n := fun k =>
      congrArg (fun j => f j n)
        (Classical.choose_spec (htail_eq (k + (n + 1)) (Nat.le_add_left _ _))).2
    rw [Metric.tendsto_atTop] at hr_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hr_lim ε hε
    refine ⟨N + (n + 1), fun k hk => ?_⟩
    have hk_ge : n + 1 ≤ k := by omega
    rw [← Nat.sub_add_cancel hk_ge, hev]
    exact hN (k - (n + 1)) (by omega)
  exact ⟨diag, a, hdiag_mono, fun n => (hex n (F n).1 (F n).2).choose_spec.choose_spec.2.1, hdiag_lim⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Weak compactness in `BFJSpace V₀` (`main.tex`, lines 3067–3075)**:
any sequence `z : ℕ → BFJSpace V₀` in the closed positive cone (`0 ≤ B (z k) (z k)`,
`B (z k) Hvec = 1`) is uniformly norm-bounded, admits a subsequence converging coordinatewise in
`V₀` and `ℓ²(ℕ, ℝ)` to a limit class `w ∈ BFJSpace V₀` in the closed positive cone
(`0 ≤ B w w`, `B w Hvec = 1`) such that `B (z (φ k)) y → B w y` for every `y : BFJSpace V₀`. -/
theorem bfj_weak_compact_subseq {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
    [FiniteDimensional ℝ V₀]
    (B₀ : V₀ →ₗ[ℝ] V₀ →ₗ[ℝ] ℝ) (hB₀_symm : ∀ x y, B₀ x y = B₀ y x)
    (H₀ : V₀) (hH₀ : 0 < B₀ H₀ H₀)
    (hB₀_hodge : ∀ x : V₀, B₀ x H₀ = 0 → B₀ x x ≤ 0)
    (hB₀_nondeg : ∀ x : V₀, (∀ y, B₀ x y = 0) → x = 0)
    (z : ℕ → BFJSpace V₀)
    (hz_sq : ∀ k, 0 ≤ BFJForm B₀ (z k) (z k))
    (hz_H : ∀ k, BFJForm B₀ (z k) (WithLp.toLp 2 (H₀, 0)) = 1) :
    ∃ (φ : ℕ → ℕ) (w : BFJSpace V₀),
      StrictMono φ ∧
      0 ≤ BFJForm B₀ w w ∧
      BFJForm B₀ w (WithLp.toLp 2 (H₀, 0)) = 1 ∧
      (∀ y : BFJSpace V₀, Tendsto (fun k => BFJForm B₀ (z (φ k)) y) atTop (nhds (BFJForm B₀ w y))) ∧
      Tendsto (fun k => bfjFst V₀ (z (φ k))) atTop (nhds (bfjFst V₀ w)) := by
  obtain ⟨C₁, C₂, _, hC₂, hnorm_bd⟩ :=
    (bfjLorentz B₀ hB₀_symm H₀ hH₀ hB₀_hodge hB₀_nondeg).norm_bound
  have hz_norm_le : ∀ k, ‖z k‖ ≤ Real.sqrt C₁ := by
    intro k
    have h1 := hnorm_bd (z k)
    change ‖z k‖ ^ 2 ≤ C₁ * (BFJForm B₀ (z k) (WithLp.toLp 2 (H₀, 0))) ^ 2 +
        C₂ * (-BFJForm B₀ (z k) (z k)) at h1
    rw [hz_H k, one_pow, mul_one] at h1
    have h2 : ‖z k‖ ^ 2 ≤ C₁ := by nlinarith [hz_sq k, hC₂]
    exact Real.le_sqrt_of_sq_le h2
  let R : ℝ := Real.sqrt C₁
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg C₁
  have hx_mem : ∀ k, bfjFst V₀ (z k) ∈ Metric.closedBall (0 : V₀) R := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (bfj_fst_norm_le (z k)).trans (hz_norm_le k)
  obtain ⟨x_lim, _, φ₁, hφ₁_mono, hx_lim⟩ :=
    (isCompact_closedBall (0 : V₀) R).tendsto_subseq hx_mem
  have he_bd : ∀ k n, |(bfjSnd V₀ (z (φ₁ k))) n| ≤ R := by
    intro k n
    have h1 : |(bfjSnd V₀ (z (φ₁ k))) n| ≤ ‖bfjSnd V₀ (z (φ₁ k))‖ := by
      let g := bfjSnd V₀ (z (φ₁ k))
      have hs : Summable (fun i => (g i) ^ 2) :=
        (lp.summable_inner g g).congr fun i => by simp [sq]
      have hsq_eq : ‖g‖ ^ 2 = ∑' i, (g i) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        exact (lp.inner_eq_tsum g g).trans (tsum_congr fun i => by simp [sq])
      have hle_sq : (g n) ^ 2 ≤ ‖g‖ ^ 2 := by
        rw [hsq_eq]
        exact hs.le_tsum n fun i _ => sq_nonneg _
      nlinarith [abs_nonneg (g n), norm_nonneg g, sq_abs (g n)]
    have h2 : ‖bfjSnd V₀ (z (φ₁ k))‖ ≤ ‖z (φ₁ k)‖ := bfj_snd_norm_le (z (φ₁ k))
    exact (h1.trans h2).trans (hz_norm_le (φ₁ k))
  obtain ⟨ψ, e_lim, hψ_mono, _, he_lim⟩ :=
    cantor_diagonalization_real hR_nn (fun k n => (bfjSnd V₀ (z (φ₁ k))) n) he_bd
  let φ : ℕ → ℕ := φ₁ ∘ ψ
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hψ_mono
  have hx_lim' : Tendsto (fun k => bfjFst V₀ (z (φ k))) atTop (nhds x_lim) :=
    hx_lim.comp hψ_mono.tendsto_atTop
  have he_lim' : ∀ n, Tendsto (fun k => (bfjSnd V₀ (z (φ k))) n) atTop (nhds (e_lim n)) := he_lim
  have hB₀_fatou : ∀ N : ℕ, ∑ n ∈ Finset.range N, (e_lim n) ^ 2 ≤ B₀ x_lim x_lim := by
    intro N
    have hlim_lhs : Tendsto
        (fun k => ∑ n ∈ Finset.range N, ((bfjSnd V₀ (z (φ k))) n) ^ 2)
        atTop (nhds (∑ n ∈ Finset.range N, (e_lim n) ^ 2)) :=
      tendsto_finsetSum _ fun n _ => (he_lim' n).pow 2
    have hlim_rhs : Tendsto (fun k => B₀ (bfjFst V₀ (z (φ k))) (bfjFst V₀ (z (φ k))))
        atTop (nhds (B₀ x_lim x_lim)) := by
      have hcont : Continuous (fun x : V₀ => B₀ x x) :=
        (b0CLM B₀).continuous₂.comp (continuous_id.prodMk continuous_id)
      exact (hcont.tendsto x_lim).comp hx_lim'
    have hle_k : ∀ k, ∑ n ∈ Finset.range N, ((bfjSnd V₀ (z (φ k))) n) ^ 2 ≤
        B₀ (bfjFst V₀ (z (φ k))) (bfjFst V₀ (z (φ k))) := by
      intro k
      have h1 : ∑ n ∈ Finset.range N, ((bfjSnd V₀ (z (φ k))) n) ^ 2 ≤
          ‖bfjSnd V₀ (z (φ k))‖ ^ 2 := by
        have hs : Summable (fun n => ((bfjSnd V₀ (z (φ k))) n) ^ 2) :=
          (lp.summable_inner (bfjSnd V₀ (z (φ k))) (bfjSnd V₀ (z (φ k)))).congr
            fun n => by simp [sq]
        have hsq : ‖bfjSnd V₀ (z (φ k))‖ ^ 2 = ∑' n, ((bfjSnd V₀ (z (φ k))) n) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq]
          exact (lp.inner_eq_tsum (bfjSnd V₀ (z (φ k))) (bfjSnd V₀ (z (φ k)))).trans
            (tsum_congr fun n => by simp [sq])
        rw [hsq]
        exact hs.sum_le_tsum (Finset.range N) (fun n _ => sq_nonneg _)
      have h2 : ‖bfjSnd V₀ (z (φ k))‖ ^ 2 ≤ B₀ (bfjFst V₀ (z (φ k))) (bfjFst V₀ (z (φ k))) := by
        have hzz := hz_sq (φ k)
        rw [bfjForm_apply] at hzz
        change 0 ≤ B₀ (bfjFst V₀ (z (φ k))) (bfjFst V₀ (z (φ k))) -
            inner ℝ (bfjSnd V₀ (z (φ k))) (bfjSnd V₀ (z (φ k))) at hzz
        rw [real_inner_self_eq_norm_sq] at hzz
        linarith
      exact h1.trans h2
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hle_k)
  have he_summable : Summable (fun n => (e_lim n) ^ 2) :=
    summable_of_sum_le (fun n => sq_nonneg (e_lim n)) (c := B₀ x_lim x_lim) fun u => by
      let N : ℕ := u.sup id + 1
      have hu : u ⊆ Finset.range N := fun n hn =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
      exact (Finset.sum_le_sum_of_subset_of_nonneg hu fun _ _ _ => sq_nonneg _).trans
        (hB₀_fatou N)
  let e_l2 : lp (fun _ : ℕ => ℝ) 2 := ⟨e_lim, by
    change Memℓp e_lim 2
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [memℓp_gen_iff h2]
    simpa [Real.norm_eq_abs, sq_abs] using he_summable⟩
  let w : BFJSpace V₀ := WithLp.toLp 2 (x_lim, e_l2)
  have hinner_lim : ∀ f : lp (fun _ : ℕ => ℝ) 2,
      Tendsto (fun k => inner ℝ (bfjSnd V₀ (z (φ k))) f) atTop (nhds (inner ℝ e_l2 f)) := by
    intro f
    let trunc : (lp (fun _ : ℕ => ℝ) 2) → ℕ → (lp (fun _ : ℕ => ℝ) 2) := fun g N =>
      ⟨fun n => if n < N then g n else 0, by
        change Memℓp (fun n => if n < N then g n else 0) 2
        have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
        rw [memℓp_gen_iff h2]
        have hg_sum : Summable fun i => ‖(g : ℕ → ℝ) i‖ ^ (2 : ENNReal).toReal := by
          have h := g.2
          change Memℓp (g : ℕ → ℝ) 2 at h
          rwa [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at h
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hg_sum
        by_cases hlt : n < N
        · simp only [hlt, ↓reduceIte, le_refl]
        · exact Real.rpow_le_rpow (norm_nonneg (if n < N then (g : ℕ → ℝ) n else 0))
            (by rw [ite_eq_right_iff.mpr fun h => absurd h hlt, Real.norm_eq_abs, abs_zero]; exact norm_nonneg _)
            (by norm_num : (0 : ℝ) ≤ (2 : ENNReal).toReal)⟩
    have htrunc_inner : ∀ (g : lp (fun _ : ℕ => ℝ) 2) (N : ℕ),
        inner ℝ g (trunc f N) = ∑ n ∈ Finset.range N, g n * f n := by
      intro g N
      rw [lp.inner_eq_tsum]
      have hterm : ∀ n, inner ℝ (g n) (trunc f N n) = if n < N then g n * f n else 0 := by
        intro n
        change inner ℝ (g n) (if n < N then f n else 0) = if n < N then g n * f n else 0
        split_ifs <;> simp [mul_comm]
      have hterm' : (fun n => inner ℝ (g n) (trunc f N n)) =
          (fun n => if n < N then g n * f n else 0) := funext hterm
      rw [hterm', tsum_eq_sum (s := Finset.range N) fun n hn => by
        simp only [Finset.mem_range, not_lt] at hn
        exact ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hn)]
      exact Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_range.mp hn)
    have hf_tail_zero : Tendsto (fun N => ‖f - trunc f N‖) atTop (nhds 0) := by
      have hdiff_sq : ∀ N, ‖f - trunc f N‖ ^ 2 =
          ‖f‖ ^ 2 - ∑ n ∈ Finset.range N, (f n) ^ 2 := by
        intro N
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          lp.inner_eq_tsum, lp.inner_eq_tsum]
        have hs1 : Summable (fun n => inner ℝ ((f - trunc f N) n) ((f - trunc f N) n)) :=
          (lp.summable_inner (f - trunc f N) (f - trunc f N)).congr fun n => by simp
        have hs2 : Summable (fun n => inner ℝ (f n) (f n)) :=
          (lp.summable_inner f f).congr fun n => by simp
        have hsub : (∑' n, inner ℝ ((f - trunc f N) n) ((f - trunc f N) n)) =
            (∑' n, inner ℝ (f n) (f n)) -
              ∑ n ∈ Finset.range N, inner ℝ (f n) (f n) := by
          rw [← hs1.sum_add_tsum_nat_add N, ← hs2.sum_add_tsum_nat_add N]
          have hhead : (∑ n ∈ Finset.range N, inner ℝ ((f - trunc f N) n) ((f - trunc f N) n)) = 0 := by
            refine Finset.sum_eq_zero fun n hn => ?_
            have hsub_n : ((f - trunc f N) n : ℝ) = 0 := by
              change (f : ℕ → ℝ) n - (if n < N then (f : ℕ → ℝ) n else 0) = 0
              simp [Finset.mem_range.mp hn]
            simp [hsub_n]
          have htail : (∑' n, inner ℝ ((f - trunc f N) (n + N)) ((f - trunc f N) (n + N))) =
              ∑' n, inner ℝ (f (n + N)) (f (n + N)) := by
            refine tsum_congr fun n => ?_
            have hsub_n : ((f - trunc f N) (n + N) : ℝ) = (f (n + N) : ℝ) := by
              change (f : ℕ → ℝ) (n + N) - (if n + N < N then (f : ℕ → ℝ) (n + N) else 0) =
                (f : ℕ → ℝ) (n + N)
              simp [not_lt.mpr (Nat.le_add_left N n)]
            simp [hsub_n]
          linarith
        have hfin : ∑ n ∈ Finset.range N, inner ℝ (f n) (f n) = ∑ n ∈ Finset.range N, (f n) ^ 2 :=
          Finset.sum_congr rfl fun n _ => by simp [sq]
        have htot : (∑' n, inner ℝ (f n) (f n)) = ‖f‖ ^ 2 := by
          simpa [sq] using (lp.inner_eq_tsum f f).symm.trans (real_inner_self_eq_norm_sq f)
        linarith
      have hsum_lim : Tendsto (fun N => ∑ n ∈ Finset.range N, (f n) ^ 2) atTop
          (nhds (‖f‖ ^ 2)) := by
        have hs : HasSum (fun n => (f n) ^ 2) (‖f‖ ^ 2) := by
          have hs' : Summable (fun n => inner ℝ (f n) (f n)) := lp.summable_inner (𝕜 := ℝ) f f
          have h1 : HasSum (fun n => inner ℝ (f n) (f n)) (inner ℝ f f) := by
            have h2 : HasSum (fun n => inner ℝ (f n) (f n)) (∑' n, inner ℝ (f n) (f n)) := hs'.hasSum
            rwa [← lp.inner_eq_tsum] at h2
          simpa [real_inner_self_eq_norm_sq, sq] using h1
        exact hs.tendsto_sum_nat
      have hsq_lim : Tendsto (fun N => ‖f - trunc f N‖ ^ 2) atTop (nhds 0) := by
        have hlim := (tendsto_const_nhds (x := ‖f‖ ^ 2)).sub hsum_lim
        rw [sub_self] at hlim
        simpa only [hdiff_sq] using hlim
      have hsqrt : Tendsto (fun N => Real.sqrt (‖f - trunc f N‖ ^ 2)) atTop (nhds 0) := by
        have h1 : Tendsto (Real.sqrt ∘ fun N => ‖f - trunc f N‖ ^ 2) atTop (nhds (Real.sqrt 0)) :=
          (Real.continuous_sqrt.tendsto 0).comp hsq_lim
        rw [Real.sqrt_zero] at h1
        exact h1
      exact hsqrt.congr fun N => Real.sqrt_sq (norm_nonneg _)
    rw [Metric.tendsto_atTop]
    intro ε hε
    let R_e : ℝ := Real.sqrt (max 0 (B₀ x_lim x_lim)) + 1
    have hRe_pos : 0 < R_e := by positivity
    let M_t : ℝ := max R R_e
    have hMt_nn : 0 ≤ M_t := le_trans hR_nn (le_max_left _ _)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hf_tail_zero) (ε / (3 * (M_t + 1))) (by positivity)
    have hN_lt : ‖f - trunc f N‖ < ε / (3 * (M_t + 1)) := by
      simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
        hN N (le_refl N)
    have htail_k : ∀ k, |inner ℝ (bfjSnd V₀ (z (φ k))) f -
        inner ℝ (bfjSnd V₀ (z (φ k))) (trunc f N)| < ε / 3 := by
      intro k
      have heq : inner ℝ (bfjSnd V₀ (z (φ k))) f -
          inner ℝ (bfjSnd V₀ (z (φ k))) (trunc f N) =
          inner ℝ (bfjSnd V₀ (z (φ k))) (f - trunc f N) := by
        rw [inner_sub_right]
      rw [heq]
      have hcs := abs_real_inner_le_norm (bfjSnd V₀ (z (φ k))) (f - trunc f N)
      have he_norm : ‖bfjSnd V₀ (z (φ k))‖ ≤ M_t :=
        ((bfj_snd_norm_le (z (φ k))).trans (hz_norm_le (φ k))).trans (le_max_left _ _)
      have hmul : ‖bfjSnd V₀ (z (φ k))‖ * ‖f - trunc f N‖ ≤ M_t * (ε / (3 * (M_t + 1))) :=
        mul_le_mul he_norm hN_lt.le (norm_nonneg _) hMt_nn
      have hlt : M_t * (ε / (3 * (M_t + 1))) < ε / 3 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) three_pos]
        nlinarith
      exact lt_of_le_of_lt (hcs.trans hmul) hlt
    have htail_lim : |inner ℝ e_l2 f - inner ℝ e_l2 (trunc f N)| < ε / 3 := by
      have heq : inner ℝ e_l2 f - inner ℝ e_l2 (trunc f N) = inner ℝ e_l2 (f - trunc f N) := by
        rw [inner_sub_right]
      rw [heq]
      have hcs := abs_real_inner_le_norm e_l2 (f - trunc f N)
      have he_l2_norm : ‖e_l2‖ ≤ M_t := by
        have hsq : ‖e_l2‖ ^ 2 ≤ R_e ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
          have h1 : (∑' n, inner ℝ (e_l2 n) (e_l2 n)) ≤ B₀ x_lim x_lim := by
            have h2 : (∑' n, inner ℝ (e_l2 n) (e_l2 n)) = ∑' n, (e_lim n) ^ 2 :=
              tsum_congr fun n => by simp [e_l2, sq]
            rw [h2]
            exact le_of_tendsto_of_tendsto
              (he_summable.hasSum.tendsto_sum_nat.congr fun _ => rfl)
              tendsto_const_nhds (Eventually.of_forall hB₀_fatou)
          have h3 : B₀ x_lim x_lim ≤ max 0 (B₀ x_lim x_lim) := le_max_right _ _
          have h4 : (Real.sqrt (max 0 (B₀ x_lim x_lim))) ^ 2 = max 0 (B₀ x_lim x_lim) :=
            Real.sq_sqrt (le_max_left _ _)
          have h5 : 0 ≤ Real.sqrt (max 0 (B₀ x_lim x_lim)) := Real.sqrt_nonneg _
          have h6 : (Real.sqrt (max 0 (B₀ x_lim x_lim))) ^ 2 ≤
              (Real.sqrt (max 0 (B₀ x_lim x_lim)) + 1) ^ 2 := by nlinarith
          dsimp only [R_e]
          calc (∑' n, inner ℝ (e_l2 n) (e_l2 n))
              ≤ B₀ x_lim x_lim := h1
            _ ≤ max 0 (B₀ x_lim x_lim) := h3
            _ = (Real.sqrt (max 0 (B₀ x_lim x_lim))) ^ 2 := h4.symm
            _ ≤ (Real.sqrt (max 0 (B₀ x_lim x_lim)) + 1) ^ 2 := h6
        have hle : ‖e_l2‖ ≤ R_e := by nlinarith [norm_nonneg e_l2, hRe_pos]
        exact hle.trans (le_max_right _ _)
      have hmul : ‖e_l2‖ * ‖f - trunc f N‖ ≤ M_t * (ε / (3 * (M_t + 1))) :=
        mul_le_mul he_l2_norm hN_lt.le (norm_nonneg _) hMt_nn
      have hlt : M_t * (ε / (3 * (M_t + 1))) < ε / 3 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) three_pos]
        nlinarith
      exact lt_of_le_of_lt (hcs.trans hmul) hlt
    have hfin_lim : Tendsto (fun k => inner ℝ (bfjSnd V₀ (z (φ k))) (trunc f N))
        atTop (nhds (inner ℝ e_l2 (trunc f N))) := by
      simp_rw [htrunc_inner]
      exact tendsto_finsetSum _ fun n _ => (he_lim' n).mul_const (f n)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hfin_lim) (ε / 3) (by positivity)
    refine ⟨K, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hfin_k : |inner ℝ (bfjSnd V₀ (z (φ k))) (trunc f N) -
        inner ℝ e_l2 (trunc f N)| < ε / 3 := by
      simpa only [Real.dist_eq] using hK k hk
    have hsplit : inner ℝ (bfjSnd V₀ (z (φ k))) f - inner ℝ e_l2 f =
        (inner ℝ (bfjSnd V₀ (z (φ k))) f - inner ℝ (bfjSnd V₀ (z (φ k))) (trunc f N)) +
        (inner ℝ (bfjSnd V₀ (z (φ k))) (trunc f N) - inner ℝ e_l2 (trunc f N)) +
        (inner ℝ e_l2 (trunc f N) - inner ℝ e_l2 f) := by ring
    rw [hsplit]
    have h3 : |inner ℝ e_l2 (trunc f N) - inner ℝ e_l2 f| < ε / 3 := by
      rwa [abs_sub_comm]
    calc |(inner ℝ (bfjSnd V₀ (z (φ k))) f - inner ℝ (bfjSnd V₀ (z (φ k))) (trunc f N)) +
            (inner ℝ (bfjSnd V₀ (z (φ k))) (trunc f N) - inner ℝ e_l2 (trunc f N)) +
            (inner ℝ e_l2 (trunc f N) - inner ℝ e_l2 f)|
        ≤ |inner ℝ (bfjSnd V₀ (z (φ k))) f - inner ℝ (bfjSnd V₀ (z (φ k))) (trunc f N)| +
            |inner ℝ (bfjSnd V₀ (z (φ k))) (trunc f N) - inner ℝ e_l2 (trunc f N)| +
            |inner ℝ e_l2 (trunc f N) - inner ℝ e_l2 f| := by
          have h1 := abs_add_le
            ((inner ℝ (bfjSnd V₀ (z (φ k))) f - inner ℝ (bfjSnd V₀ (z (φ k))) (trunc f N)) +
              (inner ℝ (bfjSnd V₀ (z (φ k))) (trunc f N) - inner ℝ e_l2 (trunc f N)))
            (inner ℝ e_l2 (trunc f N) - inner ℝ e_l2 f)
          have h2 := abs_add_le
            (inner ℝ (bfjSnd V₀ (z (φ k))) f - inner ℝ (bfjSnd V₀ (z (φ k))) (trunc f N))
            (inner ℝ (bfjSnd V₀ (z (φ k))) (trunc f N) - inner ℝ e_l2 (trunc f N))
          linarith
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith [htail_k k, hfin_k, h3]
      _ = ε := by ring
  have hform_lim : ∀ y : BFJSpace V₀,
      Tendsto (fun k => BFJForm B₀ (z (φ k)) y) atTop (nhds (BFJForm B₀ w y)) := by
    intro y
    have h1 : Tendsto (fun k => B₀ (bfjFst V₀ (z (φ k))) (bfjFst V₀ y))
        atTop (nhds (B₀ (bfjFst V₀ w) (bfjFst V₀ y))) := by
      have hc : Continuous (fun x : V₀ => B₀ x (bfjFst V₀ y)) :=
        ((b0CLM B₀).flip (bfjFst V₀ y)).continuous
      exact (hc.tendsto x_lim).comp hx_lim'
    have h2 := hinner_lim (bfjSnd V₀ y)
    exact h1.sub h2
  have hw_H : BFJForm B₀ w (WithLp.toLp 2 (H₀, 0)) = 1 := by
    have hlim := hform_lim (WithLp.toLp 2 (H₀, 0))
    have hconst : Tendsto (fun k => BFJForm B₀ (z (φ k)) (WithLp.toLp 2 (H₀, 0)))
        atTop (nhds 1) := by
      simp_rw [hz_H]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim hconst
  have hw_sq : 0 ≤ BFJForm B₀ w w := by
    rw [bfjForm_apply]
    change 0 ≤ B₀ x_lim x_lim - inner ℝ e_l2 e_l2
    rw [lp.inner_eq_tsum]
    have h1 : (∑' n, inner ℝ (e_l2 n) (e_l2 n)) = ∑' n, (e_lim n) ^ 2 :=
      tsum_congr fun n => by simp [e_l2, sq]
    rw [h1]
    have hle : (∑' n, (e_lim n) ^ 2) ≤ B₀ x_lim x_lim :=
      le_of_tendsto_of_tendsto (he_summable.hasSum.tendsto_sum_nat.congr fun _ => rfl)
        tendsto_const_nhds (Eventually.of_forall hB₀_fatou)
    linarith
  exact ⟨φ, w, hφ_mono, hw_sq, hw_H, hform_lim, hx_lim'⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Normalized trace classes converge to `θ_P` (`eq:trace`, `main.tex` lines 3058–3085)**:
given a `BFJSystem` on `bfjLorentz B₀ hB₀_symm H₀ hH₀ hB₀_hodge hB₀_nondeg` and a sequence of
normalized trace classes `c : ℕ → BFJSpace V₀` in the closed positive cone (`0 ≤ B (c i) (c i)`,
`B (c i) H = 1`) that are nef on all `(f^j)^* H` and uniformly satisfy the slow bound `(eq:slow)`,
their `N¹(S)`-projections converge to `bfjFst V₀ ((B u H)⁻¹ • u)`. -/
theorem slow_normalized_classes_tendsto_theta {V₀ : Type} [NormedAddCommGroup V₀]
    [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    (B₀ : V₀ →ₗ[ℝ] V₀ →ₗ[ℝ] ℝ) (hB₀_symm : ∀ x y, B₀ x y = B₀ y x)
    (H₀ : V₀) (hH₀ : 0 < B₀ H₀ H₀)
    (hB₀_hodge : ∀ x : V₀, B₀ x H₀ = 0 → B₀ x x ≤ 0)
    (hB₀_nondeg : ∀ x : V₀, (∀ y, B₀ x y = 0) → x = 0)
    (sys : BFJSystem (bfjLorentz B₀ hB₀_symm H₀ hH₀ hB₀_hodge hB₀_nondeg))
    (c : ℕ → BFJSpace V₀)
    (hc_sq : ∀ i, 0 ≤ BFJForm B₀ (c i) (c i))
    (hc_H : ∀ i, BFJForm B₀ (c i) (WithLp.toLp 2 (H₀, 0)) = 1)
    (hc_nef : ∀ i (j : ℕ),
      0 ≤ BFJForm B₀ (c i) ((sys.fStar ^ j) (WithLp.toLp 2 (H₀, (0 : lp (fun _ : ℕ => ℝ) 2)))))
    (hslow : ∀ ε > 0, ∃ A : ℝ, 0 ≤ A ∧ ∀ i (j : ℕ),
      BFJForm B₀ (c i) ((sys.fStar ^ j) (WithLp.toLp 2 (H₀, (0 : lp (fun _ : ℕ => ℝ) 2)))) ≤
        A * Real.exp (ε * j)) :
    Tendsto (fun i => bfjFst V₀ (c i)) atTop
      (nhds (bfjFst V₀ ((BFJForm B₀ (sys.u : BFJSpace V₀) (WithLp.toLp 2 (H₀, 0)))⁻¹ •
        (sys.u : BFJSpace V₀)))) := by
  let L := bfjLorentz B₀ hB₀_symm H₀ hH₀ hB₀_hodge hB₀_nondeg
  let θ : BFJSpace V₀ := (BFJForm B₀ (sys.u : BFJSpace V₀) (WithLp.toLp 2 (H₀, 0)))⁻¹ •
    (sys.u : BFJSpace V₀)
  let θ₀ : V₀ := bfjFst V₀ θ
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex_sub : ∀ m : ℕ, ∃ i ≥ m, ε ≤ dist (bfjFst V₀ (c i)) θ₀ := hfreq
  let subSeq : ℕ → ℕ := Nat.rec
    (Classical.choose (hex_sub 0))
    (fun m prev => Classical.choose (hex_sub (prev + 1)))
  have hsub_mono : StrictMono subSeq := strictMono_nat_of_lt_succ fun m => by
    have hge := (Classical.choose_spec (hex_sub (subSeq m + 1))).1
    change subSeq m < Classical.choose (hex_sub (subSeq m + 1))
    omega
  obtain ⟨φ, w, hφ_mono, hw_sq, hw_H, hform_lim, hx_lim⟩ :=
    bfj_weak_compact_subseq B₀ hB₀_symm H₀ hH₀ hB₀_hodge hB₀_nondeg
      (fun k => c (subSeq k))
      (fun k => hc_sq (subSeq k))
      (fun k => hc_H (subSeq k))
  let wL : L.H := w
  have hw_nef : ∀ j : ℕ, 0 ≤ L.B wL ((sys.fStar ^ j) L.Hvec) := fun j =>
    ge_of_tendsto (hform_lim ((sys.fStar ^ j) L.Hvec))
      (Eventually.of_forall fun k => hc_nef (subSeq (φ k)) j)
  have hw_slow : ∀ ε' > 0, ∃ A : ℝ, 0 ≤ A ∧ ∀ j : ℕ,
      L.B wL ((sys.fStar ^ j) L.Hvec) ≤ A * Real.exp (ε' * j) := by
    intro ε' hε'
    obtain ⟨A, hA_nn, hA⟩ := hslow ε' hε'
    refine ⟨A, hA_nn, fun j => ?_⟩
    exact le_of_tendsto (hform_lim ((sys.fStar ^ j) L.Hvec))
      (Eventually.of_forall fun k => hA (subSeq (φ k)) j)
  have hw_eq : wL = (L.B sys.u L.Hvec)⁻¹ • sys.u :=
    (slow_trace_eq_theta sys hw_sq hw_H hw_nef hw_slow).1
  have hw_eq' : w = θ := hw_eq
  rw [hw_eq'] at hx_lim
  rw [Metric.tendsto_atTop] at hx_lim
  obtain ⟨K, hK⟩ := hx_lim ε hε
  have hdist_lt : dist (bfjFst V₀ (c (subSeq (φ K)))) θ₀ < ε := hK K (le_refl K)
  have hdist_ge : ε ≤ dist (bfjFst V₀ (c (subSeq (φ K)))) θ₀ := by
    have h1 : ∀ m, ε ≤ dist (bfjFst V₀ (c (subSeq m))) θ₀ := by
      intro m
      cases m with
      | zero => exact (Classical.choose_spec (hex_sub 0)).2
      | succ m' => exact (Classical.choose_spec (hex_sub (subSeq m' + 1))).2
    exact h1 (φ K)
  linarith

end SlowCase

end DML.BlowupClasses
