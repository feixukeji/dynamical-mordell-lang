import FibrationHeight
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Numerical criterion for fibrations (§14.2, `lem:cartier`)

Formalizes the Hodge-index linear algebra, dimension bound on the isotropic eigenspace,
finiteness of `L`-orthogonal negative curves, algebraic perturbation bigness, and the
`k ∈ {1, δ}` height-growth exclusions of Lemma~\ref{lem:cartier} (`main.tex` lines 2935–2995).
-/

noncomputable section

namespace DML.CartierCriterion

open Filter Set Topology

/-! ### Part 1: Abstract Hodge-index bilinear space and isotropic subspaces -/

/-- A finite-dimensional real vector space equipped with a symmetric nondegenerate bilinear form
`B`, a big/ample class `H` with `B H H > 0`, and the Hodge index property on `H^⊥`. -/
structure HodgeBilinearSpace where
  V : Type
  [addCommGroup : AddCommGroup V]
  [module : Module ℝ V]
  [finDim : FiniteDimensional ℝ V]
  B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  symm : ∀ x y, B x y = B y x
  nondeg : ∀ x, (∀ y, B x y = 0) → x = 0
  H : V
  H_sq_pos : 0 < B H H
  hodge_index : ∀ x, B x H = 0 → B x x ≤ 0

attribute [instance] HodgeBilinearSpace.addCommGroup HodgeBilinearSpace.module
  HodgeBilinearSpace.finDim

namespace HodgeBilinearSpace

variable (S : HodgeBilinearSpace)

/-- Bilinearity expansion of `B (x + y) (x + y)`. -/
theorem B_add_self (x y : S.V) :
    S.B (x + y) (x + y) = S.B x x + 2 * S.B x y + S.B y y := by
  simp only [map_add, LinearMap.add_apply, S.symm y x]
  ring

/-- Bilinearity expansion of `B (x - y) (x - y)`. -/
theorem B_sub_self (x y : S.V) :
    S.B (x - y) (x - y) = S.B x x - 2 * S.B x y + S.B y y := by
  simp only [map_sub, LinearMap.sub_apply, S.symm y x]
  ring

/-- Bilinearity expansion of `B (a • x + b • y) (a • x + b • y)`. -/
theorem B_lincomb_self (a b : ℝ) (x y : S.V) :
    S.B (a • x + b • y) (a • x + b • y) =
      a ^ 2 * S.B x x + 2 * a * b * S.B x y + b ^ 2 * S.B y y := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, S.symm y x]
  ring

/-- Helper: an isotropic vector orthogonal to `H` is orthogonal to all of `H^⊥`, hence zero. -/
private theorem eq_zero_of_isotropic_perp_H {w : S.V} (hwH : S.B w S.H = 0)
    (hw_sq : S.B w w = 0) : w = 0 := by
  have hw_orth_Hperp : ∀ y, S.B y S.H = 0 → S.B w y = 0 := by
    intro y hyH
    by_contra hwy
    have hwy_ne : S.B w y ≠ 0 := hwy
    have hquad : ∀ t : ℝ, 2 * t * S.B w y + S.B y y ≤ 0 := by
      intro t
      have hth : S.B (t • w + y) S.H = 0 := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, hwH, mul_zero, zero_add, hyH]
      have h := S.hodge_index (t • w + y) hth
      rw [show t • w + y = t • w + (1 : ℝ) • y from by rw [one_smul],
        S.B_lincomb_self t 1 w y, hw_sq] at h
      linarith
    have h1 := hquad ((1 - S.B y y) / (2 * S.B w y))
    have hEq : 2 * ((1 - S.B y y) / (2 * S.B w y)) * S.B w y + S.B y y = 1 := by
      field_simp [hwy_ne]; ring
    rw [hEq] at h1
    exact absurd h1 (not_le_of_gt zero_lt_one)
  refine S.nondeg w fun y => ?_
  let y₀ : S.V := y - (S.B y S.H / S.B S.H S.H) • S.H
  have hy₀H : S.B y₀ S.H = 0 := by
    dsimp only [y₀]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ S.H_sq_pos.ne', sub_self]
  have hwy₀ : S.B w y₀ = 0 := hw_orth_Hperp y₀ hy₀H
  dsimp only [y₀] at hwy₀
  simp only [map_sub, map_smul, smul_eq_mul, hwH, mul_zero, sub_zero] at hwy₀
  exact hwy₀

/-- Every nonzero class orthogonal to `H` has strictly negative self-intersection. -/
theorem sq_neg_of_perp_H_ne_zero {w : S.V} (hwH : S.B w S.H = 0) (hw0 : w ≠ 0) :
    S.B w w < 0 :=
  lt_of_le_of_ne (S.hodge_index w hwH) fun h0 =>
    hw0 (S.eq_zero_of_isotropic_perp_H hwH h0)

/-- **Hodge Index positive-cone lemma**: two classes with positive self-intersection and
positive intersection with `H` have strictly positive mutual intersection. -/
theorem pos_of_sq_pos_and_dot_pos {x y : S.V}
    (hx_sq : 0 < S.B x x) (hx_H : 0 < S.B x S.H)
    (hy_sq : 0 < S.B y y) (hy_H : 0 < S.B y S.H) :
    0 < S.B x y := by
  by_contra hle
  push Not at hle
  let a : ℝ := S.B y S.H
  let b : ℝ := S.B x S.H
  let z : S.V := a • x - b • y
  have hzH : S.B z S.H = 0 := by
    dsimp only [z, a, b]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hz_le : S.B z z ≤ 0 := S.hodge_index z hzH
  have hz_eq : S.B z z = a ^ 2 * S.B x x - 2 * a * b * S.B x y + b ^ 2 * S.B y y := by
    have h1 := S.B_lincomb_self a (-b) x y
    simpa only [z, neg_smul, sub_eq_add_neg, neg_sq, mul_neg, neg_mul, neg_neg] using h1
  have hpos : 0 < a ^ 2 * S.B x x + b ^ 2 * S.B y y := by
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos hy_H
    have hb2 : 0 < b ^ 2 := sq_pos_of_pos hx_H
    positivity
  have hcross : 0 ≤ -2 * a * b * S.B x y := by
    have hab : 0 ≤ a * b := mul_nonneg hy_H.le hx_H.le
    have hxy : 0 ≤ -(S.B x y) := neg_nonneg.mpr hle
    have := mul_nonneg hab hxy
    linarith
  linarith

/-- **Uniqueness of the isotropic positive-`H` eigenspace (`lem:cartier`, lines 2946–2948)**:
any two isotropic classes with positive `H`-degree and zero mutual intersection are positively
proportional. -/
theorem isotropic_eigenspace_proportional {L₁ L₂ : S.V}
    (hL₁ : S.B L₁ L₁ = 0) (hL₂ : S.B L₂ L₂ = 0)
    (hL₁H : 0 < S.B L₁ S.H) (hL₂H : 0 < S.B L₂ S.H)
    (horth : S.B L₁ L₂ = 0) :
    ∃ c : ℝ, 0 < c ∧ L₂ = c • L₁ := by
  let c : ℝ := S.B L₂ S.H / S.B L₁ S.H
  have hc_pos : 0 < c := div_pos hL₂H hL₁H
  let w : S.V := L₂ - c • L₁
  have hwH : S.B w S.H = 0 := by
    dsimp only [w, c]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ hL₁H.ne', sub_self]
  have hw_sq : S.B w w = 0 := by
    have h1 := S.B_lincomb_self 1 (-c) L₂ L₁
    have hw_rew : w = (1 : ℝ) • L₂ + (-c) • L₁ := by
      dsimp only [w]; rw [one_smul, neg_smul, sub_eq_add_neg]
    rw [hw_rew, h1, hL₂, S.symm L₂ L₁, horth, hL₁]
    ring
  have hw0 : L₂ - c • L₁ = 0 := S.eq_zero_of_isotropic_perp_H hwH hw_sq
  exact ⟨c, hc_pos, sub_eq_zero.mp hw0⟩

/-- Any `Submodule ℝ S.V` on which `B` vanishes identically has dimension at most `1`. -/
theorem finrank_le_one_of_isotropic_subspace (W : Submodule ℝ S.V)
    (hW : ∀ x ∈ W, S.B x x = 0) :
    Module.finrank ℝ W ≤ 1 := by
  by_cases hbot : ∀ x ∈ W, S.B x S.H = 0
  · have hsub : W = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      exact S.eq_zero_of_isotropic_perp_H (hbot x hx) (hW x hx)
    rw [hsub, finrank_bot]
    omega
  · push Not at hbot
    obtain ⟨x₀, hx₀W, hx₀H⟩ := hbot
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      rw [h0, map_zero, LinearMap.zero_apply] at hx₀H
      exact hx₀H rfl
    have hspan : W = Submodule.span ℝ ({x₀} : Set S.V) := by
      apply le_antisymm
      · intro y hyW
        by_cases hyH : S.B y S.H = 0
        · have hy0 : y = 0 := S.eq_zero_of_isotropic_perp_H hyH (hW y hyW)
          rw [hy0]
          exact Submodule.zero_mem _
        · let z : S.V := (S.B y S.H) • x₀ - (S.B x₀ S.H) • y
          have hzW : z ∈ W := W.sub_mem (W.smul_mem _ hx₀W) (W.smul_mem _ hyW)
          have hzH : S.B z S.H = 0 := by
            dsimp only [z]
            simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
            ring
          have hz0 : z = 0 := S.eq_zero_of_isotropic_perp_H hzH (hW z hzW)
          have hy_eq : y = (S.B y S.H / S.B x₀ S.H) • x₀ := by
            have h1 : (S.B x₀ S.H) • y = (S.B y S.H) • x₀ := (sub_eq_zero.mp hz0).symm
            calc y = ((S.B x₀ S.H)⁻¹ * S.B x₀ S.H) • y := by
                  rw [inv_mul_cancel₀ hx₀H, one_smul]
              _ = (S.B x₀ S.H)⁻¹ • ((S.B x₀ S.H) • y) := by rw [mul_smul]
              _ = (S.B x₀ S.H)⁻¹ • ((S.B y S.H) • x₀) := by rw [h1]
              _ = (S.B y S.H / S.B x₀ S.H) • x₀ := by rw [smul_smul, div_eq_inv_mul]
          rw [hy_eq]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x₀))
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact hx₀W
    rw [hspan, finrank_span_singleton hx₀_ne]

/-- **Eigenspace dimension bound (`lem:cartier`, lines 2946–2948)**:
if a linear operator `T` on `S.V` scales `B` by `δ` (`B (T x) (T y) = δ * B x y`) and `k ^ 2 ≠ δ`,
then the `k`-eigenspace of `T` is isotropic and has dimension at most `1`. -/
theorem finrank_eigenspace_le_one (T : S.V →ₗ[ℝ] S.V) {k δ : ℝ} (hkδ : k ^ 2 ≠ δ)
    (hT : ∀ x y, S.B (T x) (T y) = δ * S.B x y) :
    Module.finrank ℝ (LinearMap.ker (T - k • LinearMap.id)) ≤ 1 := by
  apply S.finrank_le_one_of_isotropic_subspace
  intro x hx
  have hTx : T x = k • x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
  have h1 := hT x x
  rw [hTx] at h1
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
  have h2 : (k ^ 2 - δ) * S.B x x = 0 := by linarith
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hkδ)

/-! ### Part 2: Negative definiteness of `L^⊥ / ℝ L` and finiteness of `L`-orthogonal curves -/

/-- **No infinite pairwise-obtuse unit vectors in a finite-dimensional real inner product space**
(`lem:cartier`, lines 2957–2960): compactness of the closed unit ball excludes an infinite
`√2`-separated sequence. -/
theorem pairwise_obtuse_unit_sphere_false {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (v : ℕ → W)
    (hnorm : ∀ i, ‖v i‖ = 1)
    (hobtuse : ∀ i j, i ≠ j → inner ℝ (v i) (v j) ≤ 0) : False := by
  have hdist : ∀ i j, i ≠ j → Real.sqrt 2 ≤ dist (v i) (v j) := by
    intro i j hij
    rw [dist_eq_norm]
    have hsq : ‖v i - v j‖ ^ 2 = 2 - 2 * inner ℝ (v i) (v j) := by
      rw [norm_sub_sq_real, hnorm i, hnorm j]
      ring
    have hge2 : 2 ≤ ‖v i - v j‖ ^ 2 := by
      have := hobtuse i j hij
      linarith
    rw [← Real.sqrt_sq (norm_nonneg (v i - v j))]
    exact Real.sqrt_le_sqrt hge2
  have hmem : ∀ n, v n ∈ Metric.closedBall (0 : W) 1 := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, hnorm n]
  obtain ⟨w, _, N, hN_mono, hw_cluster⟩ :=
    (isCompact_closedBall (0 : W) 1).tendsto_subseq hmem
  rw [Metric.tendsto_atTop] at hw_cluster
  obtain ⟨K, hK⟩ := hw_cluster (Real.sqrt 2 / 2) (by positivity)
  have h1 : dist (v (N K)) w < Real.sqrt 2 / 2 := hK K (le_refl K)
  have h2 : dist (v (N (K + 1))) w < Real.sqrt 2 / 2 := hK (K + 1) (Nat.le_succ K)
  have hne : N K ≠ N (K + 1) := ne_of_lt (hN_mono (Nat.lt_succ_self K))
  have htri : dist (v (N K)) (v (N (K + 1))) ≤
      dist (v (N K)) w + dist w (v (N (K + 1))) := dist_triangle _ _ _
  rw [dist_comm w (v (N (K + 1)))] at htri
  have hsep := hdist (N K) (N (K + 1)) hne
  linarith

/-- The orthogonal complement `W(L) = {z | B z L = 0 ∧ B z H = 0}` of an isotropic
positive-`H` vector `L`. -/
def orthComplSub (L : S.V) : Submodule ℝ S.V where
  carrier := {z : S.V | S.B z L = 0 ∧ S.B z S.H = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change S.B (a + b) L = 0 ∧ S.B (a + b) S.H = 0
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, ha.1, hb.1, ha.2, hb.2, add_zero]
    exact ⟨rfl, rfl⟩
  smul_mem' c {a} ha := by
    change S.B (c • a) L = 0 ∧ S.B (c • a) S.H = 0
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      ha.1, ha.2, mul_zero]
    exact ⟨rfl, rfl⟩

/-- Decomposition `x = (B x H / B L H) • L + z` with `z ∈ orthComplSub L` for any `x ∈ L^⊥`,
when `L` is isotropic with `B L H ≠ 0`. -/
theorem perp_isotropic_decomp {L : S.V} (hLL : S.B L L = 0) (hLH : S.B L S.H ≠ 0)
    {x : S.V} (hxL : S.B x L = 0) :
    ∃ z ∈ S.orthComplSub L, x = (S.B x S.H / S.B L S.H) • L + z ∧ S.B z z = S.B x x := by
  let c : ℝ := S.B x S.H / S.B L S.H
  let z : S.V := x - c • L
  have hzH : S.B z S.H = 0 := by
    dsimp only [z, c]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ hLH, sub_self]
  have hzL : S.B z L = 0 := by
    dsimp only [z]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hxL, hLL]
    ring
  have hz_sq : S.B z z = S.B x x := by
    dsimp only [z]
    rw [S.B_sub_self x (c • L)]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hxL, hLL]
    ring
  have hzx : x = c • L + z := by
    dsimp only [z]
    rw [add_comm]
    exact (sub_add_cancel x (c • L)).symm
  exact ⟨z, ⟨hzL, hzH⟩, hzx, hz_sq⟩

/-- For an isotropic class `L` with `B L H > 0`, `L^⊥` is negative semidefinite with
kernel `ℝ ∙ L`. -/
theorem perp_isotropic_neg_semidef {L : S.V} (hLL : S.B L L = 0) (hLH : 0 < S.B L S.H)
    {x : S.V} (hxL : S.B x L = 0) :
    S.B x x ≤ 0 ∧ (S.B x x = 0 ↔ ∃ c : ℝ, x = c • L) := by
  obtain ⟨z, hz, hx_eq, hz_sq⟩ := S.perp_isotropic_decomp hLL hLH.ne' hxL
  refine ⟨by rw [← hz_sq]; exact S.hodge_index z hz.2, ⟨fun hx0 => ?_, fun ⟨c, hc⟩ => ?_⟩⟩
  · have hz0 : z = 0 := S.eq_zero_of_isotropic_perp_H hz.2 (hz_sq.trans hx0)
    have hx_eq' : x = (S.B x S.H / S.B L S.H) • L :=
      calc x = (S.B x S.H / S.B L S.H) • L + z := hx_eq
        _ = (S.B x S.H / S.B L S.H) • L := by rw [hz0, add_zero]
    exact ⟨S.B x S.H / S.B L S.H, hx_eq'⟩
  · rw [hc]
    simp [hLL]

/-- The `InnerProductSpace.Core` structure `-B` on `orthComplSub L`. -/
@[instance_reducible]
def orthComplCore {L : S.V} : InnerProductSpace.Core ℝ (S.orthComplSub L) where
  inner z₁ z₂ := -S.B z₁.1 z₂.1
  conj_inner_symm z₁ z₂ := by simp [S.symm z₁.1 z₂.1]
  re_inner_nonneg z := by
    change 0 ≤ -S.B z.1 z.1
    exact neg_nonneg.mpr (S.hodge_index z.1 z.2.2)
  add_left z₁ z₂ z₃ := by
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply]
    ring
  smul_left z₁ z₂ r := by
    simp only [Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
      RCLike.conj_to_real]
    ring
  definite z hz := by
    change -S.B z.1 z.1 = 0 at hz
    exact Subtype.ext (S.eq_zero_of_isotropic_perp_H z.2.2 (neg_eq_zero.mp hz))

/-- The induced `NormedAddCommGroup` structure on `orthComplSub L`. -/
@[instance_reducible]
def orthComplNormedAddCommGroup {L : S.V} : NormedAddCommGroup (S.orthComplSub L) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (S.orthComplSub L) _ _ _ S.orthComplCore

/-- The induced real `InnerProductSpace` structure on `orthComplSub L`. -/
@[instance_reducible]
def orthComplInner {L : S.V} :
    @InnerProductSpace ℝ (S.orthComplSub L) _ S.orthComplNormedAddCommGroup.toSeminormedAddCommGroup :=
  InnerProductSpace.ofCore S.orthComplCore.toCore

/-- **Finiteness of `L`-orthogonal negative curves (`lem:cartier`, lines 2956–2960)**:
for an isotropic class `L` with `B L H > 0` and any family `F` of nonzero vectors orthogonal
to `L` with pairwise nonnegative mutual intersections, only finitely many members of `F` have
strictly negative self-intersection (all others are proportional to `L`). -/
theorem finite_nonproportional_L_orthogonal {L : S.V} (hLL : S.B L L = 0) (hLH : 0 < S.B L S.H)
    {F : Set S.V} (_hne : ∀ x ∈ F, x ≠ 0)
    (horthL : ∀ x ∈ F, S.B x L = 0)
    (hpair : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 0 ≤ S.B x y) :
    ({x ∈ F | S.B x x < 0}).Finite := by
  by_contra hinf
  let W := S.orthComplSub L
  let normedW : NormedAddCommGroup W := S.orthComplNormedAddCommGroup
  let ipsW : @InnerProductSpace ℝ W _ normedW.toSeminormedAddCommGroup := S.orthComplInner
  have : FiniteDimensional ℝ W := inferInstance
  have hinf' : Set.Infinite {x : S.V | x ∈ F ∧ S.B x x < 0} := hinf
  have : Infinite {x : S.V // x ∈ F ∧ S.B x x < 0} := hinf'.to_subtype
  let emb := Infinite.natEmbedding {x : S.V // x ∈ F ∧ S.B x x < 0}
  let c : ℕ → S.V := fun n => (emb n).1
  have hc_inj : Function.Injective c := fun i j hij => emb.injective (Subtype.ext hij)
  have hc_F : ∀ n, c n ∈ F := fun n => (emb n).2.1
  have hc_neg : ∀ n, S.B (c n) (c n) < 0 := fun n => (emb n).2.2
  have hc_L : ∀ n, S.B (c n) L = 0 := fun n => horthL (c n) (hc_F n)
  have hdec : ∀ n, ∃ z : W, c n = (S.B (c n) S.H / S.B L S.H) • L + z.1 ∧
      S.B z.1 z.1 = S.B (c n) (c n) := fun n => by
    obtain ⟨z, hz, h1, h2⟩ := S.perp_isotropic_decomp hLL hLH.ne' (hc_L n)
    exact ⟨⟨z, hz⟩, h1, h2⟩
  choose z hcz hz_sq using hdec
  have hz_neg : ∀ n, S.B (z n).1 (z n).1 < 0 := fun n => (hz_sq n).symm ▸ hc_neg n
  have hz_norm_pos : ∀ n, 0 < -S.B (z n).1 (z n).1 := fun n => neg_pos.mpr (hz_neg n)
  let v : ℕ → W := fun n => (Real.sqrt (-S.B (z n).1 (z n).1))⁻¹ • z n
  have hv_norm : ∀ n, @norm W normedW.toNorm (v n) = 1 := by
    intro n
    have hsq : @norm W normedW.toNorm (v n) ^ 2 = 1 := by
      rw [ipsW.norm_sq_eq_re_inner (v n)]
      change -S.B (v n).1 (v n).1 = 1
      simp only [v, Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hsq_s : Real.sqrt (-S.B (z n).1 (z n).1) ^ 2 = -S.B (z n).1 (z n).1 :=
        Real.sq_sqrt (hz_norm_pos n).le
      calc -((Real.sqrt (-S.B (z n).1 (z n).1))⁻¹ *
            ((Real.sqrt (-S.B (z n).1 (z n).1))⁻¹ * S.B (z n).1 (z n).1))
          = (Real.sqrt (-S.B (z n).1 (z n).1) ^ 2)⁻¹ * (-S.B (z n).1 (z n).1) := by ring
        _ = (-S.B (z n).1 (z n).1)⁻¹ * (-S.B (z n).1 (z n).1) := by rw [hsq_s]
        _ = 1 := inv_mul_cancel₀ (hz_norm_pos n).ne'
    have hnn : 0 ≤ @norm W normedW.toNorm (v n) :=
      @norm_nonneg W normedW.toSeminormedAddCommGroup.toSeminormedAddGroup (v n)
    nlinarith [hsq, hnn]
  have hv_inj : Function.Injective v := by
    intro i j hij
    by_contra hne_ij
    have hc_ne : c i ≠ c j := fun e => hne_ij (hc_inj e)
    let si : ℝ := Real.sqrt (-S.B (z i).1 (z i).1)
    let sj : ℝ := Real.sqrt (-S.B (z j).1 (z j).1)
    have hsi_pos : 0 < si := Real.sqrt_pos.mpr (hz_norm_pos i)
    have hsj_pos : 0 < sj := Real.sqrt_pos.mpr (hz_norm_pos j)
    let r : ℝ := si / sj
    have hr_pos : 0 < r := div_pos hsi_pos hsj_pos
    have hz_rel : z i = r • z j := by
      have h1 : si⁻¹ • z i = sj⁻¹ • z j := by
        simpa only [v, si, sj] using hij
      have h2 := congrArg (si • ·) h1
      rw [smul_smul, mul_inv_cancel₀ hsi_pos.ne', one_smul, smul_smul] at h2
      have hsi : si * sj⁻¹ = r := by dsimp only [r]; rw [div_eq_mul_inv]
      rwa [hsi] at h2
    let β : ℝ := (S.B (c i) S.H / S.B L S.H) - r * (S.B (c j) S.H / S.B L S.H)
    have hc_rel : c i = r • c j + β • L := by
      have hsmul : (r • z j).1 = r • (z j).1 := rfl
      rw [hcz i, hcz j, hz_rel, hsmul]
      dsimp only [β]
      rw [smul_add, smul_smul, sub_smul]
      abel
    have hci_sq : S.B (c i) (c i) = r * S.B (c i) (c j) :=
      calc S.B (c i) (c i) = S.B (c i) (r • c j + β • L) := congrArg (S.B (c i)) hc_rel
        _ = r * S.B (c i) (c j) := by simp [hc_L i]
    have hnn : 0 ≤ S.B (c i) (c j) := hpair (c i) (hc_F i) (c j) (hc_F j) hc_ne
    have hge0 : 0 ≤ S.B (c i) (c i) := by rw [hci_sq]; exact mul_nonneg hr_pos.le hnn
    linarith [hc_neg i]
  have hv_obtuse : ∀ i j, i ≠ j → @inner ℝ W ipsW.toInner (v i) (v j) ≤ 0 := by
    intro i j hij
    have hc_ne : c i ≠ c j := fun e => hij (hc_inj e)
    have hsi_pos : 0 < Real.sqrt (-S.B (z i).1 (z i).1) := Real.sqrt_pos.mpr (hz_norm_pos i)
    have hsj_pos : 0 < Real.sqrt (-S.B (z j).1 (z j).1) := Real.sqrt_pos.mpr (hz_norm_pos j)
    change -S.B (v i).1 (v j).1 ≤ 0
    simp only [v, Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hprod_eq : S.B (z i).1 (z j).1 = S.B (c i) (c j) :=
      calc S.B (z i).1 (z j).1
          = S.B ((S.B (c i) S.H / S.B L S.H) • L + (z i).1) (z j).1 := by
            rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
              show S.B L (z j).1 = 0 from by rw [S.symm]; exact (z j).2.1, mul_zero, zero_add]
        _ = S.B (c i) (z j).1 := by rw [← hcz i]
        _ = S.B (c i) ((S.B (c j) S.H / S.B L S.H) • L + (z j).1) := by
            rw [map_add, map_smul, smul_eq_mul, hc_L i, mul_zero, zero_add]
        _ = S.B (c i) (c j) := congrArg (S.B (c i)) (hcz j).symm
    rw [hprod_eq]
    have hdenom_pos : 0 < (Real.sqrt (-S.B (z j).1 (z j).1))⁻¹ *
        ((Real.sqrt (-S.B (z i).1 (z i).1))⁻¹) :=
      mul_pos (inv_pos.mpr hsj_pos) (inv_pos.mpr hsi_pos)
    have hnn : 0 ≤ S.B (c i) (c j) := hpair (c i) (hc_F i) (c j) (hc_F j) hc_ne
    have hrew : (Real.sqrt (-S.B (z j).1 (z j).1))⁻¹ *
        ((Real.sqrt (-S.B (z i).1 (z i).1))⁻¹ * S.B (c i) (c j)) =
        ((Real.sqrt (-S.B (z j).1 (z j).1))⁻¹ * (Real.sqrt (-S.B (z i).1 (z i).1))⁻¹) *
          S.B (c i) (c j) := by ring
    rw [hrew]
    exact neg_nonpos.mpr (mul_nonneg hdenom_pos.le hnn)
  exact @pairwise_obtuse_unit_sphere_false W normedW ipsW _ v hv_norm hv_obtuse

end HodgeBilinearSpace

/-! ### Part 3: Algebraic perturbation bigness (`lem:cartier`, lines 2969–2973) -/

section PerturbationBigness

variable {V VY : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup VY] [Module ℝ VY]
  (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (BY : VY →ₗ[ℝ] VY →ₗ[ℝ] ℝ)
  (pStar qStar : V →ₗ[ℝ] VY) (H L A : V)

/-- **Perturbation bigness for `k = 1` (`lem:cartier`, lines 2969–2973)**:
with `Q^* H · Q^* H = δ H^2`, `Q^* H · p^* x = H · x`, and `Q^* H · p^* L = δ H L`, the class
`D = Q^* H - α p^* H + C p^* L` has strictly positive self-intersection and strictly positive
intersection with `p^* L` for every `C ≥ 0`, and strictly positive intersection with `p^* A`
whenever `(α - 1) * B A H < C * B A L`. -/
theorem big_perturbation_k_eq_one {α δ C : ℝ}
    (hB_symm : ∀ x y, B x y = B y x)
    (hBY_symm : ∀ x y, BY x y = BY y x)
    (hp : ∀ x y, BY (pStar x) (pStar y) = B x y)
    (hqH_sq : BY (qStar H) (qStar H) = δ * B H H)
    (hqH_p : ∀ x, BY (qStar H) (pStar x) = B H x)
    (hqH_pL : BY (qStar H) (pStar L) = δ * B H L)
    (hLL : B L L = 0)
    (hα1 : 1 < α) (hα_lt : α < δ) (hHH : 0 < B H H) (hHL : 0 < B H L)
    (hC : 0 ≤ C) (hC_AL : (α - 1) * B A H < C * B A L) :
    let D : VY := qStar H - α • pStar H + C • pStar L
    0 < BY D D ∧ 0 < BY D (pStar L) ∧ 0 < BY D (pStar A) := by
  intro D
  have hδα : 0 < δ - α := sub_pos.mpr hα_lt
  have hα1_pos : 0 < α - 1 := sub_pos.mpr hα1
  have hquad_pos : 0 < α ^ 2 - 2 * α + δ := by
    have h1 : 0 < (α - 1) ^ 2 := sq_pos_of_pos hα1_pos
    have h2 : 0 < δ - 1 := by linarith
    nlinarith
  have hD_sq : BY D D = (α ^ 2 - 2 * α + δ) * B H H + 2 * C * ((δ - α) * B H L) := by
    dsimp only [D]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hBY_symm (pStar H) (qStar H),
      hBY_symm (pStar L) (qStar H), hBY_symm (pStar L) (pStar H),
      hp H H, hp H L, hp L L, hqH_sq, hqH_p H, hqH_pL, hLL]
    ring
  have hD_L : BY D (pStar L) = (δ - α) * B H L := by
    dsimp only [D]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hqH_pL, hp H L, hp L L, hLL]
    ring
  have hD_A : BY D (pStar A) = C * B A L - (α - 1) * B A H := by
    dsimp only [D]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hqH_p A, hp H A, hp L A,
      hB_symm H A, hB_symm L A]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hD_sq]
    have h1 : 0 < (α ^ 2 - 2 * α + δ) * B H H := mul_pos hquad_pos hHH
    have h2 : 0 ≤ 2 * C * ((δ - α) * B H L) :=
      mul_nonneg (by linarith) (mul_nonneg hδα.le hHL.le)
    linarith
  · rw [hD_L]
    exact mul_pos hδα hHL
  · rw [hD_A]
    linarith

/-- **Negated perturbation bigness for `k = δ` (`lem:cartier`, lines 2969–2973)**:
with `Q^* H · Q^* H = δ H^2`, `Q^* H · p^* x = H · x`, and `Q^* H · p^* L = H L`, the class
`D = α p^* H - Q^* H + C p^* L` has strictly positive self-intersection and strictly positive
intersection with both `p^* L` and `p^* A` for every `C ≥ 0`. -/
theorem big_perturbation_k_eq_delta_neg {α δ C : ℝ}
    (hB_symm : ∀ x y, B x y = B y x)
    (hBY_symm : ∀ x y, BY x y = BY y x)
    (hp : ∀ x y, BY (pStar x) (pStar y) = B x y)
    (hqH_sq : BY (qStar H) (qStar H) = δ * B H H)
    (hqH_p : ∀ x, BY (qStar H) (pStar x) = B H x)
    (hqH_pL : BY (qStar H) (pStar L) = B H L)
    (hLL : B L L = 0)
    (hα1 : 1 < α) (hα_lt : α < δ) (hHH : 0 < B H H) (hHL : 0 < B H L)
    (hAH : 0 < B A H) (hAL : 0 ≤ B A L) (hC : 0 ≤ C) :
    let D : VY := α • pStar H - qStar H + C • pStar L
    0 < BY D D ∧ 0 < BY D (pStar L) ∧ 0 < BY D (pStar A) := by
  intro D
  have hα1_pos : 0 < α - 1 := sub_pos.mpr hα1
  have hquad_pos : 0 < (α - 1) ^ 2 + (δ - 1) := by
    have h1 : 0 < (α - 1) ^ 2 := sq_pos_of_pos hα1_pos
    have h2 : 0 < δ - 1 := by linarith
    linarith
  have hquad_eq : α ^ 2 - 2 * α + δ = (α - 1) ^ 2 + (δ - 1) := by ring
  have hD_sq : BY D D =
      ((α - 1) ^ 2 + (δ - 1)) * B H H + 2 * C * ((α - 1) * B H L) := by
    dsimp only [D]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hBY_symm (pStar H) (qStar H),
      hBY_symm (pStar L) (qStar H), hBY_symm (pStar L) (pStar H),
      hp H H, hp H L, hp L L, hqH_sq, hqH_p H, hqH_pL, hLL]
    rw [← hquad_eq]
    ring
  have hD_L : BY D (pStar L) = (α - 1) * B H L := by
    dsimp only [D]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hqH_pL, hp H L, hp L L, hLL, mul_zero, add_zero]
    ring
  have hD_A : BY D (pStar A) = (α - 1) * B A H + C * B A L := by
    dsimp only [D]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hqH_p A, hp H A, hp L A,
      hB_symm H A, hB_symm L A]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hD_sq]
    have h1 : 0 < ((α - 1) ^ 2 + (δ - 1)) * B H H := mul_pos hquad_pos hHH
    have h2 : 0 ≤ 2 * C * ((α - 1) * B H L) :=
      mul_nonneg (by linarith) (mul_nonneg hα1_pos.le hHL.le)
    linarith
  · rw [hD_L]
    exact mul_pos hα1_pos hHL
  · rw [hD_A]
    have h1 : 0 < (α - 1) * B A H := mul_pos hα1_pos hAH
    have h2 : 0 ≤ C * B A L := mul_nonneg hC hAL
    linarith

end PerturbationBigness

/-! ### Part 4: Height-growth exclusions for `k = 1` and `k = δ` (`lem:cartier`, lines 2985–2995) -/

section HeightExclusions

/-- **Uniform `H`-degree bound for `k = 1` (`lem:cartier`, lines 2985–2990)**:
applying `excess_bound_of_relative_growth` to `b n = M + |t n|` and `h n`, if along visits
`φ j → ∞` to a fixed horizontal curve `C` the ratio `h (φ j) / b (φ j)` converges to `R`, then
`h n ≤ max R (C / (α - γ)) * b n` on the tail `n ≥ N₀`; hence along visits to any forward
image curve `C^{(j)}` with `0 < a j ≤ a 0` and `h (ψ k) / b (ψ k) → H_j / a_j`, we have
`H_j ≤ max R (C / (α - γ)) * a 0` for all `j` (contradicting `lem:boundedfamily`). -/
theorem cartier_k_eq_one_bounded_degrees {h b : ℕ → ℝ} {a Hdeg : ℕ → ℝ}
    {α γ C R : ℝ} {N₀ : ℕ}
    (hγ : 1 < γ) (hγα : γ < α) (hC : 0 ≤ C)
    (hb_pos : ∀ n ≥ N₀, 0 < b n)
    (hb_step : ∀ n ≥ N₀, b (n + 1) ≤ γ * b n)
    (hh_step : ∀ n ≥ N₀, α * h n - C * b n ≤ h (n + 1))
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (hratio : Tendsto (fun j => h (φ j) / b (φ j)) atTop (nhds R))
    (ha_pos : ∀ j, 0 < a j) (ha_noninc : ∀ j, a j ≤ a 0)
    (ψ : ℕ → ℕ → ℕ)
    (hψ_tendsto : ∀ j, Tendsto (ψ j) atTop atTop)
    (hψ_ratio : ∀ j, Tendsto (fun k => h (ψ j k) / b (ψ j k)) atTop (nhds (Hdeg j / a j))) :
    ∃ M_h : ℝ, 0 ≤ M_h ∧ ∀ j, Hdeg j ≤ M_h * a 0 := by
  let M_h : ℝ := max R (C / (α - γ))
  have hM_h_nn : 0 ≤ M_h := le_trans (div_nonneg hC (sub_pos.mpr hγα).le) (le_max_right _ _)
  have hbound : ∀ n ≥ N₀, h n ≤ M_h * b n :=
    DML.FibrationHeight.excess_bound_of_relative_growth hγ hγα hC rfl hb_pos hb_step hh_step
      φ hφ hratio
  refine ⟨M_h, hM_h_nn, fun j => ?_⟩
  have hev : ∀ᶠ k in atTop, h (ψ j k) / b (ψ j k) ≤ M_h := by
    filter_upwards [(hψ_tendsto j).eventually (eventually_ge_atTop N₀)] with k hk
    have hbpos : 0 < b (ψ j k) := hb_pos (ψ j k) hk
    exact (div_le_iff₀ hbpos).mpr (hbound (ψ j k) hk)
  have hdiv_le : Hdeg j / a j ≤ M_h := le_of_tendsto_of_tendsto (hψ_ratio j) tendsto_const_nhds hev
  have haj := ha_pos j
  have hHj_le : Hdeg j ≤ M_h * a j := (div_le_iff₀ haj).mp hdiv_le
  exact le_trans hHj_le (mul_le_mul_of_nonneg_left (ha_noninc j) hM_h_nn)

/-- Helper: if `|t (n + 1) - δ * t n| ≤ K` with `1 < δ`, then `t n = c₀ * δ ^ n + s n` with
`|s n| ≤ K / (δ - 1)` for all `n`. -/
private theorem geom_recurrence_approx {t : ℕ → ℝ} {δ K : ℝ}
    (hδ : 1 < δ) (hK : 0 ≤ K) (ht : ∀ n, |t (n + 1) - δ * t n| ≤ K) :
    ∃ c₀ : ℝ, ∀ n, |t n - c₀ * δ ^ n| ≤ K / (δ - 1) := by
  have hδ_pos : 0 < δ := by linarith
  have hδ1_pos : 0 < δ - 1 := sub_pos.mpr hδ
  let r : ℕ → ℝ := fun n => t n / δ ^ n
  have hstep : ∀ m, |r (m + 1) - r m| ≤ (K / δ) * (1 / δ) ^ m := by
    intro m
    have h1 : r (m + 1) - r m = (t (m + 1) - δ * t m) / δ ^ (m + 1) := by
      dsimp only [r]
      rw [pow_succ]
      field_simp [hδ_pos.ne', (pow_pos hδ_pos m).ne']
    rw [h1, abs_div, abs_of_pos (pow_pos hδ_pos (m + 1))]
    have hnum := ht m
    have hden_pos : 0 < δ ^ (m + 1) := pow_pos hδ_pos (m + 1)
    rw [div_le_iff₀ hden_pos]
    calc |t (m + 1) - δ * t m| ≤ K := hnum
      _ = (K / δ) * (1 / δ) ^ m * δ ^ (m + 1) := by
          rw [one_div, inv_pow, pow_succ]
          field_simp [hδ_pos.ne']
  have hgeom : ∀ k : ℕ, ∑ j ∈ Finset.range k, (1 / δ) ^ j ≤ δ / (δ - 1) := by
    intro k
    have hlt1 : (1 / δ : ℝ) < 1 := (div_lt_one hδ_pos).mpr hδ
    have hnn : (0 : ℝ) ≤ 1 / δ := by positivity
    rw [geom_sum_eq (ne_of_lt hlt1)]
    have hsub : 1 - (1 / δ) ^ k ≤ 1 := by
      have : 0 ≤ (1 / δ) ^ k := pow_nonneg hnn k
      linarith
    have hden : 0 < 1 - 1 / δ := sub_pos.mpr hlt1
    calc ((1 / δ) ^ k - 1) / (1 / δ - 1)
        = (1 - (1 / δ) ^ k) / (1 - 1 / δ) := by
          rw [← neg_div_neg_eq (1 - (1 / δ) ^ k) (1 - 1 / δ)]; ring_nf
      _ ≤ 1 / (1 - 1 / δ) := div_le_div_of_nonneg_right hsub hden.le
      _ = δ / (δ - 1) := by field_simp [hδ_pos.ne', hδ1_pos.ne']
  have htail : ∀ n m : ℕ, n ≤ m → |r m - r n| ≤ (K / (δ - 1)) * (1 / δ) ^ n := by
    intro n m hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hsum : ∀ k, |r (n + k) - r n| ≤ ∑ j ∈ Finset.range k, (K / δ) * (1 / δ) ^ (n + j) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show n + (k + 1) = (n + k) + 1 by omega, Finset.sum_range_succ]
        have htri : |r (n + k + 1) - r n| ≤ |r (n + k + 1) - r (n + k)| + |r (n + k) - r n| := by
          have := abs_add_le (r (n + k + 1) - r (n + k)) (r (n + k) - r n)
          simpa [sub_add_sub_cancel] using this
        linarith [hstep (n + k)]
    have hrew : ∑ j ∈ Finset.range k, (K / δ) * (1 / δ) ^ (n + j) =
        (K / δ) * (1 / δ) ^ n * ∑ j ∈ Finset.range k, (1 / δ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]; ring
    have hsum_k := hsum k
    rw [hrew] at hsum_k
    calc |r (n + k) - r n|
        ≤ (K / δ) * (1 / δ) ^ n * ∑ j ∈ Finset.range k, (1 / δ) ^ j := hsum_k
      _ ≤ (K / δ) * (1 / δ) ^ n * (δ / (δ - 1)) :=
          mul_le_mul_of_nonneg_left (hgeom k) (mul_nonneg (div_nonneg hK hδ_pos.le) (pow_nonneg (by positivity) n))
      _ = (K / (δ - 1)) * (1 / δ) ^ n := by field_simp [hδ_pos.ne', hδ1_pos.ne']
  let E : ℝ := K / (δ - 1)
  have hmem : ∀ m, r m ∈ Metric.closedBall (r 0) E := by
    intro m
    rw [Metric.mem_closedBall, Real.dist_eq]
    simpa only [pow_zero, mul_one] using htail 0 m (Nat.zero_le m)
  obtain ⟨c₀, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall (r 0) E).tendsto_subseq hmem
  refine ⟨c₀, fun n => ?_⟩
  have hlev : ∀ᶠ k in atTop, |r n - r (φ k)| ≤ E * (1 / δ) ^ n := by
    filter_upwards [hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop n)] with k hk
    rw [abs_sub_comm]
    exact htail n (φ k) hk
  have hlim_diff : Tendsto (fun k => |r n - r (φ k)|) atTop (nhds |r n - c₀|) :=
    (tendsto_const_nhds.sub hφ_lim).abs
  have hrn_le : |r n - c₀| ≤ E * (1 / δ) ^ n :=
    le_of_tendsto hlim_diff hlev
  have hmul : |t n - c₀ * δ ^ n| = |r n - c₀| * δ ^ n := by
    have h1 : t n - c₀ * δ ^ n = (r n - c₀) * δ ^ n := by
      dsimp only [r]
      rw [sub_mul, div_mul_cancel₀ _ (pow_pos hδ_pos n).ne']
    rw [h1, abs_mul, abs_of_pos (pow_pos hδ_pos n)]
  rw [hmul]
  calc |r n - c₀| * δ ^ n
      ≤ (E * (1 / δ) ^ n) * δ ^ n := mul_le_mul_of_nonneg_right hrn_le (pow_nonneg hδ_pos.le n)
    _ = E := by
        rw [mul_assoc, one_div, inv_pow, inv_mul_cancel₀ (pow_pos hδ_pos n).ne', mul_one]

/-- Helper: if `u (n + 1) ≤ ρ * u n + K'` with `0 ≤ ρ < 1`, then `u n` is
uniformly bounded above. -/
private theorem bounded_of_linear_contraction {u : ℕ → ℝ} {ρ K' : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hstep : ∀ n, u (n + 1) ≤ ρ * u n + K') :
    ∀ n, u n ≤ max (u 0) (K' / (1 - ρ)) := by
  let M : ℝ := max (u 0) (K' / (1 - ρ))
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  intro n
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    have hM_ge : K' / (1 - ρ) ≤ M := le_max_right _ _
    have hK'_le : K' ≤ (1 - ρ) * M := by
      have := (div_le_iff₀ h1ρ).mp hM_ge
      linarith
    have h1 := hstep n
    have h2 : ρ * u n ≤ ρ * M := mul_le_mul_of_nonneg_left ih hρ0
    linarith

/-- **Uniform `H`-degree bound for `k = δ` (`lem:cartier`, lines 2991–2994)**:
given `δ > 1`, `1 < α < δ`, `|t (n + 1) - δ * t n| ≤ K`, `h (n + 1) ≤ α * h n + C * (1 + |t n|)`,
`|t n| ≤ C_H * h n`, a cofinal visit sequence `φ j → ∞` with `t (φ j) / h (φ j) → r > 0` and
`h (φ j) → ∞`, and `(eq:ratioheight)` `h (φ j - i) / h (φ j) → D i / (m i * D_0)` with
`0 < m i ≤ C_m * δ ^ i` (`D_0 > 0`), the degrees `D i` are uniformly bounded for all `i`
(contradicting `lem:boundedfamily`). -/
theorem cartier_k_eq_delta_bounded_degrees {h t D m : ℕ → ℝ} {φ : ℕ → ℕ}
    {δ α K C C_H r D_0 C_m : ℝ}
    (hδ : 1 < δ) (hα1 : 1 < α) (hαδ : α < δ)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hCH : 0 < C_H) (hr : 0 < r) (hD0 : 0 < D_0) (hCm : 0 ≤ C_m)
    (ht_step : ∀ n, |t (n + 1) - δ * t n| ≤ K)
    (hh_upper : ∀ n, h (n + 1) ≤ α * h n + C * (1 + |t n|))
    (ht_h : ∀ n, |t n| ≤ C_H * h n)
    (hφ_mono : StrictMono φ)
    (hφ_ge : ∀ j i, i ≤ φ j)
    (hratio : Tendsto (fun j => t (φ j) / h (φ j)) atTop (nhds r))
    (hh_grow : Tendsto (fun j => h (φ j)) atTop atTop)
    (heq_ratio : ∀ i, Tendsto (fun j => h (φ j - i) / h (φ j)) atTop (nhds (D i / (m i * D_0))))
    (hm_pos : ∀ i, 0 < m i)
    (hm_bound : ∀ i, m i ≤ C_m * δ ^ i) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, D i ≤ B := by
  have hδ_pos : 0 < δ := by linarith
  have hδ1_pos : 0 < δ - 1 := sub_pos.mpr hδ
  obtain ⟨c₀, ht_approx⟩ := geom_recurrence_approx hδ hK ht_step
  let E : ℝ := K / (δ - 1)
  -- Step 1: `h n ≤ M_u * δ ^ n` from `h (n + 1) ≤ α * h n + C * (1 + |t n|)`.
  have h_abs_t : ∀ n, |t n| ≤ (|c₀| + E) * δ ^ n := by
    intro n
    have h1 : |t n| ≤ |c₀ * δ ^ n| + |t n - c₀ * δ ^ n| := by
      have := abs_add_le (c₀ * δ ^ n) (t n - c₀ * δ ^ n)
      simpa [add_sub_cancel] using this
    have h2 : |c₀ * δ ^ n| = |c₀| * δ ^ n := by
      rw [abs_mul, abs_of_pos (pow_pos hδ_pos n)]
    have h3 : |t n - c₀ * δ ^ n| ≤ E := ht_approx n
    have hδn : 1 ≤ δ ^ n := one_le_pow₀ hδ.le
    have h4 : (|c₀| + E) * 1 ≤ (|c₀| + E) * δ ^ n :=
      mul_le_mul_of_nonneg_left hδn (by positivity)
    rw [mul_one, add_mul] at h4
    have h5 : E * 1 ≤ E * δ ^ n := mul_le_mul_of_nonneg_left hδn (by positivity)
    rw [mul_one] at h5
    linarith [h1, h2, h3, h4, h5]
  let K' : ℝ := (C * (1 + |c₀| + E)) / δ
  let u : ℕ → ℝ := fun n => h n / δ ^ n
  have hu_step : ∀ n, u (n + 1) ≤ (α / δ) * u n + K' := by
    intro n
    dsimp only [u]
    have h1 := hh_upper n
    have h2 := h_abs_t n
    have hC_mul : C * (1 + |t n|) ≤ C * (1 + |c₀| + E) * δ ^ n := by
      have hδn : 1 ≤ δ ^ n := one_le_pow₀ hδ.le
      have := mul_le_mul_of_nonneg_left (by nlinarith : 1 + |t n| ≤ (1 + |c₀| + E) * δ ^ n) hC
      linarith [show C * ((1 + |c₀| + E) * δ ^ n) = C * (1 + |c₀| + E) * δ ^ n by ring]
    have h3 : h (n + 1) ≤ α * h n + C * (1 + |c₀| + E) * δ ^ n := by linarith
    have hdiv : h (n + 1) / δ ^ (n + 1) ≤ (α * h n + C * (1 + |c₀| + E) * δ ^ n) / δ ^ (n + 1) :=
      div_le_div_of_nonneg_right h3 (by positivity)
    have hrew : (α * h n + C * (1 + |c₀| + E) * δ ^ n) / δ ^ (n + 1) =
        (α / δ) * (h n / δ ^ n) + K' := by
      dsimp only [K']
      rw [pow_succ]
      field_simp [hδ_pos.ne', (pow_pos hδ_pos n).ne']
    linarith
  have hρ0 : 0 ≤ α / δ := div_nonneg (by linarith) hδ_pos.le
  have hρ1 : α / δ < 1 := (div_lt_one hδ_pos).mpr hαδ
  obtain ⟨M_u, hMu_pos, hMu_bound⟩ : ∃ M_u : ℝ, 0 < M_u ∧ ∀ n, h n ≤ M_u * δ ^ n := by
    let M₀ : ℝ := max (u 0) (K' / (1 - α / δ))
    refine ⟨max 1 M₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n => ?_⟩
    have hun : h n / δ ^ n ≤ M₀ := bounded_of_linear_contraction hρ0 hρ1 hu_step n
    have hle : h n ≤ M₀ * δ ^ n := by
      rwa [div_le_iff₀ (pow_pos hδ_pos n)] at hun
    have hδn : 0 ≤ δ ^ n := pow_nonneg hδ_pos.le n
    exact le_trans hle (mul_le_mul_of_nonneg_right (le_max_right 1 M₀) hδn)
  -- Step 2: `t (φ j) → ∞`, hence `c₀ > 0`.
  have ht_grow : Tendsto (fun j => t (φ j)) atTop atTop := by
    have hlow_t : ∀ᶠ j in atTop, (r / 2) * h (φ j) ≤ t (φ j) := by
      have h1 : ∀ᶠ j in atTop, r / 2 ≤ t (φ j) / h (φ j) :=
        hratio.eventually (eventually_ge_nhds (by linarith : r / 2 < r))
      have h2 : ∀ᶠ j in atTop, 0 < h (φ j) :=
        hh_grow.eventually (eventually_gt_atTop 0)
      filter_upwards [h1, h2] with j hj hhj
      exact (le_div_iff₀ hhj).mp hj
    exact tendsto_atTop_mono' atTop hlow_t (hh_grow.const_mul_atTop (half_pos hr))
  have hc₀_pos : 0 < c₀ := by
    by_contra hle
    push Not at hle
    have ht_up : ∀ n, t n ≤ E := by
      intro n
      have h1 := (abs_le.mp (ht_approx n)).2
      have hδn : 0 ≤ δ ^ n := pow_nonneg hδ_pos.le n
      nlinarith
    obtain ⟨j, hj⟩ := (ht_grow.eventually (eventually_gt_atTop E)).exists
    linarith [ht_up (φ j)]
  -- Step 3: `m_h * δ ^ n ≤ h n` on the tail from `|t n| ≤ C_H * h n` and `c₀ > 0`.
  let m_h : ℝ := c₀ / (2 * C_H)
  have hmh_pos : 0 < m_h := div_pos hc₀_pos (by linarith)
  have h_low_h : ∀ᶠ n in atTop, m_h * δ ^ n ≤ h n := by
    have hpow_gt : Tendsto (fun n : ℕ => c₀ * δ ^ n) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hδ).const_mul_atTop hc₀_pos
    filter_upwards [hpow_gt.eventually (eventually_ge_atTop (2 * E))] with n hn
    have ht_ge : c₀ * δ ^ n - E ≤ t n := by linarith [(abs_le.mp (ht_approx n)).1]
    have ht_le : t n ≤ C_H * h n := (le_abs_self (t n)).trans (ht_h n)
    have hhalf : (c₀ / 2) * δ ^ n ≤ t n := by linarith
    dsimp only [m_h]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 2 * C_H)]
    linarith
  -- Step 4: Bound `D i / (m i * D_0)` and deduce `D i ≤ B` for all `i`.
  let M_ratio : ℝ := M_u / m_h
  have hMratio_pos : 0 < M_ratio := div_pos hMu_pos hmh_pos
  have hD_bound : ∀ i, D i ≤ M_ratio * D_0 * C_m := by
    intro i
    have hev_h : ∀ᶠ j in atTop, h (φ j - i) / h (φ j) ≤ M_ratio * (1 / δ) ^ i := by
      filter_upwards [hφ_mono.tendsto_atTop.eventually h_low_h] with j hj_j
      have hnum : h (φ j - i) ≤ M_u * δ ^ (φ j - i) := hMu_bound (φ j - i)
      have hden_pos : 0 < h (φ j) :=
        lt_of_lt_of_le (mul_pos hmh_pos (pow_pos hδ_pos (φ j))) hj_j
      have hmul_pow : δ ^ (φ j - i) * δ ^ i = δ ^ (φ j) := by
        rw [← pow_add, Nat.sub_add_cancel (hφ_ge j i)]
      rw [div_le_iff₀ hden_pos]
      calc h (φ j - i) ≤ M_u * δ ^ (φ j - i) := hnum
        _ = M_ratio * (1 / δ) ^ i * (m_h * δ ^ (φ j - i) * δ ^ i) := by
            dsimp only [M_ratio]
            rw [one_div, inv_pow]
            field_simp [hmh_pos.ne', (pow_pos hδ_pos i).ne']
        _ = M_ratio * (1 / δ) ^ i * (m_h * (δ ^ (φ j - i) * δ ^ i)) := by ring
        _ = M_ratio * (1 / δ) ^ i * (m_h * δ ^ (φ j)) := by rw [hmul_pow]
        _ ≤ M_ratio * (1 / δ) ^ i * h (φ j) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hMratio_pos.le (by positivity))
    have hlim_le : D i / (m i * D_0) ≤ M_ratio * (1 / δ) ^ i :=
      le_of_tendsto_of_tendsto (heq_ratio i) tendsto_const_nhds hev_h
    have hmiD0 : 0 < m i * D_0 := mul_pos (hm_pos i) hD0
    have hDi_le : D i ≤ M_ratio * (1 / δ) ^ i * (m i * D_0) :=
      (div_le_iff₀ hmiD0).mp hlim_le
    have hmi_le : m i ≤ C_m * δ ^ i := hm_bound i
    calc D i ≤ M_ratio * (1 / δ) ^ i * (m i * D_0) := hDi_le
      _ ≤ M_ratio * (1 / δ) ^ i * (C_m * δ ^ i * D_0) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hmi_le hD0.le)
            (mul_nonneg hMratio_pos.le (pow_nonneg (by positivity) i))
      _ = M_ratio * D_0 * C_m := by
          rw [one_div, inv_pow]
          field_simp [(pow_pos hδ_pos i).ne']
  exact ⟨M_ratio * D_0 * C_m, by positivity, hD_bound⟩

end HeightExclusions

end DML.CartierCriterion
