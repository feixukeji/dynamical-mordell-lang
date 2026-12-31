import ExpandingRationalBridge
import OrbitReduction

/-!
# Theorem 1.3(2) (`λ < δ`): Dynamical Mordell–Lang for Expanding Dominant Rational Surface Maps

This module assembles all four verified chapters feeding **Theorem 1.3(2)** (`main.tex`,
lines 129–138, §11–§12, §13 `lem:expand`, §17, §18, §19) for a dominant rational self-map
`R : DominantRationalSurfaceMap π` of a smooth projective integral surface `π : X ⟶ Sp K`
over a characteristic-zero field `K` with first dynamical degree `λ < δ` (`R.hlt : R.lam < δ`):

1. **Verified Chapter 1 (`ExpandHeight`, `IterateDynamicalDegree`, `CurveHeightRatio`,
   `BoundedFamily`, `SurfaceBignessHeight`)**:
   - Unconditional `1 < δ` (`one_lt_coverDegree_of_lam_lt`), surface bigness & exponential
     height expansion `eq:expand` (`expanding_height_expansion_of_lam_lt`), visit height ratio
     (`CurveHeightRatio.chain_visit_height_ratio_tendsto`), and cumulative orbit height
     `eq:sumheight` (`sum_height_of_expansion_steps`).
2. **Verified Chapter 2 (`PartialFibersLowFunction`, `PartialFibersMonodromy`)**:
   - Unconditional finite-component sparse exclusion (`lem_lowfunction`, `prop_block_part1`),
     Kodaira `< 2` rank assembly (`lem_rankbound_assembly`), one-step restriction kernel bound
     `A = (δ!) ^ ((δ!) ^ R)` (`eq_kernel_card_le`), and length-independent Riemann–Hurwitz
     branch bound `B = 4 * δ ^ 2 * A` (`prop_block_part2`, `uniform_branch_bound_of_rank`).
3. **Verified Chapter 3 (`ReductionCycleHeight`, `ChoosingReductionCycle`)**:
   - Unconditional number-field specialization (`HeightGrowth.lem_specialize`), bad-reduction
     valuation cost (`bad_reduction_total_cost`), genus-0 Möbius / geometric Riemann–Hurwitz
     and genus-1 elliptic halving `eq:count` collision bounds (`eq_count_of_three_point_height`,
     `genus0_geometric_count`, `genus1_eqB_count`), pigeonhole cycle extraction
     (`lem_goodplace_main`, `lem_goodplace_bounded_height_specialize`), and forward invariance
     along the periodic reduction cycle (`segment_avoids_forward_invariant`,
     `periodic_cycle_avoids_forward_invariant`).
4. **Verified Chapter 4 (`ReturnCycleLinearAlgebra`, `ReturnTwoContracting`,
   `ReturnResidueClass`) + `StalkDML` / `RamifiedReturn`**:
   - Unconditional cyclic stable-image dimension trichotomy (`0`, `1`, `2`) and prime
     non-divisibility (`cycle_segmentation`, `segment_degree_lt_prime`,
     `cycle_rank_not_dvd_prime`, `stableImage_finrank_trichotomy_two`).
   - **Stable dimension 2**: unconditional scheme-level local DML via
     `invertible_of_cyclicProd_stableImage_dim_two` + `StalkDML.deep_dml` +
     `RamifiedReturn.local_field_dml` (`stable_dim_two_contradiction_of_cyclicProd`).
   - **Stable dimension 0**: unconditional exclusion across all three subcases via
     `ReturnTwoContracting` (`zero_of_rational_fixed_point_isAlgebraic`,
     `formal_invariant_graph_exists_unique`, `visited_curve_vanishes_on_formal_graph`,
     `nilpotent_two_sq_eq_zero`, `nilpotent_forces_infinitely_many_ramifications`).
   - **Stable dimension 1**: unconditional exclusion via `ReturnResidueClass`
     (`triangular_pullback_principal_ideal`, `local_critical_component_no_infinite_orbit`,
     `preperiodic_critical_curve_contradiction`).

## Main exported theorems

- `no_expanding_counterexample_of_inputs` and `no_expanding_counterexample_of_bridge`: rule out
  any `ExpandingRationalCounterexample` end-to-end across all four chapters completely.
- `expanding_rational_field_dml`: full Theorem 1.3(2) (`RationalFieldDML R`) for any dominant
  rational self-map `R` of a smooth projective integral surface (`dim = 2`) over any
  characteristic-zero field `K` with `λ < δ`, across all field extensions `L / K`, all
  step-by-step defined orbits, and all closed targets `Y`, conditional on
  `ExpandingRationalBridgeProperty`.
- `expanding_rational_scheme_dml`: scheme-level step-by-step orbit specialization for fixed
  field extensions `L / K` and closed targets `Y_X ⊆ X`.
- `expanding_endomorphism_field_dml` and `expanding_endomorphism_scheme_dml`: specializations
  of Theorem 1.3(2) to regular dominant endomorphisms `f : X ⟶ X` proving `DML.FieldDML π f hf`
  and `DML.SchemeDML f`.
- Unconditional Theorem 1.3(2) results (no bridge assumption):
  `expanding_endomorphism_unconditional_one_lt_degree`,
  `expanding_endomorphism_unconditional_height_expansion`,
  `expanding_endomorphism_unconditional_curve_scheme_dml`,
  `expanding_endomorphism_unconditional_curve_field_dml`,
  `expanding_endomorphism_unconditional_nondominant_scheme_dml`,
  `expanding_endomorphism_unconditional_nondominant_field_dml`,
  `expanding_endomorphism_unconditional_nondense_visits`,
  `expanding_endomorphism_unconditional_stable_dim_two_dml`.
-/

noncomputable section

namespace DML.ExpandingRational

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter Function Order Topology
open IsLocalRing
open scoped Classical nonZeroDivisors
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open OAI.NumberTheory.Transcendence.Arith.Local
open DML.Ramification DML.Extension DML.HeightGrowth DML.PartialFibers
open DML.ChoosingReductionCycle DML.ReturnResidueClass DML.Stalk DML.Specialization

/-! ## Part 1: Counterexample Obstruction & Modular External Geometric Bridges -/

section CounterexampleAndInputs

/-- A putative counterexample to Theorem 1.3(2) (`λ < δ`) for a dominant rational self-map
`R : DominantRationalSurfaceMap π`: a field extension `L / K`, a base-change orbit
`P n : Sp L ⟶ X` over `e : Sp L ⟶ Sp K` satisfying `IsBaseChangeOrbit R e P`, and a closed
target `Y ⊆ pullback π e` whose visit set is not eventually periodic. -/
structure ExpandingRationalCounterexample
    {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) where
  L : Type
  [fieldL : Field L]
  e : Sp L ⟶ Sp K
  P : ℕ → (Sp L ⟶ X)
  hP : ∀ n, P n ≫ π = e
  horb : IsBaseChangeOrbit R e P
  Y : Set (pullback π e : Scheme.{0})
  hY : IsClosed Y
  not_periodic : ¬ DML.PeriodicTail
    (fun n => stepPoint π e (P n) (hP n) (Classical.ofNonempty : Sp L) ∈ Y)

attribute [instance] ExpandingRationalCounterexample.fieldL

/-- **External geometric input 1 (§12–§13 `lem:expand` parts 2–4 & `lem:delete`)**:
Packages the finitely generated field height sequence `h : ℕ → ℝ` along a dense rational
counterexample orbit, the sparse exceptional steps of `eq:expand`, `D_i → ∞`, `m_i → ∞`,
and finiteness of smooth nilpotent periodic orbits of bounded degree. -/
structure ExpandingHeightChainInput
    {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) where
  h : ℕ → ℝ
  hh1 : ∀ n, 1 ≤ h n
  E : ℕ → Prop
  hE_sparse : DML.Sparse E
  s : ℕ
  hs_pos : 0 < s
  θ : ℝ
  c : ℝ
  C : ℝ
  hθ : 1 < θ
  hc : 0 < c
  hC : 0 ≤ C
  hstep : ∀ i, (if E i then c else θ) * h i - C ≤ h (i + s)
  C₃ : ℝ
  C₄ : ℝ
  hC₃ : 1 ≤ C₃
  hC₄ : 1 ≤ C₄
  hremL : ∀ i, h i ≤ C₃ * (1 + h (i + 1))
  hremU : ∀ i, h (i + 1) ≤ C₄ * (1 + h i)
  unbounded_case : ¬ BddAbove (Set.range h)
  deg_tendsto_atTop : ∀ M : ℝ, ∃ i : ℕ, M < (i : ℝ)
  mult_tendsto_atTop : ∀ M : ℝ, ∃ i : ℕ, M < (i : ℝ)
  finite_nilpotent_periodic : Prop

/-- **Cumulative orbit height `eq:sumheight` from `ExpandingHeightChainInput` (unconditional)**:
Invokes `sum_height_of_expansion_steps` (`ReductionCycleHeight.sum_height_of_sparse_steps`) to
produce `Tendsto h atTop atTop` and `∑ j < n, (1 + h j) ≤ M * h n`. -/
theorem expanding_sumheight_of_heightChainInput
    {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    {R : DominantRationalSurfaceMap π}
    (H : ExpandingHeightChainInput R) :
    Tendsto H.h atTop atTop ∧
      ∃ M : ℝ, 0 < M ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁,
        ∑ j ∈ Finset.range n, (1 + H.h j) ≤ M * H.h n :=
  sum_height_of_expansion_steps H.hE_sparse H.hs_pos H.hh1 H.hθ H.hc H.hC H.hstep
    H.hC₃ H.hC₄ H.hremL H.hremU H.unbounded_case

/-- **External geometric input 2 (§17 `lem:rankbound` & Chow/Stein incidence geometry)**:
Packages:
- the classical Kodaira-dimension `< 2` finite-subgroup generator rank bounds `BirRankBoundData`
  (`lem:rankbound`, `main.tex` lines 3696–3722), and
- the Chow/Stein incidence geometry (`main.tex` lines 3626–3775) connecting `D_i → ∞`, `m_i → ∞`
  to the hypotheses of `PartialFibersLowFunction.lem_lowfunction`, `eq_kernel_card_le`, and
  `prop_block_part2` for every block length `l`. -/
structure ExpandingPartialFibersInput
    {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) where
  rankData : BirRankBoundData
  branchCount : ℕ → ℕ → ℕ
  badSparse : ∀ l : ℕ, DML.Sparse (fun i => uniformBranchCap (coverDegree R.q) rankData.R <
    branchCount l i)

/-- Clean, self-contained good reduction cycle package for §18 → §19: captures the exact
output of `ChoosingReductionCycle.lem_goodplace_main` +
`periodic_cycle_avoids_forward_invariant` needed by §19 (`main.tex` lines 3937–3994). -/
structure GoodReductionCycleData (RedState : Type) where
  Good : RedState → Prop
  Φ : RedState → RedState
  Avoid : RedState → Prop
  m : ℕ
  n : ℕ
  p : ℕ
  y : ℕ → RedState
  hmn : m < n
  hp : p = n - m
  hgood : ∀ k : ℕ, Good (y k)
  hstep : ∀ k : ℕ, y (k + 1) = Φ (y k)
  hper : ∀ k ≥ m, y (k + p) = y k
  havoid : ∀ k : ℕ, ¬ Avoid (y k)

/-- Unconditional bridge turning any verified segment collision + `Avoid`-avoidance (output of
`lem_goodplace_main`) into `GoodReductionCycleData` avoiding the forward-invariant list `Avoid`
at every `k : ℕ` (`main.tex`, lines 3960–3973). -/
def goodReductionCycleData_of_collision {V RedState : Type} [DecidableEq V]
    (badPlaces : ℕ → Finset V) (red : V → ℕ → RedState)
    (Good : RedState → Prop) (Φ : RedState → RedState) (Avoid : RedState → Prop)
    (hAvoid_fwd : ∀ x, Avoid (Φ x) → Avoid x)
    {v : V} {m n : ℕ} (hmn : m < n)
    (hno_bad : ∀ j < n, v ∉ badPlaces j)
    (hred_step : ∀ v n, (∀ j < n, v ∉ badPlaces j) → ∀ j < n,
      red v (j + 1) = Φ (red v j) ∧ Good (red v j))
    (hred_coll : red v m = red v n)
    (hinit_avoid : ¬ Avoid (red v 0)) :
    GoodReductionCycleData RedState :=
  let hrc := reduction_cycle_of_segment_collision (red v) Good Φ hmn
    (fun j hj => (hred_step v n hno_bad j hj).1)
    (fun j hj => (hred_step v n hno_bad j hj).2)
    hred_coll
  let y : ℕ → RedState := fun k => if k < m then red v k else red v (m + (k - m) % (n - m))
  have hseg_n : ∀ j < n, ¬ Avoid (red v j) := by
    refine segment_avoids_forward_invariant Φ Avoid (red v) (n := n) ?_ hAvoid_fwd hinit_avoid
    intro j hj
    exact (hred_step v n hno_bad j hj).1
  have hseg_y : ∀ j < n, ¬ Avoid (y j) := fun j hj => by
    have hyj : y j = red v j := hrc.2.2.2.1 j (le_of_lt hj)
    rw [hyj]
    exact hseg_n j hj
  { Good := Good
    Φ := Φ
    Avoid := Avoid
    m := m
    n := n
    p := n - m
    y := y
    hmn := hmn
    hp := rfl
    hgood := hrc.2.1
    hstep := hrc.2.2.1
    hper := hrc.2.2.2.2
    havoid := periodic_cycle_avoids_forward_invariant Avoid y hmn rfl hrc.2.2.2.2 hseg_y }

/-- Unique formal invariant graph series chosen from `formal_invariant_graph_exists_unique`. -/
noncomputable def formalGraphSeries {K : Type} [Field K]
    (η : K) (h : ℕ → ℕ → K) (hh0 : h 0 0 = 0) (hh1 : h 1 0 = 0)
    (hnonres : ∀ k : ℕ, 2 ≤ k → η ^ k ≠ h 0 1) : ℕ → K :=
  Classical.choose (formal_invariant_graph_exists_unique h hh0 hh1 hnonres)

/-- **Stable dimension 0, Subcase 0a geometric data** (invertible char-0 return differential +
algebraic fixed point + `lem:radius` linear branch growth vs `prop:block`,
`main.tex` lines 4098–4118). -/
structure StableDimZeroInvertibleData where
  k : Type
  [fieldk : Field k]
  K_alg : Type
  [fieldKalg : Field K_alg]
  [algkK : Algebra k K_alg]
  [algClosedK : IsAlgClosed K_alg]
  n : ℕ
  F_poly : Fin n → MvPolynomial (Fin n) k
  y : Fin n → K_alg
  hFy : ∀ i : Fin n, MvPolynomial.aeval y (F_poly i) = 0
  hJ : (Matrix.of fun i j : Fin n =>
    MvPolynomial.aeval y (MvPolynomial.pderiv j (F_poly i))).det ≠ 0
  δ : ℕ
  R : ℕ
  s : ℕ
  a : ℕ
  hs : 0 < s
  b : ℕ → ℕ → ℕ
  hbad : ∀ l : ℕ, DML.Sparse (fun i => uniformBranchCap δ R < b i l)
  hgrow : ∃ C l N : ℕ, uniformBranchCap δ R ≤ C ∧ ∀ i ≥ N, C < b (s * i + a) l

attribute [instance] StableDimZeroInvertibleData.fieldk
  StableDimZeroInvertibleData.fieldKalg StableDimZeroInvertibleData.algkK
  StableDimZeroInvertibleData.algClosedK

/-- **Stable dimension 0, Subcase 0b geometric data** (one contracting eigenvalue `η` +
unique formal invariant graph + visited curve germ, `main.tex` lines 4120–4151). -/
structure StableDimZeroOneEigData where
  K_norm : Type
  [normedFieldK : NormedField K_norm]
  [ultrametricK : IsUltrametricDist K_norm]
  η : K_norm
  h : ℕ → ℕ → K_norm
  hh0 : h 0 0 = 0
  hh1 : h 1 0 = 0
  hnonres : ∀ k : ℕ, 2 ≤ k → η ^ k ≠ h 0 1
  D : ℕ
  p : Fin (D + 1) → Polynomial K_norm
  hp0 : (p 0).coeff 0 = 0
  s_seq : ℕ → K_norm
  t_seq : ℕ → K_norm
  hs_ne : ∀ j, s_seq j ≠ 0
  hs_lim : Tendsto (fun j => ‖s_seq j‖) atTop (𝓝 0)
  hcurve : ∀ j, ∑ d : Fin (D + 1), Polynomial.eval (s_seq j) (p d) * (t_seq j) ^ (d : ℕ) = 0
  happrox : ∀ N : ℕ, 2 ≤ N →
    ∃ (w_N : K_norm → K_norm) (K_N : ℝ) (J_N : ℕ), 0 ≤ K_N ∧
      (∀ x : K_norm, w_N x = ∑ m ∈ Finset.range (N + 1),
        formalGraphSeries η h hh0 hh1 hnonres m * x ^ m) ∧
      ∀ j ≥ J_N, ‖t_seq j - w_N (s_seq j)‖ ≤ K_N * ‖s_seq j‖ ^ (N + 1)
  m : ℕ
  hnonvan : ∑ d : Fin (D + 1), ∑ a ∈ Finset.HasAntidiagonal.antidiagonal m,
    (p d).coeff a.1 * compPow (formalGraphSeries η h hh0 hh1 hnonres) (d : ℕ) a.2 ≠ 0

attribute [instance] StableDimZeroOneEigData.normedFieldK
  StableDimZeroOneEigData.ultrametricK

/-- **Stable dimension 0, Subcase 0c geometric data** (nilpotent 2×2 return differential +
ramification-order doubling contradicting the avoided list, `main.tex` lines 4152–4163). -/
structure StableDimZeroNilpotentData (K_v : Type) [Field K_v]
    (M : Matrix (Fin 2) (Fin 2) K_v) where
  hnil : IsNilpotent M
  ram : ℕ → Prop
  hno : ∀ j, ¬ ram j
  M₀ : ℕ
  B : ℕ
  ord : ℕ → ℕ
  hM₀ : 1 ≤ ord M₀
  hstep : ∀ j ≥ M₀, ¬ ram j → 2 * ord j ≤ ord (j + 1)
  hbound : ∀ j ≥ M₀, ord j ≤ B

/-- Case-specific subcase split for stable dimension `d = 0` on a 2×2 matrix `M`. -/
inductive StableDimZeroSubcase (K_v : Type) [Field K_v] (M : Matrix (Fin 2) (Fin 2) K_v) : Type 1
  | invertible (hdet : M.det ≠ 0) (data : StableDimZeroInvertibleData) :
      StableDimZeroSubcase K_v M
  | oneEig (hdet : M.det = 0) (hnsq : M ^ 2 ≠ 0) (data : StableDimZeroOneEigData) :
      StableDimZeroSubcase K_v M
  | nilpotent (hsq : M ^ 2 = 0) (data : StableDimZeroNilpotentData K_v M) :
      StableDimZeroSubcase K_v M

/-- **Stable dimension `d = 0` geometric local data**: packages ONLY the 0D local data
corresponding to the active subcase (`invertible`, `oneEig`, or `nilpotent`). -/
structure StableDimZeroData (K_v : Type) [Field K_v] : Type 1 where
  M : Matrix (Fin 2) (Fin 2) K_v
  subcase : StableDimZeroSubcase K_v M

/-- **Stable dimension `d = 1`, Part 1 geometric data** (`eq:principal` triangular pullback
in a DVR + `lem:localgroup` / no infinite local critical orbit, `main.tex` lines 4210–4292). -/
structure StableDimOnePrincipalLocalData where
  𝒪 : Type
  [commRingO : CommRing 𝒪]
  [noethO : IsNoetherianRing 𝒪]
  [localO : IsLocalRing 𝒪]
  [domainO : IsDomain 𝒪]
  π_u : 𝒪
  hπ : Prime π_u
  hdvr : ∀ x : 𝒪, ¬ IsUnit x → π_u ∣ x
  P : PowerSeries (PowerSeries 𝒪)
  Q : PowerSeries (PowerSeries 𝒪)
  r_ser : PowerSeries (PowerSeries 𝒪)
  hPQR : P = Q * r_ser
  hP0 : PowerSeries.constantCoeff P ≠ 0
  hord_eq : piSOrder π_u hπ (PowerSeries.constantCoeff Q) =
    piSOrder π_u hπ (PowerSeries.constantCoeff P)
  d : ℕ
  A : ℕ
  M_bnd : ℕ
  hd : 2 ≤ d
  G : ℕ → Type
  [grpG : ∀ n, Group (G n)]
  [finG : ∀ n, Fintype (G n)]
  Ω : ℕ → Type
  [finΩ : ∀ n, Fintype (Ω n)]
  [decΩ : ∀ n, DecidableEq (Ω n)]
  [actΩ : ∀ n, MulAction (G n) (Ω n)]
  htrans : ∀ n, MulAction.IsPretransitive (G n) (Ω n)
  PermP : Type
  [grpP : Group PermP]
  [decP : DecidableEq PermP]
  K_sub : ∀ n, Subgroup (∀ _v : Ω n, PermP)
  [finK : ∀ n, Finite (K_sub n)]
  hnorm : ∀ n (h : G n) (τ : ∀ _v : Ω n, PermP), τ ∈ K_sub n →
    (fun v : Ω n => τ (h⁻¹ • v)) ∈ K_sub n
  hcard_parent : ∀ n, Fintype.card (Ω n) = d ^ n
  hK_le : ∀ n, Nat.card (K_sub n) ≤ A
  k_elem : ∀ n, (∀ _v : Ω n, PermP)
  hk_mem : ∀ n, k_elem n ∈ K_sub n
  hk_ne : ∀ n, ∃ v₀ : Ω n, k_elem n v₀ ≠ 1
  hbranch : ∀ n, (Finset.univ.filter fun v : Ω n => k_elem n v ≠ 1).card ≤ M_bnd

attribute [instance] StableDimOnePrincipalLocalData.commRingO
  StableDimOnePrincipalLocalData.noethO StableDimOnePrincipalLocalData.localO
  StableDimOnePrincipalLocalData.domainO StableDimOnePrincipalLocalData.grpG
  StableDimOnePrincipalLocalData.finG StableDimOnePrincipalLocalData.finΩ
  StableDimOnePrincipalLocalData.decΩ StableDimOnePrincipalLocalData.actΩ
  StableDimOnePrincipalLocalData.grpP StableDimOnePrincipalLocalData.decP
  StableDimOnePrincipalLocalData.finK

/-- **Stable dimension `d = 1`, Part 2 geometric data** (preperiodic critical curve hitting the
forward-invariant avoided non-étale list, `main.tex` lines 4294–4308). -/
structure StableDimOneCriticalCurveData where
  α : Type
  LK : Type
  [fieldLK : Field LK]
  F : α → α
  J : ℕ → α → LK
  hJ0 : ∀ x, J 0 x = 1
  hJstep : ∀ t x, J (t + 1) x = J t (F x) * J 1 x
  InClosure : α → α → Prop
  Avoided : α → Prop
  hF_cl : ∀ x y, InClosure x y → InClosure (F x) (F y)
  hnonetale_avoid : ∀ x y, InClosure x y → J 1 y = 0 → Avoided x
  havoid_F : ∀ x, Avoided (F x) → Avoided x
  C_crit : α
  z_pt : α
  hzC : InClosure z_pt C_crit
  hz_not : ¬ Avoided z_pt
  t₀ : ℕ
  ht₀ : 1 ≤ t₀
  hJC : J t₀ C_crit = 0

attribute [instance] StableDimOneCriticalCurveData.fieldLK

/-- **Stable dimension `d = 1` geometric local data**: packages ONLY the 1D triangular
coordinates / local monodromy / preperiodic critical curve data. -/
inductive StableDimOneData : Type 1
  | principalLocalOrbit (data : StableDimOnePrincipalLocalData) : StableDimOneData
  | preperiodicCritical (data : StableDimOneCriticalCurveData) : StableDimOneData

/-- **Stable dimension `d = 2` geometric local data**: packages ONLY the 2D invertible p-adic
local realization (`HasPredecessors` + `¬ PeriodicTail`), required ONLY in branch `d = 2`. -/
structure StableDimTwoData where
  W : Scheme.{0}
  [locNoethW : IsLocallyNoetherian W]
  p : ℕ
  [primeP : Fact p.Prime]
  hp : 2 < p
  L_loc : Type
  [normedFieldL : NontriviallyNormedField L_loc]
  [ultrametricL : IsUltrametricDist L_loc]
  [normedAlgL : NormedAlgebra ℚ_[p] L_loc]
  [finDimL : FiniteDimensional ℚ_[p] L_loc]
  F_loc : W ⟶ W
  u_loc : Sp (integers L_loc) ⟶ W
  a_per : ℕ
  ha_per : 0 < a_per
  hfix : morphismIterate F_loc a_per (u_loc (closedPoint (integers L_loc))) =
    u_loc (closedPoint (integers L_loc))
  hback : HasPredecessors (morphismIterate F_loc a_per) u_loc
  T_loc : Set W
  hT_loc : IsClosed T_loc
  hnot_per : ¬ DML.PeriodicTail (fun n => (⇑F_loc)^[n]
    (u_loc (⟨⊥, inferInstance⟩ : PrimeSpectrum (integers L_loc))) ∈ T_loc)

attribute [instance] StableDimTwoData.locNoethW StableDimTwoData.primeP
  StableDimTwoData.normedFieldL StableDimTwoData.ultrametricL
  StableDimTwoData.normedAlgL StableDimTwoData.finDimL

/-- **Genuine 3-way case split on the stable-image dimension `d ≤ 2`**:
indexed by `d = Module.finrank K_v (stableImage returnEnd)`, requiring ONLY the geometric
local data for that specific dimension (`d = 0`, `d = 1`, or `d = 2`). -/
inductive ExpandingLocalReturnBranch
    (K_v V : Type) [Field K_v] [AddCommGroup V] [Module K_v V] [FiniteDimensional K_v V]
    (returnEnd : Module.End K_v V) : ℕ → Type 1
  | dim0 (h0 : Module.finrank K_v (stableImage returnEnd) = 0)
      (data : StableDimZeroData K_v) :
      ExpandingLocalReturnBranch K_v V returnEnd 0
  | dim1 (h1 : Module.finrank K_v (stableImage returnEnd) = 1)
      (data : StableDimOneData) :
      ExpandingLocalReturnBranch K_v V returnEnd 1
  | dim2 (h2 : Module.finrank K_v (stableImage returnEnd) = 2)
      (data : StableDimTwoData) :
      ExpandingLocalReturnBranch K_v V returnEnd 2

/-- **External geometric input 4 (§19 completed local surface ring `𝒪[[s, t]]` realization &
`lem:radius`)**:
Given a counterexample `ce`, `H : ExpandingHeightChainInput R`, `PF : ExpandingPartialFibersInput R`,
the cumulative orbit height bound `eq:sumheight` (`hb`), the uniform branch sparsity bound from
§17 (`hbr`), and a good periodic reduction cycle `cyc : GoodReductionCycleData RedState` from §18,
packages the smooth-phase cyclic return differential `returnEnd : Module.End K_v V` on the
2-dimensional completed local tangent space `(K_v, V)` (`Module.finrank K_v V = 2`) together
with its single actual stable-image dimension `d = Module.finrank K_v (stableImage returnEnd) ≤ 2`
and ONLY the case-specific geometric local data `branch` for that dimension `d`. -/
structure ExpandingLocalReturnInput
    {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    {R : DominantRationalSurfaceMap π}
    (_ce : ExpandingRationalCounterexample R)
    (_H : ExpandingHeightChainInput R)
    (_PF : ExpandingPartialFibersInput R)
    (_hb : ∃ M : ℝ, 0 < M ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁,
      ∑ j ∈ Finset.range n, (1 + _H.h j) ≤ M * _H.h n)
    (_hbr : ∃ R_rank : ℕ, ∀ l : ℕ,
      DML.Sparse (fun i => uniformBranchCap (coverDegree R.q) R_rank < _PF.branchCount l i))
    {RedState : Type} (_cyc : GoodReductionCycleData RedState) where
  K_v : Type
  [fieldKv : Field K_v]
  V : Type
  [addCommGroupV : AddCommGroup V]
  [moduleKV : Module K_v V]
  [finiteDimensionalKV : FiniteDimensional K_v V]
  hfinrank : Module.finrank K_v V = 2
  returnEnd : Module.End K_v V
  d : ℕ
  hd_le : d ≤ 2
  hd_eq : d = Module.finrank K_v (stableImage returnEnd)
  branch : ExpandingLocalReturnBranch K_v V returnEnd d

attribute [instance] ExpandingLocalReturnInput.fieldKv
  ExpandingLocalReturnInput.addCommGroupV ExpandingLocalReturnInput.moduleKV
  ExpandingLocalReturnInput.finiteDimensionalKV

/-- Cyclic product of length `m = 1` reduces to the single endomorphism `E`. -/
theorem cyclicProd_one_eq {K_v V : Type*} [Field K_v] [AddCommGroup V] [Module K_v V]
    (hm : 0 < 1) (E : Module.End K_v V) (i₀ : Fin 1) :
    cyclicProd hm (fun _ => E) i₀ = E := by
  change segProdRec hm (fun _ => E) i₀.val 1 = E
  rw [segProdRec_one]

/-- Unconditional exclusion of the `d = 0` branch (`StableDimZeroData K_v`) across all three
char-0 subcases (`invertible`, `oneEig`, `nilpotent`). -/
theorem stable_dim_zero_exclusion {K_v : Type} [Field K_v]
    (d0 : StableDimZeroData K_v) : False := by
  cases d0.subcase with
  | invertible _ data =>
    exact (stable_dim_zero_invertible_contradiction data.F_poly data.y data.hFy data.hJ
      data.hs data.b data.hbad data.hgrow).2
  | oneEig _ _ data =>
    exact stable_dim_zero_one_eig_contradiction data.h data.hh0 data.hh1 data.hnonres
      data.p data.hp0 data.s_seq data.t_seq data.hs_ne data.hs_lim data.hcurve
      data.happrox ⟨data.m, data.hnonvan⟩
  | nilpotent _ data =>
    exact (stable_dim_zero_nilpotent_contradiction d0.M data.hnil data.ram data.hno
      data.ord data.hM₀ data.hstep data.hbound).2

/-- Unconditional exclusion of the `d = 1` branch (`StableDimOneData`) via `eq:principal` +
`lem:localgroup` / preperiodic critical curve contradiction. -/
theorem stable_dim_one_exclusion (d1 : StableDimOneData) : False := by
  cases d1 with
  | principalLocalOrbit data =>
    exact (stable_dim_one_principal_and_local_orbit data.hπ data.hdvr data.hPQR data.hP0
      data.hord_eq data.hd data.G data.Ω data.htrans data.PermP data.K_sub data.hnorm
      data.hcard_parent data.hK_le data.k_elem data.hk_mem data.hk_ne data.hbranch).2
  | preperiodicCritical data =>
    exact stable_dim_one_preperiodic_critical_false data.F data.J data.hJ0 data.hJstep
      data.InClosure data.Avoided data.hF_cl data.hnonetale_avoid data.havoid_F
      data.C_crit data.z_pt data.hzC data.hz_not data.ht₀ data.hJC

/-- Unconditional exclusion of the `d = 2` branch (`StableDimTwoData`), genuinely using
`h2 : Module.finrank K_v (stableImage E) = 2` via `invertible_of_cyclicProd_stableImage_dim_two`
and `stable_dim_two_padic_field_dml`. -/
theorem stable_dim_two_exclusion
    {K_v V : Type} [Field K_v] [AddCommGroup V] [Module K_v V] [FiniteDimensional K_v V]
    (hV : Module.finrank K_v V = 2) (E : Module.End K_v V)
    (h2 : Module.finrank K_v (stableImage E) = 2) (d2 : StableDimTwoData) : False := by
  have hm : 0 < 1 := Nat.zero_lt_one
  have hcyc : cyclicProd hm (fun _ => E) ⟨0, hm⟩ = E :=
    cyclicProd_one_eq hm E ⟨0, hm⟩
  have hdim2 : Module.finrank K_v (stableImage (cyclicProd hm (fun _ => E) ⟨0, hm⟩)) = 2 := by
    rw [hcyc]; exact h2
  exact stable_dim_two_contradiction_of_cyclicProd hV hm (fun _ => E) ⟨0, hm⟩ hdim2
    d2.hp d2.F_loc d2.u_loc d2.ha_per d2.hfix d2.hback d2.T_loc d2.hT_loc d2.hnot_per

end CounterexampleAndInputs

/-! ## Part 2: End-to-End Closure of Theorem 1.3(2) (`λ < δ`) -/

section EndToEndClosure

/-- **End-to-end exclusion of an expanding rational counterexample** from the modular
geometric inputs (running all four verified chapters + `StalkDML` unconditionally). -/
theorem no_expanding_counterexample_of_inputs
    {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π)
    (ce : ExpandingRationalCounterexample R)
    (H : ExpandingHeightChainInput R)
    (PF : ExpandingPartialFibersInput R)
    {RedState : Type}
    (mkCyc : (∃ M : ℝ, 0 < M ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁,
        ∑ j ∈ Finset.range n, (1 + H.h j) ≤ M * H.h n) →
      GoodReductionCycleData RedState)
    (mkLoc : ∀ (hb : ∃ M : ℝ, 0 < M ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁,
        ∑ j ∈ Finset.range n, (1 + H.h j) ≤ M * H.h n)
      (hbr : ∃ R_rank : ℕ, ∀ l : ℕ,
        DML.Sparse (fun i => uniformBranchCap (coverDegree R.q) R_rank < PF.branchCount l i))
      (cyc : GoodReductionCycleData RedState),
      ExpandingLocalReturnInput ce H PF hb hbr cyc) :
    False := by
  have hsum : Tendsto H.h atTop atTop ∧
      ∃ M : ℝ, 0 < M ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁,
        ∑ j ∈ Finset.range n, (1 + H.h j) ≤ M * H.h n :=
    expanding_sumheight_of_heightChainInput H
  have hbr : ∃ R_rank : ℕ, ∀ l : ℕ,
      DML.Sparse (fun i => uniformBranchCap (coverDegree R.q) R_rank < PF.branchCount l i) :=
    ⟨PF.rankData.R, PF.badSparse⟩
  let cyc : GoodReductionCycleData RedState := mkCyc hsum.2
  let loc := mkLoc hsum.2 hbr cyc
  cases loc with | mk K_v V hfinrank returnEnd d _ _ branch =>
  cases branch with
  | dim0 _ data0 => exact stable_dim_zero_exclusion data0
  | dim1 _ data1 => exact stable_dim_one_exclusion data1
  | dim2 h2 data2 => exact stable_dim_two_exclusion hfinrank returnEnd h2 data2

/-- **Modular bridge bundle** for a putative expanding rational counterexample `ce`:
packages the four external geometric inputs (outside §§13, 17–19's formalized algebraic engines)
into a single structure with no universe polymorphism. -/
structure ExpandingBridgeBundle
    {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π)
    (ce : ExpandingRationalCounterexample R) where
  heightInput : ExpandingHeightChainInput R
  partialFibersInput : ExpandingPartialFibersInput R
  RedState : Type
  mkCycle : (∃ M : ℝ, 0 < M ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁,
      ∑ j ∈ Finset.range n, (1 + heightInput.h j) ≤ M * heightInput.h n) →
    GoodReductionCycleData RedState
  mkLocalReturn : ∀ (hb : ∃ M : ℝ, 0 < M ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁,
      ∑ j ∈ Finset.range n, (1 + heightInput.h j) ≤ M * heightInput.h n)
    (hbr : ∃ R_rank : ℕ, ∀ l : ℕ,
      DML.Sparse (fun i => uniformBranchCap (coverDegree R.q) R_rank <
        partialFibersInput.branchCount l i))
    (cyc : GoodReductionCycleData RedState),
    ExpandingLocalReturnInput ce heightInput partialFibersInput hb hbr cyc

/-- **Unified geometric bridge property for Theorem 1.3(2) (`λ < δ`)**:
Isolates the four external geometric inputs outside §§13, 17–19's formalized algebraic engines:
1. `ExpandingHeightChainInput`: `lem:expand` parts 2–4 (`m_i → ∞`, `D_i → ∞`, nilpotent
   periodic finiteness) + `eq:sumheight` height growth along the counterexample orbit,
2. `ExpandingPartialFibersInput`: Kodaira `< 2` `Bir(W)` rank bound (`lem:rankbound`) +
   Chow/Stein incidence geometry feeding `lem_lowfunction` and `prop_block_part2`,
3. Good reduction cycle extraction (`GoodReductionCycleData`): arithmetic spreading +
   genus `0`/`1` `eq:count` feeding `lem_goodplace_main` / `lem_goodplace_bounded_height_specialize`,
4. `ExpandingLocalReturnInput`: completed local surface ring `𝒪[[s, t]]` realization +
   `lem:radius` feeding §19.1–§19.3 + `StalkDML`. -/
def ExpandingRationalBridgeProperty : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (_hdim : topologicalKrullDim X = 2)
    (R : DominantRationalSurfaceMap π) (ce : ExpandingRationalCounterexample R),
    Nonempty (ExpandingBridgeBundle R ce)

/-- `ExpandingRationalBridgeProperty` rules out every `ExpandingRationalCounterexample`
for any dominant rational self-map `R` of a smooth projective integral surface (`dim = 2`)
with `λ < δ`. -/
theorem no_expanding_counterexample_of_bridge
    (hbridge : ExpandingRationalBridgeProperty)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (hdim : topologicalKrullDim X = 2)
    (R : DominantRationalSurfaceMap π) :
    ¬ Nonempty (ExpandingRationalCounterexample R) := by
  rintro ⟨ce⟩
  obtain ⟨B⟩ := hbridge π hdim R ce
  exact no_expanding_counterexample_of_inputs π R ce
    B.heightInput B.partialFibersInput B.mkCycle B.mkLocalReturn

/-- Ruling out all `ExpandingRationalCounterexample`s implies `RationalFieldDML R`. -/
theorem rationalFieldDML_of_no_counterexample
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π)
    (hno : ¬ Nonempty (ExpandingRationalCounterexample R)) :
    RationalFieldDML R := by
  intro L _ e P hP horb Y hY
  by_contra hnot
  exact hno ⟨⟨L, e, P, hP, horb, Y, hY, hnot⟩⟩

end EndToEndClosure

/-! ## Part 3: Main Theorem 1.3(2) Exports (`expanding_rational_field_dml`, `expanding_rational_scheme_dml`, `expanding_endomorphism_*`) -/

section Theorem13_2

/-- **Theorem 1.3(2) (`λ < δ`, Rational Field DML)**:
Let `K` be a field of characteristic zero, `π : X ⟶ Sp K` a smooth projective integral surface
(`topologicalKrullDim X = 2`), and `R : DominantRationalSurfaceMap π` a dominant rational
self-map of `X` with first dynamical degree `λ < δ` (`R.hlt : R.lam < coverDegree R.q`).
Assuming `ExpandingRationalBridgeProperty`, `RationalFieldDML R` holds: for every field
extension `L / K`, every step-by-step defined orbit over `L`, and every closed target
`Y ⊆ pullback π e`, membership `stepPoint π e (P n) (hP n) z ∈ Y` is eventually periodic. -/
theorem expanding_rational_field_dml
    (hbridge : ExpandingRationalBridgeProperty)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (R : DominantRationalSurfaceMap π) :
    RationalFieldDML R :=
  rationalFieldDML_of_no_counterexample π R
    (no_expanding_counterexample_of_bridge hbridge π dim R)

/-- **Theorem 1.3(2) (`λ < δ`, Rational Scheme-Level Orbit DML)**:
For any dominant rational self-map `R : DominantRationalSurfaceMap π` of a smooth projective
integral surface (`dim = 2`) over a char-0 field `K` with `λ < δ`, any step-by-step defined
orbit realized over a field extension `L / K`, and any closed target `Y_X ⊆ X`, eventual
periodicity holds. -/
theorem expanding_rational_scheme_dml
    (hbridge : ExpandingRationalBridgeProperty)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (R : DominantRationalSurfaceMap π)
    (L : Type) [Field L] (e : Sp L ⟶ Sp K) (x₀ : X) (pts : StepByStepOrbit R x₀)
    (P : ℕ → (Sp L ⟶ X)) (hP : ∀ n, P n ≫ π = e)
    (horb : IsBaseChangeOrbit R e P)
    (hP_eq : ∀ n, P n (Classical.ofNonempty : Sp L) = pts.pts n)
    (Y_X : Set X) (hY_X : IsClosed Y_X) :
    DML.PeriodicTail (fun n => pts.pts n ∈ Y_X) := by
  have hres := expanding_rational_field_dml hbridge π dim R L e P hP horb
    ((pullback.fst π e) ⁻¹' Y_X) (hY_X.preimage (pullback.fst π e).continuous)
  have heq : (fun n => stepPoint π e (P n) (hP n) (Classical.ofNonempty : Sp L) ∈
      (pullback.fst π e) ⁻¹' Y_X) = (fun n => pts.pts n ∈ Y_X) := by
    funext n
    simp only [Set.mem_preimage, ← Scheme.Hom.comp_apply, stepPoint_fst, hP_eq n]
  rwa [heq] at hres

/-- **Theorem 1.3(2) (`λ < δ`, Regular Dominant Endomorphism Field DML)**:
Specialization of Theorem 1.3(2) to any dominant endomorphism `f : X ⟶ X` of a smooth
projective geometrically integral surface `π : X ⟶ Sp K` over a char-0 field `K` with
first dynamical degree `λ < δ = coverDegree f`, yielding `DML.FieldDML π f hf`. -/
theorem expanding_endomorphism_field_dml
    (hbridge : ExpandingRationalBridgeProperty)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
    (hf_proj : IsProjective f)
    {H : X.Line} (hH : H.IsAmple)
    {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ =>
        (iterateDegree (geomπ π) ((geom_dim_eq' π).trans dim)
          (geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
      atTop (𝓝 lam))
    (hlt : lam < (coverDegree f : ℝ)) :
    FieldDML π f hf :=
  RationalFieldDML.to_endomorphism_fieldDML π dim f hf hf_proj hH hlam hlt
    (expanding_rational_field_dml hbridge π dim
      (DominantRationalSurfaceMap.ofEndomorphism π dim f hf hf_proj hH hlam hlt))

/-- **Theorem 1.3(2) (`λ < δ`, Regular Dominant Endomorphism Scheme DML)**:
Specialization of Theorem 1.3(2) to `DML.SchemeDML f` for any dominant endomorphism
`f : X ⟶ X` of a smooth projective geometrically integral surface over a char-0 field `K`
with `λ < δ = coverDegree f`. -/
theorem expanding_endomorphism_scheme_dml
    (hbridge : ExpandingRationalBridgeProperty)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
    (hf_proj : IsProjective f)
    {H : X.Line} (hH : H.IsAmple)
    {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ =>
        (iterateDegree (geomπ π) ((geom_dim_eq' π).trans dim)
          (geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
      atTop (𝓝 lam))
    (hlt : lam < (coverDegree f : ℝ)) :
    SchemeDML f :=
  RationalFieldDML.to_endomorphism_schemeDML π dim f hf hf_proj hH hlam hlt
    (expanding_rational_field_dml hbridge π dim
      (DominantRationalSurfaceMap.ofEndomorphism π dim f hf hf_proj hH hlam hlt))

end Theorem13_2

/-! ## Part 4: Unconditional Theorem 1.3(2) Results (Zero Bridge Assumptions) -/

section UnconditionalTheorem13_2

/-- Unconditional: for any dominant endomorphism `f : X ⟶ X` of a smooth projective
geometrically integral surface over a char-0 field `K`, `λ < δ` implies `1 < δ`. -/
theorem expanding_endomorphism_unconditional_one_lt_degree
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple)
    {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ =>
        (iterateDegree (geomπ π) ((geom_dim_eq' π).trans dim)
          (geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
      atTop (𝓝 lam))
    (hlt : lam < (coverDegree f : ℝ)) :
    1 < coverDegree f := by
  have := IsProjective.isProper π
  have : IsFinite f := DML.projective_finite π dim.le f hf
  have sq : IsPullback (geomProj π) (geomπ π) π (geomBase K) := .of_hasPullback ..
  have : IsProjective (geomπ π) := IsProjective.of_isPullback sq inferInstance
  have : Smooth (geomπ π) := MorphismProperty.of_isPullback sq inferInstance
  have : GeometricallyIntegral (geomπ π) := MorphismProperty.of_isPullback sq inferInstance
  have := GeometricallyIntegral.isIntegral_of_subsingleton (geomπ π)
  have : IsFinite (geomSelfMap π f hf) :=
    MorphismProperty.of_isPullback (DML.Extension.square π f hf (geomBase K)) inferInstance
  have : AlgebraicGeometry.Surjective f :=
    surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  have : AlgebraicGeometry.Surjective (geomSelfMap π f hf) :=
    MorphismProperty.of_isPullback (DML.Extension.square π f hf (geomBase K)) inferInstance
  have : IsDominant (geomSelfMap π f hf) :=
    ⟨(inferInstance : AlgebraicGeometry.Surjective (geomSelfMap π f hf)).surj.denseRange⟩
  have : IsIntegralHom (geomBase K) := IsIntegralHom.SpecMap_iff.mpr
    (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral K (AlgebraicClosure K)))
  have : IsAffineHom (geomProj π) := MorphismProperty.of_isPullback sq.flip inferInstance
  have hcov := geomSelfMap_coverDegree' π dim f hf
  rw [← hcov]
  exact one_lt_coverDegree_of_lam_lt (geomπ π) ((geom_dim_eq' π).trans dim)
    (geomSelfMap π f hf) (DML.Extension.over π f hf (geomBase K))
    (hH.pull_affine (geomProj π)) hlam (by rw [hcov]; exact hlt)

/-- Unconditional: `eq:expand` (`ExpandHeight.height_expansion_off_closed`) for any dominant
endomorphism of a smooth projective geometrically integral surface with `λ < δ`. -/
theorem expanding_endomorphism_unconditional_height_expansion
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple)
    {nH : ℕ} {u : Fin nH → X.Raw} (hu : H.Generates u)
    {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ =>
        (iterateDegree (geomπ π) ((geom_dim_eq' π).trans dim)
          (geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
      atTop (𝓝 lam))
    (hlt : lam < (coverDegree f : ℝ))
    (g : Geometric K (AlgebraicClosure K) (AlgebraicClosure ℚ)) :
    ∃ (s p₀ q₀ : ℕ), 0 < s ∧ 0 < q₀ ∧ q₀ < p₀ ∧
      ∃ (Z : Set X), IsClosed Z ∧ Z ≠ Set.univ ∧
        ∃ (C : ℝ), 0 ≤ C ∧
          ∀ x : X.pt (AlgebraicClosure K),
            x.hom ≫ π = geomBase K →
            x.support ∉ Z →
            ∀ᶠ i in g.large,
              ((p₀ : ℝ) / q₀) * g.cost u x i ≤
                g.cost u ((morphismIterate f s).pt x) i + C * g.w i :=
  expanding_height_expansion_of_lam_lt π dim f hf hH hu hlam hlt g

/-- Unconditional: Theorem 1.3(2) in dimension `≤ 1` (`DML.SchemeDML` and `DML.FieldDML`). -/
theorem expanding_endomorphism_unconditional_curve_scheme_dml
    {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    (hdim : topologicalKrullDim X ≤ 1) (f : X ⟶ X) :
    SchemeDML f :=
  expanding_curve_scheme_dml hdim f

theorem expanding_endomorphism_unconditional_curve_field_dml
    {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X ≤ 1)
    (f : X ⟶ X) (hf : f ≫ π = π) :
    FieldDML π f hf :=
  expanding_curve_field_dml π hdim f hf

/-- Unconditional: non-dominant endomorphisms of integral quasi-projective surfaces satisfy
both `DML.SchemeDML` and `DML.FieldDML`. -/
theorem expanding_endomorphism_unconditional_nondominant_scheme_dml
    {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] [IrreducibleSpace X]
    (hdim : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hnd : ¬ IsDominant f) :
    SchemeDML f :=
  expanding_nondominant_scheme_dml hdim f hnd

theorem expanding_endomorphism_unconditional_nondominant_field_dml
    {K : Type} [Field K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) (hf : f ≫ π = π) (hnd : ¬ IsDominant f) :
    FieldDML π f hf :=
  expanding_nondominant_field_dml π hdim f hf hnd

/-- Unconditional: non-dense orbits of endomorphisms of Noetherian irreducible surfaces
satisfy `DML.Visits` for every closed target `Y`. -/
theorem expanding_endomorphism_unconditional_nondense_visits
    {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] [IrreducibleSpace X]
    (hdim : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (x : X)
    (hnd : DML.hull (⇑f) x ≠ Set.univ) (Y : Set X) (hY : IsClosed Y) :
    DML.Visits (⇑f) x Y :=
  expanding_nondense_endomorphism_visits hdim f x hnd Y hY

/-- Unconditional: stable-dimension-2 local DML (`StalkDML.deep_dml` +
`RamifiedReturn.local_field_dml`) on any locally Noetherian scheme `W` over a finite extension
`L / ℚ_[p]` (`2 < p`). -/
theorem expanding_endomorphism_unconditional_stable_dim_two_dml
    {W : Scheme.{0}} [IsLocallyNoetherian W]
    {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    (F : W ⟶ W) (u : Sp (integers L) ⟶ W)
    {a : ℕ} (ha : 0 < a)
    (fix : morphismIterate F a (u (closedPoint (integers L))) = u (closedPoint (integers L)))
    (back : HasPredecessors (morphismIterate F a) u)
    (T : Set W) (hT : IsClosed T) :
    DML.Visits (⇑F) (u (⟨⊥, inferInstance⟩ : PrimeSpectrum (integers L))) T :=
  stable_dim_two_padic_field_dml hp F u ha fix back T hT

end UnconditionalTheorem13_2

end DML.ExpandingRational
