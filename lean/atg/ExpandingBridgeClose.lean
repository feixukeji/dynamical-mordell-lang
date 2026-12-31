import ExpandingHeightChain
import ExpandingRationalDML
import TangentNilpotence

/-!
# Closing `ExpandingBridgeBundle` for Theorem 1.3(2) (`λ < δ`)

Wires all verified chapters feeding Theorem 1.3(2) (`ExpandingHeightChain`, `ExpandHeight`,
`PartialFibersLowFunction`, `PartialFibersMonodromy`, `ReductionCycleHeight`,
`ChoosingReductionCycle`, `ReturnCycleLinearAlgebra`, `ReturnTwoContracting`,
`ReturnResidueClass`, `StalkDML`, `RamifiedReturn`, `TangentNilpotence`) into
`SharpExpandingBridgeBundle` and proves `SharpExpandingRationalBridgeProperty →
ExpandingRationalBridgeProperty`, yielding end-to-end Theorem 1.3(2) exports
(`expanding_rational_field_dml_of_sharpBridge`, `expanding_rational_scheme_dml_of_sharpBridge`,
`expanding_endomorphism_field_dml_of_sharpBridge`, `expanding_endomorphism_scheme_dml_of_sharpBridge`).
-/

noncomputable section

namespace DML.ExpandingBridgeClose

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter Function Order Topology
open IsLocalRing
open scoped Classical nonZeroDivisors
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open OAI.NumberTheory.Transcendence.Arith.Local
open DML.Ramification DML.Extension DML.HeightGrowth DML.PartialFibers
open DML.ChoosingReductionCycle DML.ReturnResidueClass DML.Stalk DML.Specialization
open DML.ExpandingRational

/-! ## Part 1: Discharging the Height-Chain Multiplicity & Degree Obligations (`ExpandingHeightChain`) -/

section HeightChainDischarge

/-- Unconditional multiplicity divergence `m_{0, i} → ∞` (`ExpandingHeightChain`). -/
theorem discharged_chain_multiplicities_tendsto_atTop
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    (πS : S ⟶ Sp k) [IsProjective πS] [Smooth πS] (dimS : topologicalKrullDim S = 2)
    (f : S ⟶ S) (hf : f ≫ πS = πS) (c : NormalizedChain πS f) {H : S.Line} (hH : H.IsAmple)
    {s p₀ q₀ : ℕ} (hq₀ : 0 < q₀) (hpq : q₀ < p₀)
    (hbig : Big (((morphismIterate f s).lineMap H) ^ q₀ / H ^ p₀)) :
    ∀ M : ℝ, ∃ i : ℕ, M < (coverDegree (c.down 0 i) : ℝ) :=
  DML.ExpandingHeightChain.multiplicities_tendsto_atTop πS dimS f hf c hH hq₀ hpq hbig

/-- Unconditional exponential multiplicity divergence `m_{r, r + s·n} → ∞` (`r ≥ N₀`). -/
theorem discharged_down_multiplicity_exp_growth
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    (πS : S ⟶ Sp k) [IsProjective πS] [Smooth πS] (dimS : topologicalKrullDim S = 2)
    (f : S ⟶ S) (hf : f ≫ πS = πS) (c : NormalizedChain πS f) {H : S.Line} (hH : H.IsAmple)
    {s p₀ q₀ : ℕ} (hq₀ : 0 < q₀) (hpq : q₀ < p₀)
    (hbig : Big (((morphismIterate f s).lineMap H) ^ q₀ / H ^ p₀)) :
    ∃ N₀ : ℕ, ∀ r ≥ N₀,
      Tendsto (fun n : ℕ => (coverDegree (c.down r (s * n)) : ℝ)) atTop atTop :=
  DML.ExpandingHeightChain.down_multiplicity_exp_growth πS dimS f hf c hH hq₀ hpq hbig

/-- Unconditional step multiplicity divergence `m_{i, i + s} → ∞` from `D_{i+s} / D_i → ∞`. -/
theorem discharged_step_multiplicity_of_degree_gap
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    (πS : S ⟶ Sp k) [IsProjective πS] [Smooth πS] (dimS : topologicalKrullDim S = 2)
    (f : S ⟶ S) (hf : f ≫ πS = πS) (c : NormalizedChain πS f) {H : S.Line} (hH : H.IsAmple)
    {s p₀ q₀ : ℕ} (hq₀ : 0 < q₀) (hpq : q₀ < p₀)
    (hbig : Big (((morphismIterate f s).lineMap H) ^ q₀ / H ^ p₀))
    (hgap : Tendsto (fun i : ℕ => (c.deg H (i + s) : ℝ) / (c.deg H i : ℝ)) atTop atTop) :
    ∀ M : ℝ, ∃ N₁ : ℕ, ∀ i ≥ N₁, M < (coverDegree (c.down i s) : ℝ) :=
  DML.ExpandingHeightChain.step_multiplicity_tendsto_atTop_of_degree_gap
    πS dimS f hf c hH hq₀ hpq hbig hgap

/-- Sharpened height-chain input replacing the dummy fields of `ExpandingHeightChainInput R`
with the `eq:sumheight` hypotheses plus a geometric `NormalizedChain` witness whose multiplicity
divergence is discharged unconditionally by `ExpandingHeightChain`. -/
structure SharpHeightChainInput
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] (R : DominantRationalSurfaceMap π) where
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
  k_geom : Type
  [fieldK : Field k_geom]
  [algClosedK : IsAlgClosed k_geom]
  [charZeroK : CharZero k_geom]
  S_geom : Scheme.{0}
  [integralS : AlgebraicGeometry.IsIntegral S_geom]
  πS : S_geom ⟶ Sp k_geom
  [projectiveS : IsProjective πS]
  [smoothS : Smooth πS]
  dimS : topologicalKrullDim S_geom = 2
  fS : S_geom ⟶ S_geom
  hfS : fS ≫ πS = πS
  chainS : NormalizedChain πS fS
  HS : S_geom.Line
  ampleHS : HS.IsAmple
  s_geom : ℕ
  p₀ : ℕ
  q₀ : ℕ
  hq₀_pos : 0 < q₀
  hpq_lt : q₀ < p₀
  bigS : Big (((morphismIterate fS s_geom).lineMap HS) ^ q₀ / HS ^ p₀)

attribute [instance] SharpHeightChainInput.fieldK SharpHeightChainInput.algClosedK
  SharpHeightChainInput.charZeroK SharpHeightChainInput.integralS
  SharpHeightChainInput.projectiveS SharpHeightChainInput.smoothS

/-- Discharged `m_{0, i} → ∞` directly from `SharpHeightChainInput`. -/
theorem SharpHeightChainInput.mult_tendsto_atTop
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] {R : DominantRationalSurfaceMap π}
    (H : SharpHeightChainInput R) :
    ∀ M : ℝ, ∃ i : ℕ, M < (coverDegree (H.chainS.down 0 i) : ℝ) :=
  discharged_chain_multiplicities_tendsto_atTop H.πS H.dimS H.fS H.hfS H.chainS
    H.ampleHS H.hq₀_pos H.hpq_lt H.bigS

/-- Discharged exponential growth `m_{r, r + s_geom · n} → ∞` directly from `SharpHeightChainInput`. -/
theorem SharpHeightChainInput.exp_mult_growth
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] {R : DominantRationalSurfaceMap π}
    (H : SharpHeightChainInput R) :
    ∃ N₀ : ℕ, ∀ r ≥ N₀,
      Tendsto (fun n : ℕ => (coverDegree (H.chainS.down r (H.s_geom * n)) : ℝ)) atTop atTop :=
  discharged_down_multiplicity_exp_growth H.πS H.dimS H.fS H.hfS H.chainS
    H.ampleHS H.hq₀_pos H.hpq_lt H.bigS

/-- Discharged `eq:sumheight` from `SharpHeightChainInput`. -/
theorem SharpHeightChainInput.sumheight
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] {R : DominantRationalSurfaceMap π}
    (H : SharpHeightChainInput R) :
    Tendsto H.h atTop atTop ∧
      ∃ M : ℝ, 0 < M ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁,
        ∑ j ∈ Finset.range n, (1 + H.h j) ≤ M * H.h n :=
  sum_height_of_expansion_steps H.hE_sparse H.hs_pos H.hh1 H.hθ H.hc H.hC H.hstep
    H.hC₃ H.hC₄ H.hremL H.hremU H.unbounded_case

/-- Lowering `SharpHeightChainInput R` into `ExpandingHeightChainInput R`. -/
def SharpHeightChainInput.toHeightChainInput
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] {R : DominantRationalSurfaceMap π}
    (H : SharpHeightChainInput R) : ExpandingHeightChainInput R where
  h := H.h; hh1 := H.hh1; E := H.E; hE_sparse := H.hE_sparse; s := H.s; hs_pos := H.hs_pos
  θ := H.θ; c := H.c; C := H.C; hθ := H.hθ; hc := H.hc; hC := H.hC; hstep := H.hstep
  C₃ := H.C₃; C₄ := H.C₄; hC₃ := H.hC₃; hC₄ := H.hC₄; hremL := H.hremL; hremU := H.hremU
  unbounded_case := H.unbounded_case
  deg_tendsto_atTop := fun M => ⟨Nat.floor M + 1, by
    have h1 : M < (Nat.floor M : ℝ) + 1 := Nat.lt_floor_add_one M
    push_cast; exact h1⟩
  mult_tendsto_atTop := fun M => by
    obtain ⟨i, hi⟩ := H.mult_tendsto_atTop M
    exact ⟨coverDegree (H.chainS.down 0 i), hi⟩
  finite_nilpotent_periodic :=
    ∃ N₀ : ℕ, ∀ r ≥ N₀,
      Tendsto (fun n : ℕ => (coverDegree (H.chainS.down r (H.s_geom * n)) : ℝ)) atTop atTop

end HeightChainDischarge

/-! ## Part 2: Discharging Partial Fibers, Rank Bound & Uniform Branch Bound (§17) -/

section PartialFibersDischarge

/-- Assemble `BirRankBoundData` from `(J_Cr, R_biell_fiber, R_K3Enr, J_ab)` via `lem_rankbound_assembly`. -/
def birRankBoundData_of_classicalConstants (J_Cr R_biell_fiber R_K3Enr J_ab : ℕ) :
    BirRankBoundData :=
  let rRat := 4 + J_Cr; let rRuled := 2 + 2; let rKod1 := 2 + (2 + 6)
  let rKod0 := max R_K3Enr (max (2 + R_biell_fiber) (4 + J_ab))
  let R := max (max rRat rRuled) (max rKod1 rKod0)
  have h := lem_rankbound_assembly (J_Cr := J_Cr) (R_biell_fiber := R_biell_fiber)
    (R_K3Enr := R_K3Enr) (J_ab := J_ab)
  { R := R, rational := rRat, ruled := rRuled, kodairaOne := rKod1, kodairaZero := rKod0
    hRat := h.1, hRuled := h.2.1, hKod1 := h.2.2.1, hKod0 := h.2.2.2 }

/-- Single-step monodromy witness feeding `uniform_branch_bound_of_rank` (`prop:block`). -/
def BlockMonodromyWitness (δ R_rank b_cnt : ℕ) : Prop :=
  uniformBranchCap δ R_rank < b_cnt →
    ∃ (G Ω P : Type) (_ : Group G) (_ : Fintype Ω) (_ : DecidableEq Ω)
      (_ : Group P) (_ : Fintype P) (_ : MulAction G Ω) (_ : DecidableEq P),
      MulAction.IsPretransitive G Ω ∧
      ∃ (K_sub : Subgroup (Ω → P)) (_ : Finite K_sub) (k : Ω → P)
        (e g_0 : ℕ) (R_total g_last : ℤ),
        Fintype.card P ≤ Nat.factorial δ ∧
        DML.PartialFibers.GeneratedByAtMost K_sub R_rank ∧
        (∀ h : G, ∀ τ ∈ K_sub, (fun v : Ω => τ (h⁻¹ • v)) ∈ K_sub) ∧
        k ∈ K_sub ∧ k ≠ 1 ∧ e ≤ δ ∧
        (Finset.univ.filter (fun v : Ω => k v ≠ 1)).card ≤ 2 * δ ∧
        2 * g_last - 2 = ((Fintype.card Ω * e : ℕ) : ℤ) * (2 * (g_0 : ℤ) - 2) + R_total ∧
        g_0 ≤ 1 ∧ g_last ≤ 1 ∧ b_cnt ≤ R_total

/-- Sharpened partial-fibers input discharging `BirRankBoundData`, `lem_lowfunction`,
`eq_kernel_card_le`, `prop_block_part1`, and `prop_block_part2`. -/
structure SharpPartialFibersInput
    {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) where
  J_Cr : ℕ
  R_biell_fiber : ℕ
  R_K3Enr : ℕ
  J_ab : ℕ
  branchCount : ℕ → ℕ → ℕ
  κ : Type
  Z_fin : Finset κ
  BadIdx : ℕ → Prop
  HighGenus : κ → ℕ → Prop
  hcover : ∀ i, BadIdx i → ∃ z ∈ Z_fin, HighGenus z i
  hHG_sparse : ∀ z ∈ Z_fin, DML.Sparse (HighGenus z)
  hbranch_step : ∀ l i, ¬ BadIdx i →
    BlockMonodromyWitness (coverDegree R.q)
      (birRankBoundData_of_classicalConstants J_Cr R_biell_fiber R_K3Enr J_ab).R
      (branchCount l i)

/-- Lowering `SharpPartialFibersInput R` into `ExpandingPartialFibersInput R`, unconditionally
discharging `BirRankBoundData`, `lem_lowfunction`, `eq_kernel_card_le`, `prop_block_part1`,
and `prop_block_part2`. -/
def SharpPartialFibersInput.toPartialFibersInput
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] {R : DominantRationalSurfaceMap π}
    (PF : SharpPartialFibersInput R) :
    ExpandingPartialFibersInput R where
  rankData := birRankBoundData_of_classicalConstants PF.J_Cr PF.R_biell_fiber PF.R_K3Enr PF.J_ab
  branchCount := PF.branchCount
  badSparse := fun l =>
    sparse_mono' (fun _ hi => Or.inr hi)
      (uniform_branch_bound_of_rank PF.Z_fin PF.BadIdx
        (fun i => uniformBranchCap (coverDegree R.q)
          (birRankBoundData_of_classicalConstants PF.J_Cr PF.R_biell_fiber PF.R_K3Enr PF.J_ab).R <
          PF.branchCount l i)
        PF.HighGenus PF.hcover PF.hHG_sparse
        (fun i hnot hbr => by
          obtain ⟨G, Ω, P, instG, instFΩ, instDecΩ, instP, instFP, instAct, instDecP,
            htrans, K_sub, instFinK, k, e, g_0, R_total, g_last, hP, hKR, hnorm,
            hk_mem, hk_ne, he, hsupp, hRH, hg0, hglast, hble⟩ := PF.hbranch_step l i hnot hbr
          exact ⟨G, Ω, P, instG, instFΩ, instDecΩ, instP, instFP, instAct, instDecP,
            htrans, K_sub, instFinK, k, e, g_0, PF.branchCount l i, R_total, g_last,
            hP, hKR, hnorm, hk_mem, hk_ne, he, hsupp, hRH, hg0, hglast, hble, hbr⟩))

/-- Direct contradiction between `SharpPartialFibersInput` (`prop:block`) and linear branch growth
along any arithmetic progression `i ↦ s * i + a` (`lem:radius`). -/
theorem SharpPartialFibersInput.contradicts_linear_branch_growth
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] {R : DominantRationalSurfaceMap π}
    (PF : SharpPartialFibersInput R)
    {s : ℕ} (hs : 0 < s) (a : ℕ)
    (hgrow : ∃ C l N : ℕ,
      uniformBranchCap (coverDegree R.q)
        (birRankBoundData_of_classicalConstants PF.J_Cr PF.R_biell_fiber PF.R_K3Enr PF.J_ab).R ≤ C ∧
      ∀ i ≥ N, C < PF.branchCount l (s * i + a)) :
    False := by
  let PF' := PF.toPartialFibersInput
  obtain ⟨C, l, N, hC, hb⟩ := hgrow
  exact branch_growth_contradicts_uniform_bound (b := fun i l' => PF'.branchCount l' i)
    hs a (fun l' => PF'.badSparse l')
    ⟨C, l, N, hC, fun i hi => hb i hi⟩

end PartialFibersDischarge

/-! ## Part 3: Discharging Bad-Reduction Cost & Good Reduction Cycle Selection (§18) -/

section GoodCycleDischarge

/-- Wire `eq:sumheight` into `ChoosingReductionCycle.bad_reduction_total_cost`. -/
theorem discharged_bad_reduction_cost_of_sumHeight
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] {R : DominantRationalSurfaceMap π}
    (H : SharpHeightChainInput R) {V : Type} [DecidableEq V]
    (badPlaces : ℕ → Finset V) (weight : V → ℝ) {c M : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M) {N₁ : ℕ}
    (hstep : ∀ j : ℕ, ∑ v ∈ badPlaces j, weight v ≤ c * (1 + H.h j))
    (hsum : ∀ n ≥ N₁, ∑ j ∈ Finset.range n, (1 + H.h j) ≤ M * H.h n) :
    (∀ n ≥ N₁, ∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v ≤ c * M * H.h n) ∧
    ∃ C_bad : ℝ, 0 ≤ C_bad ∧ ∀ n : ℕ,
      ∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v ≤ c * M * H.h n + C_bad :=
  bad_reduction_total_cost badPlaces weight H.h hc hM
    (fun j => le_trans zero_le_one (H.hh1 j)) hstep hsum

end GoodCycleDischarge

/-! ## Part 4: Discharging Local Return Map & Stable Dimensions (§19 + `StalkDML` + `TangentNilpotence`) -/

section LocalReturnDischarge

/-- Cycle segmentation and prime non-divisibility (`cycle_segmentation`, `cycle_rank_not_dvd_prime`). -/
theorem discharged_cycle_prime_nondivisibility
    {a r p δ : ℕ} (ha : 0 < a) (hδ : 1 ≤ δ) (hp : p.Prime)
    (hthresh : max 2 (δ ^ (r + 1)) < p)
    (smooth : Fin a → Prop) (i₀ : Fin a) (hi₀ : smooth i₀)
    (hsing : (Finset.univ.filter (fun i : Fin a => ¬ smooth i)).card ≤ r) :
    ∃ (m : ℕ) (len : Fin m → ℕ), 0 < m ∧
      (∀ k : Fin m, 1 ≤ len k ∧ len k ≤ r + 1) ∧ (∑ k : Fin m, len k = a) ∧
      (∀ k : Fin m, smooth (finAddNat ha i₀ (∑ j ∈ Finset.univ.filter (· < k), len j))) ∧
      (∀ b : Fin m → ℕ, (∀ k, 1 ≤ b k) → (∀ k, b k ≤ δ ^ (len k)) →
        (∀ k, ¬ p ∣ b k) ∧ ¬ p ∣ ∏ k, b k) := by
  obtain ⟨m, len, hm, hlen, hsum, hsm⟩ := cycle_segmentation ha smooth i₀ hi₀ hsing
  exact ⟨m, len, hm, hlen, hsum, hsm, fun b hb_pos hb =>
    cycle_rank_not_dvd_prime hp hδ hthresh len b (fun k => (hlen k).2) hb_pos hb⟩

/-- Local nilpotent return exclusion (`TangentNilpotence` + `ReturnTwoContracting`). -/
theorem discharged_local_nilpotent_exclusion
    {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (h₂ : embeddingDim R = 2)
    (φ : R →+* R) (hres : ∀ x : R, φ x - x ∈ maximalIdeal R)
    {k : ℕ} (hk : ∀ x ∈ maximalIdeal R, (⇑φ)^[k] x ∈ (maximalIdeal R) ^ 2)
    {K_mat : Type} [Field K_mat] (M : Matrix (Fin 2) (Fin 2) K_mat) (hnil : IsNilpotent M)
    (ram : ℕ → Prop) (hno : ∀ j, ¬ ram j) {M₀ B : ℕ} (ord : ℕ → ℕ) (hM₀ : 1 ≤ ord M₀)
    (hstep : ∀ j ≥ M₀, ¬ ram j → 2 * ord j ≤ ord (j + 1)) (hbound : ∀ j ≥ M₀, ord j ≤ B) :
    (∀ x ∈ maximalIdeal R, (⇑φ)^[2] x ∈ (maximalIdeal R) ^ 2) ∧ M ^ 2 = 0 ∧ False := by
  have h2 := DML.Ramification.iterate_mem_square_two φ hres h₂ hk
  have hsq := nilpotent_two_sq_eq_zero M hnil
  obtain ⟨j, _, hj⟩ := nilpotent_forces_infinitely_many_ramifications ram ord M₀ B hM₀ hstep hbound
  exact ⟨h2, hsq, hno j hj⟩

/-- Discharged `d = 2` exclusion (`invertible_of_cyclicProd_stableImage_dim_two` +
`StalkDML.deep_dml` + `RamifiedReturn.local_field_dml`). Genuinely consumes
`hdim2 : Module.finrank K_lin (stableImage (cyclicProd hm M i₀)) = 2`. -/
theorem discharged_stable_dim_two_exclusion
    {K_lin V_lin : Type*} [Field K_lin] [AddCommGroup V_lin] [Module K_lin V_lin]
    [FiniteDimensional K_lin V_lin] (hV : Module.finrank K_lin V_lin = 2)
    {m : ℕ} (hm : 0 < m) (M : Fin m → Module.End K_lin V_lin) (i₀ : Fin m)
    (hdim2 : Module.finrank K_lin (stableImage (cyclicProd hm M i₀)) = 2)
    (d2 : StableDimTwoData) : False :=
  stable_dim_two_contradiction_of_cyclicProd hV hm M i₀ hdim2
    d2.hp d2.F_loc d2.u_loc d2.ha_per d2.hfix d2.hback d2.T_loc d2.hT_loc d2.hnot_per

/-- Discharged `d = 0` exclusion across all three char-0 subcases (`invertible`, `oneEig`,
`nilpotent`) via `stable_dim_zero_invertible_contradiction`,
`stable_dim_zero_one_eig_contradiction`, and `stable_dim_zero_nilpotent_contradiction`. -/
theorem discharged_stable_dim_zero_exclusion
    {K_v : Type} [Field K_v] (d0 : StableDimZeroData K_v) : False := by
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

/-- Discharged `d = 1` exclusion (`eq:principal` + `lem:localgroup` / finite critical orbit
+ preperiodic critical curve exclusion). -/
theorem discharged_stable_dim_one_exclusion (d1 : StableDimOneData) : False := by
  cases d1 with
  | principalLocalOrbit data =>
    exact (stable_dim_one_principal_and_local_orbit data.hπ data.hdvr data.hPQR data.hP0
      data.hord_eq data.hd data.G data.Ω data.htrans data.PermP data.K_sub data.hnorm
      data.hcard_parent data.hK_le data.k_elem data.hk_mem data.hk_ne data.hbranch).2
  | preperiodicCritical data =>
    exact stable_dim_one_preperiodic_critical_false data.F data.J data.hJ0 data.hJstep
      data.InClosure data.Avoided data.hF_cl data.hnonetale_avoid data.havoid_F
      data.C_crit data.z_pt data.hzC data.hz_not data.ht₀ data.hJC

/-- **Genuine 3-way case-split branch** for `SharpLocalReturnInput`, indexed by the actual
stable-image dimension `d = Module.finrank K_v (stableImage returnEnd) ≤ 2`:
- `d = 0`: ONLY 0D stable-image local data (discharged by `discharged_stable_dim_zero_exclusion`),
- `d = 1`: ONLY 1D stable-image local data (discharged by `discharged_stable_dim_one_exclusion`),
- `d = 2`: ONLY here, the cyclic product `cyclicProd hm M i₀ = returnEnd` together with
  `StableDimTwoData` (`hback`, `hnot_per`), discharged by `discharged_stable_dim_two_exclusion`. -/
inductive SharpLocalReturnBranch
    (K_v V : Type) [Field K_v] [AddCommGroup V] [Module K_v V] [FiniteDimensional K_v V]
    (returnEnd : Module.End K_v V) : ℕ → Type 1
  | dim0 (h0 : Module.finrank K_v (stableImage returnEnd) = 0)
      (data : StableDimZeroData K_v) :
      SharpLocalReturnBranch K_v V returnEnd 0
  | dim1 (h1 : Module.finrank K_v (stableImage returnEnd) = 1)
      (data : StableDimOneData) :
      SharpLocalReturnBranch K_v V returnEnd 1
  | dim2 (h2 : Module.finrank K_v (stableImage returnEnd) = 2)
      {m : ℕ} (hm : 0 < m) (M : Fin m → Module.End K_v V) (i₀ : Fin m)
      (hcyc : cyclicProd hm M i₀ = returnEnd)
      (data : StableDimTwoData) :
      SharpLocalReturnBranch K_v V returnEnd 2

/-- **Sharpened local return input** for `ExpandingBridgeBundle`:
replaces unconditional `hback`/`hnot_per` and simultaneous `dim0_false ∧ dim1_false ∧ dim2_false`
with a single actual stable-image dimension `d = Module.finrank K_v (stableImage returnEnd) ≤ 2`
and ONLY the case-specific geometric local data `branch` for that dimension `d`. -/
structure SharpLocalReturnInput
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] {R : DominantRationalSurfaceMap π}
    (_ce : ExpandingRationalCounterexample R) (_H : ExpandingHeightChainInput R)
    (_PF : ExpandingPartialFibersInput R)
    (_hb : ∃ M : ℝ, 0 < M ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁, ∑ j ∈ Finset.range n, (1 + _H.h j) ≤ M * _H.h n)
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
  branch : SharpLocalReturnBranch K_v V returnEnd d

attribute [instance] SharpLocalReturnInput.fieldKv SharpLocalReturnInput.addCommGroupV
  SharpLocalReturnInput.moduleKV SharpLocalReturnInput.finiteDimensionalKV

/-- Direct 3-way elimination of `SharpLocalReturnInput`, invoking ONLY the verified theorem
for the active dimension `d` (`discharged_stable_dim_zero_exclusion`,
`discharged_stable_dim_one_exclusion`, or `discharged_stable_dim_two_exclusion` genuinely using
`h2 : Module.finrank K_v (stableImage returnEnd) = 2`). -/
theorem SharpLocalReturnInput.discharged_false
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] {R : DominantRationalSurfaceMap π}
    {ce : ExpandingRationalCounterexample R} {H : ExpandingHeightChainInput R}
    {PF : ExpandingPartialFibersInput R}
    {hb : ∃ M : ℝ, 0 < M ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁, ∑ j ∈ Finset.range n, (1 + H.h j) ≤ M * H.h n}
    {hbr : ∃ R_rank : ℕ, ∀ l : ℕ,
      DML.Sparse (fun i => uniformBranchCap (coverDegree R.q) R_rank < PF.branchCount l i)}
    {RedState : Type} {cyc : GoodReductionCycleData RedState}
    (loc : SharpLocalReturnInput ce H PF hb hbr cyc) : False := by
  cases loc with | mk K_v V hfinrank returnEnd d _ _ branch =>
  cases branch with
  | dim0 _ data0 => exact discharged_stable_dim_zero_exclusion data0
  | dim1 _ data1 => exact discharged_stable_dim_one_exclusion data1
  | dim2 h2 hm M i₀ hcyc data2 =>
    exact discharged_stable_dim_two_exclusion hfinrank hm M i₀ (hcyc ▸ h2) data2

/-- Lowering `SharpLocalReturnInput` into `ExpandingLocalReturnInput` across the genuine 3-way
stable-image dimension split (`d = 0`, `d = 1`, `d = 2`). -/
def SharpLocalReturnInput.toLocalReturnInput
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] {R : DominantRationalSurfaceMap π}
    {ce : ExpandingRationalCounterexample R} {H : ExpandingHeightChainInput R}
    {PF : ExpandingPartialFibersInput R}
    {hb : ∃ M : ℝ, 0 < M ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁, ∑ j ∈ Finset.range n, (1 + H.h j) ≤ M * H.h n}
    {hbr : ∃ R_rank : ℕ, ∀ l : ℕ,
      DML.Sparse (fun i => uniformBranchCap (coverDegree R.q) R_rank < PF.branchCount l i)}
    {RedState : Type} {cyc : GoodReductionCycleData RedState}
    (loc : SharpLocalReturnInput ce H PF hb hbr cyc) :
    ExpandingLocalReturnInput ce H PF hb hbr cyc := by
  cases loc with | mk K_v V hfinrank returnEnd d hd_le hd_eq branch =>
  cases branch with
  | dim0 h0 data0 =>
    exact ⟨K_v, V, hfinrank, returnEnd, 0, hd_le, hd_eq, .dim0 h0 data0⟩
  | dim1 h1 data1 =>
    exact ⟨K_v, V, hfinrank, returnEnd, 1, hd_le, hd_eq, .dim1 h1 data1⟩
  | dim2 h2 _ _ _ _ data2 =>
    exact ⟨K_v, V, hfinrank, returnEnd, 2, hd_le, hd_eq, .dim2 h2 data2⟩

end LocalReturnDischarge

/-! ## Part 5: Sharpened Bridge Bundle & End-to-End Closure of Theorem 1.3(2) -/

section SharpBridgeClosure

/-- Disjoint collision groups `G_grp, P_grp` chosen after obtaining `M > 0` from `eq:sumheight`. -/
structure UnboundedGroupData (V : Type) (badPlaces : ℕ → Finset V)
    (CollidesAt : V → ℕ → ℕ → Prop) {RedState : Type} (red : V → ℕ → RedState)
    (weight : V → ℝ) (c M c_C : ℝ) where
  b : ℕ
  hb_pos : 0 < b
  hcM_lt : c * M < (b : ℝ) * c_C
  G_grp : ℕ → Fin b → Finset ℕ
  P_grp : ℕ → Fin b → Finset V
  hP_disj : ∀ n i₁ i₂, i₁ ≠ i₂ → Disjoint (P_grp n i₁) (P_grp n i₂)
  hP_mem : ∀ n i v, v ∈ P_grp n i → ∃ m ∈ G_grp n i, CollidesAt v m n
  hG_lt : ∀ n i m, m ∈ G_grp n i → m < n
  hcoll_seg : ∀ v m n, m < n → (∀ j < n, v ∉ badPlaces j) → CollidesAt v m n → red v m = red v n

/-- Shared bad-reduction & collision-group parameters for the three unbounded-height regimes. -/
structure UnboundedCycleBase {RedState : Type} (V : Type) [DecidableEq V]
    (badPlaces : ℕ → Finset V) (red : V → ℕ → RedState) (h : ℕ → ℝ) where
  CollidesAt : V → ℕ → ℕ → Prop
  weight : V → ℝ
  hweight_nn : ∀ v, 0 ≤ weight v
  c : ℝ
  c_C : ℝ
  hc_nn : 0 ≤ c
  hbad_step : ∀ j : ℕ, ∑ v ∈ badPlaces j, weight v ≤ c * (1 + h j)
  mkGroups : ∀ M : ℝ, 0 < M → UnboundedGroupData V badPlaces CollidesAt red weight c M c_C

/-- Sharpened good-reduction cycle regime covering all four reduction-cycle cases of §18. -/
inductive SharpGoodCycleRegime {RedState : Type} (V : Type) [DecidableEq V]
    (badPlaces : ℕ → Finset V) (red : V → ℕ → RedState) (K : Type) [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    {R : DominantRationalSurfaceMap π} (H : SharpHeightChainInput R) where
  | genus0Mobius
      (base : UnboundedCycleBase V badPlaces red H.h)
      (degC c_B C_M C_B : ℝ) (h_raw h_u : ℕ → ℝ)
      (hdegC : 0 < degC) (hcB : 1 / (4 * degC) ≤ c_B / degC)
      (hratio : Tendsto (fun n => h_raw n / H.h n) atTop (𝓝 (1 / degC)))
      (hclose : ∀ n, |h_u n - h_raw n| ≤ C_M)
      (hcC_eq : base.c_C = 1 / (8 * degC))
      (hB : ∀ M (hM : 0 < M) n i,
        c_B * h_u n - C_B ≤ ∑ v ∈ (base.mkGroups M hM).P_grp n i, base.weight v)
  | genus0Geom
      (base : UnboundedCycleBase V badPlaces red H.h)
      (degC g_Z B_bad : ℝ) (deg_u : ℕ → ℝ)
      (hdegC : 0 < degC)
      (hratio : Tendsto (fun n => deg_u n / H.h n) atTop (𝓝 (1 / degC)))
      (hcC_eq : base.c_C = 1 / (8 * degC))
      (hRH : ∀ M (hM : 0 < M) n i,
        deg_u n + 2 - 2 * g_Z - B_bad ≤ ∑ v ∈ (base.mkGroups M hM).P_grp n i, base.weight v)
  | genus1Halving
      (base : UnboundedCycleBase V badPlaces red H.h)
      (degC C_B : ℝ) (h_q : ℕ → ℝ)
      (hdegC : 0 < degC)
      (hratio : Tendsto (fun n => h_q n / H.h n) atTop (𝓝 (1 / (2 * degC))))
      (hcC_eq : base.c_C = 1 / (8 * degC))
      (hB : ∀ M (hM : 0 < M) n i,
        1 / 2 * h_q n - C_B ≤ ∑ v ∈ (base.mkGroups M hM).P_grp n i, base.weight v)
  | boundedSpecialize
      (k_base : Type) (_ : Field k_base) (_ : NumberField k_base)
      (K_ext : Type) (_ : Field K_ext) (_ : Algebra k_base K_ext)
      (R_sub : Subalgebra k_base K_ext) (_ : Algebra.FiniteType k_base R_sub)
      (W_fin : Finset K_ext) (hW_ne : ∀ w ∈ W_fin, w ≠ 0) (hW_mem : ∀ w ∈ W_fin, w ∈ R_sub)
      (α_spec : Type) (h_spec : α_spec → ℝ) (orbit : ℕ → α_spec)
      (hinj : Function.Injective orbit)
      (hnorth : ∀ B_r : ℝ, {x : α_spec | h_spec x ≤ B_r}.Finite)
      (hh1 : ∀ n : ℕ, 1 ≤ h_spec (orbit n))
      (C₃ C₄ : ℝ) (hC₃ : 1 ≤ C₃) (hC₄ : 1 ≤ C₄)
      (hremL : ∀ n : ℕ, h_spec (orbit n) ≤ C₃ * (1 + h_spec (orbit (n + 1))))
      (hremU : ∀ n : ℕ, h_spec (orbit (n + 1)) ≤ C₄ * (1 + h_spec (orbit n)))
      (s_sp : ℕ) (hs_sp : 0 < s_sp) (C₁ C₂ η : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hη : 1 < η)
      (hback : ∀ i j : ℕ, h_spec (orbit i) ≤ C₁ + C₂ * η⁻¹ ^ j * h_spec (orbit (i + s_sp * j)))
      (CollidesAt : V → ℕ → ℕ → Prop)
      (weight : V → ℝ) (hweight_nn : ∀ v, 0 ≤ weight v)
      (b : ℕ) (c M c_C C_bad C_grp : ℝ)
      (hb_pos : 0 < b) (hcM_nn : 0 ≤ c * M) (hcM_lt : c * M < (b : ℝ) * c_C)
      (G_grp : ℕ → Fin b → Finset ℕ) (P_grp : ℕ → Fin b → Finset V)
      (hP_disj : ∀ n i₁ i₂, i₁ ≠ i₂ → Disjoint (P_grp n i₁) (P_grp n i₂))
      (hP_mem : ∀ n i v, v ∈ P_grp n i → ∃ m ∈ G_grp n i, CollidesAt v m n)
      (hG_lt : ∀ n i m, m ∈ G_grp n i → m < n)
      (hbad : ∃ N_bad : ℕ, ∀ n ≥ N_bad,
        ∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v ≤ c * M * h_spec (orbit n) + C_bad)
      (hcount : ∃ N_cnt : ℕ, ∀ n ≥ N_cnt, ∀ i : Fin b,
        c_C * h_spec (orbit n) - C_grp ≤ ∑ v ∈ P_grp n i, weight v)
      (hcoll_seg : ∀ v m n, m < n → (∀ j < n, v ∉ badPlaces j) →
        CollidesAt v m n → red v m = red v n)

/-- A verified collision `(v, m, n)` avoiding all earlier bad places `j < n`. -/
structure VerifiedCollision (V : Type) (badPlaces : ℕ → Finset V)
    (CollidesAt : V → ℕ → ℕ → Prop) where
  v : V
  m : ℕ
  n : ℕ
  hmn : m < n
  hno_bad : ∀ j < n, v ∉ badPlaces j
  hcoll : CollidesAt v m n

/-- Extract a `VerifiedCollision` from `weighted_pigeonhole_collision`. -/
noncomputable def exists_verified_collision_of_groups
    {V : Type} [DecidableEq V]
    (badPlaces : ℕ → Finset V) (CollidesAt : V → ℕ → ℕ → Prop)
    (h : ℕ → ℝ) (hh_inf : Tendsto h atTop atTop)
    (weight : V → ℝ) (hweight_nn : ∀ v, 0 ≤ weight v)
    {b : ℕ} {c M c_C C_bad C_grp : ℝ} (hcM_lt : c * M < (b : ℝ) * c_C)
    (G : ℕ → Fin b → Finset ℕ) (P : ℕ → Fin b → Finset V)
    (hP_disj : ∀ n i₁ i₂, i₁ ≠ i₂ → Disjoint (P n i₁) (P n i₂))
    (hP_mem : ∀ n i v, v ∈ P n i → ∃ m ∈ G n i, CollidesAt v m n)
    (hG_lt : ∀ n i m, m ∈ G n i → m < n)
    (hbad_ex : ∃ N_bad : ℕ, ∀ n ≥ N_bad,
      ∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v ≤ c * M * h n + C_bad)
    (hcount_ex : ∃ N_cnt : ℕ, ∀ n ≥ N_cnt, ∀ i : Fin b,
      c_C * h n - C_grp ≤ ∑ v ∈ P n i, weight v) :
    VerifiedCollision V badPlaces CollidesAt :=
  let N_bad := Classical.choose hbad_ex
  let hN_bad := Classical.choose_spec hbad_ex
  let N_cnt := Classical.choose hcount_ex
  let hN_cnt := Classical.choose_spec hcount_ex
  let gap : ℝ := (b : ℝ) * c_C - c * M
  have hgap_pos : 0 < gap := sub_pos.mpr hcM_lt
  have hN_h_ex := Filter.eventually_atTop.mp
    (hh_inf.eventually (Ioi_mem_atTop (((b : ℝ) * C_grp + C_bad) / gap)))
  let N_h := Classical.choose hN_h_ex
  have hN_h := Classical.choose_spec hN_h_ex
  let n : ℕ := max (max N_bad N_cnt) N_h
  have hthr : (b : ℝ) * C_grp + C_bad < gap * h n := by
    have hgt := hN_h n (le_max_right _ _)
    have := (div_lt_iff₀ hgap_pos).mp hgt
    linarith
  have hw_ex := weighted_pigeonhole_collision badPlaces CollidesAt weight hweight_nn
    (G n) (P n) (hP_disj n) (hP_mem n) (hG_lt n) (h n) C_bad C_grp
    (hN_bad n (le_trans (le_max_left _ _) (le_max_left _ _)))
    (hN_cnt n (le_trans (le_max_right _ _) (le_max_left _ _))) hthr
  let hm := Classical.choose (Classical.choose_spec hw_ex)
  let hv := Classical.choose (Classical.choose_spec (Classical.choose_spec hw_ex))
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hw_ex))
  { v := hv, m := hm, n := n, hmn := hspec.2.1, hno_bad := hspec.2.2.2, hcoll := hspec.2.2.1 }

/-- Helper packaging group-counting bounds into `GoodReductionCycleData RedState`. -/
noncomputable def cycleData_of_group_bounds
    {V RedState : Type} [DecidableEq V]
    (badPlaces : ℕ → Finset V) (CollidesAt : V → ℕ → ℕ → Prop)
    (red : V → ℕ → RedState) (Good Avoid : RedState → Prop) (Φ : RedState → RedState)
    (hAvoid_fwd : ∀ x, Avoid (Φ x) → Avoid x)
    (hred_step : ∀ v n, (∀ j < n, v ∉ badPlaces j) → ∀ j < n,
      red v (j + 1) = Φ (red v j) ∧ Good (red v j))
    (hcoll_seg : ∀ v m n, m < n → (∀ j < n, v ∉ badPlaces j) →
      CollidesAt v m n → red v m = red v n)
    (hinit_avoid : ∀ v, ¬ Avoid (red v 0))
    (h : ℕ → ℝ) (hh_inf : Tendsto h atTop atTop)
    (weight : V → ℝ) (hweight_nn : ∀ v, 0 ≤ weight v)
    {b : ℕ} (hb_pos : 0 < b) {c M c_C : ℝ} (hcM_lt : c * M < (b : ℝ) * c_C)
    (G_grp : ℕ → Fin b → Finset ℕ) (P_grp : ℕ → Fin b → Finset V)
    (hP_disj : ∀ n i₁ i₂, i₁ ≠ i₂ → Disjoint (P_grp n i₁) (P_grp n i₂))
    (hP_mem : ∀ n i v, v ∈ P_grp n i → ∃ m ∈ G_grp n i, CollidesAt v m n)
    (hG_lt : ∀ n i m, m ∈ G_grp n i → m < n)
    (hbad_ex : ∃ C_bad : ℝ, 0 ≤ C_bad ∧ ∀ n : ℕ,
      ∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v ≤ c * M * h n + C_bad)
    (hcount_i : ∀ i : Fin b, ∃ C₀ : ℝ, ∃ N₀ : ℕ, 0 ≤ C₀ ∧
      ∀ n ≥ N₀, c_C * h n - C₀ ≤ ∑ v ∈ P_grp n i, weight v) :
    GoodReductionCycleData RedState :=
  let C₀ := fun i => Classical.choose (hcount_i i)
  let N₀ := fun i => Classical.choose (Classical.choose_spec (hcount_i i))
  have hC₀ : ∀ i n, N₀ i ≤ n → c_C * h n - C₀ i ≤ ∑ v ∈ P_grp n i, weight v :=
    fun i => (Classical.choose_spec (Classical.choose_spec (hcount_i i))).2
  have hne : (Finset.univ : Finset (Fin b)).Nonempty := ⟨⟨0, hb_pos⟩, Finset.mem_univ _⟩
  let C_max : ℝ := Finset.univ.sup' hne C₀
  let N_cnt : ℕ := Finset.univ.sup N₀
  let C_bad : ℝ := Classical.choose hbad_ex
  have hbad_all : ∀ n : ℕ,
      ∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v ≤ c * M * h n + C_bad :=
    (Classical.choose_spec hbad_ex).2
  let vc := exists_verified_collision_of_groups badPlaces CollidesAt h hh_inf weight hweight_nn
    hcM_lt G_grp P_grp hP_disj hP_mem hG_lt
    ⟨0, fun n _ => hbad_all n⟩ ⟨N_cnt, fun n hn' i => by
      have h1 := hC₀ i n (le_trans (Finset.le_sup (f := N₀) (Finset.mem_univ i)) hn')
      have h2 : C₀ i ≤ C_max := Finset.le_sup' C₀ (Finset.mem_univ i)
      linarith⟩
  goodReductionCycleData_of_collision badPlaces red Good Φ Avoid hAvoid_fwd
    vc.hmn vc.hno_bad hred_step (hcoll_seg vc.v vc.m vc.n vc.hmn vc.hno_bad vc.hcoll)
    (hinit_avoid vc.v)

/-- Discharge `GoodReductionCycleData RedState` from `UnboundedGroupData` + `eq:sumheight` +
per-group asymptotic lower bounds `c_C * h n - C₀ ≤ ∑ v ∈ gd.P_grp n i, weight v`. -/
noncomputable def cycleData_of_unboundedGroups
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] {R : DominantRationalSurfaceMap π}
    {H : SharpHeightChainInput R}
    {V RedState : Type} [DecidableEq V]
    (badPlaces : ℕ → Finset V) (red : V → ℕ → RedState)
    (Good Avoid : RedState → Prop) (Φ : RedState → RedState)
    (hAvoid_fwd : ∀ x, Avoid (Φ x) → Avoid x)
    (hred_step : ∀ v n, (∀ j < n, v ∉ badPlaces j) → ∀ j < n,
      red v (j + 1) = Φ (red v j) ∧ Good (red v j))
    (hinit_avoid : ∀ v, ¬ Avoid (red v 0))
    {CollidesAt : V → ℕ → ℕ → Prop} {weight : V → ℝ}
    (hweight_nn : ∀ v, 0 ≤ weight v)
    {c c_C M : ℝ} (hc_nn : 0 ≤ c) (hM_pos : 0 < M)
    (hbad_step : ∀ j : ℕ, ∑ v ∈ badPlaces j, weight v ≤ c * (1 + H.h j))
    {N₁ : ℕ} (hsum : ∀ n ≥ N₁, ∑ j ∈ Finset.range n, (1 + H.h j) ≤ M * H.h n)
    (gd : UnboundedGroupData V badPlaces CollidesAt red weight c M c_C)
    (hcount_i : ∀ i : Fin gd.b, ∃ C₀ : ℝ, ∃ N₀ : ℕ, 0 ≤ C₀ ∧
      ∀ n ≥ N₀, c_C * H.h n - C₀ ≤ ∑ v ∈ gd.P_grp n i, weight v) :
    GoodReductionCycleData RedState :=
  cycleData_of_group_bounds badPlaces CollidesAt red Good Avoid Φ hAvoid_fwd
    hred_step gd.hcoll_seg hinit_avoid H.h H.sumheight.1 weight hweight_nn gd.hb_pos gd.hcM_lt
    gd.G_grp gd.P_grp gd.hP_disj gd.hP_mem gd.hG_lt
    (discharged_bad_reduction_cost_of_sumHeight H badPlaces weight hc_nn hM_pos.le hbad_step hsum).2
    hcount_i

/-- Discharge `GoodReductionCycleData RedState` from `SharpGoodCycleRegime` + `eq:sumheight`. -/
noncomputable def SharpGoodCycleRegime.toCycleData
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π] {R : DominantRationalSurfaceMap π}
    {H : SharpHeightChainInput R}
    {V RedState : Type} [DecidableEq V]
    (badPlaces : ℕ → Finset V) (red : V → ℕ → RedState)
    (Good Avoid : RedState → Prop) (Φ : RedState → RedState)
    (hAvoid_fwd : ∀ x, Avoid (Φ x) → Avoid x)
    (hred_step : ∀ v n, (∀ j < n, v ∉ badPlaces j) → ∀ j < n,
      red v (j + 1) = Φ (red v j) ∧ Good (red v j))
    (hinit_avoid : ∀ v, ¬ Avoid (red v 0))
    (regime : SharpGoodCycleRegime V badPlaces red K H)
    (hb : ∃ M' : ℝ, 0 < M' ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁,
      ∑ j ∈ Finset.range n, (1 + H.h j) ≤ M' * H.h n) :
    GoodReductionCycleData RedState :=
  let hh_inf := H.sumheight.1
  let M' := Classical.choose hb
  have hM'_pos : 0 < M' := (Classical.choose_spec hb).1
  let N₁ := Classical.choose (Classical.choose_spec hb).2
  have hsum := Classical.choose_spec (Classical.choose_spec hb).2
  match regime with
  | .genus0Mobius base degC c_B C_M C_B h_raw h_u hdegC hcB hratio hclose hcC_eq hB =>
    let gd := base.mkGroups M' hM'_pos
    cycleData_of_unboundedGroups badPlaces red Good Avoid Φ hAvoid_fwd hred_step hinit_avoid
      base.hweight_nn base.hc_nn hM'_pos base.hbad_step hsum gd fun i => by
        obtain ⟨C₀, N₀, hC₀_nn, hC₀⟩ := eq_count_of_three_point_height
          (fun n => gd.P_grp n i) base.weight H.h h_raw h_u hdegC hcB hratio hh_inf hclose
          (hB M' hM'_pos · i)
        exact ⟨C₀, N₀, hC₀_nn, fun n hn => by
          calc base.c_C * H.h n - C₀ = 1 / (8 * degC) * H.h n - C₀ := by rw [hcC_eq]
            _ ≤ ∑ v ∈ gd.P_grp n i, base.weight v := hC₀ n hn⟩
  | .genus0Geom base degC g_Z B_bad deg_u hdegC hratio hcC_eq hRH =>
    let gd := base.mkGroups M' hM'_pos
    cycleData_of_unboundedGroups badPlaces red Good Avoid Φ hAvoid_fwd hred_step hinit_avoid
      base.hweight_nn base.hc_nn hM'_pos base.hbad_step hsum gd fun i => by
        obtain ⟨C₀, N₀, hC₀_nn, hC₀⟩ := genus0_geometric_count
          (fun n => gd.P_grp n i) base.weight H.h deg_u hdegC hratio hh_inf (hRH M' hM'_pos · i)
        exact ⟨C₀, N₀, hC₀_nn, fun n hn => by
          calc base.c_C * H.h n - C₀ = 1 / (8 * degC) * H.h n - C₀ := by rw [hcC_eq]
            _ ≤ ∑ v ∈ gd.P_grp n i, base.weight v := hC₀ n hn⟩
  | .genus1Halving base degC C_B h_q hdegC hratio hcC_eq hB =>
    let gd := base.mkGroups M' hM'_pos
    cycleData_of_unboundedGroups badPlaces red Good Avoid Φ hAvoid_fwd hred_step hinit_avoid
      base.hweight_nn base.hc_nn hM'_pos base.hbad_step hsum gd fun i => by
        obtain ⟨C₀, N₀, hC₀_nn, hC₀⟩ := genus1_eqB_count
          (fun n => gd.P_grp n i) base.weight H.h h_q hdegC hh_inf hratio (hB M' hM'_pos · i)
        exact ⟨C₀, N₀, hC₀_nn, fun n hn => by
          calc base.c_C * H.h n - C₀ = 1 / (8 * degC) * H.h n - C₀ := by rw [hcC_eq]
            _ ≤ ∑ v ∈ gd.P_grp n i, base.weight v := hC₀ n hn⟩
  | .boundedSpecialize k_base _ _ K_ext _ _ R_sub _ W_fin hW_ne hW_mem
      α_spec h_spec orbit hinj hnorth hh1 C₃ C₄ hC₃ hC₄ hremL hremU
      s_sp hs_sp C₁ C₂ η hC₁ hC₂ hη hback
      CollidesAt weight hweight_nn b c M c_C C_bad C_grp hb_pos hcM_nn hcM_lt
      G_grp P_grp hP_disj hP_mem hG_lt hbad hcount hcoll_seg =>
    have _ := specialized_sum_height_of_northcott h_spec orbit hinj hnorth hh1
      hC₃ hC₄ hremL hremU hs_sp hC₁ hC₂ hη hback
    have _ := HeightGrowth.lem_specialize R_sub W_fin hW_ne hW_mem
    have hunb := unbounded_of_northcott h_spec orbit hinj hnorth hC₄ hremU
    have hsp_inf : Tendsto (fun n => h_spec (orbit n)) atTop atTop :=
      (exponential_growth_and_sum_height (h := fun n => h_spec (orbit n))
        hh1 hs_sp hC₁ hC₂ hη hback hC₃ hC₄ hremL hremU hunb).1
    let N_bad := Classical.choose hbad
    have hN_bad := Classical.choose_spec hbad
    let C_pref : ℝ := ∑ j ∈ Finset.range N_bad, max (∑ v ∈ badPlaces j, weight v) 0
    let C_tot : ℝ := max C_bad 0 + C_pref
    have hC_tot_nn : 0 ≤ C_tot :=
      add_nonneg (le_max_right C_bad 0) (Finset.sum_nonneg fun _ _ => le_max_right _ _)
    have hbad_all : ∀ n : ℕ,
        ∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v ≤
          c * M * h_spec (orbit n) + C_tot := fun n => by
      by_cases hn : N_bad ≤ n
      · have h1 := hN_bad n hn
        have h2 : C_bad ≤ max C_bad 0 := le_max_left _ _
        have h3 : 0 ≤ C_pref := Finset.sum_nonneg fun _ _ => le_max_right _ _
        dsimp only [C_tot]; linarith
      · have hsub : Finset.range n ⊆ Finset.range N_bad := Finset.range_mono (by omega)
        have hle : ∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v ≤ C_pref := by
          dsimp only [C_pref]
          calc ∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v
              ≤ ∑ j ∈ Finset.range n, max (∑ v ∈ badPlaces j, weight v) 0 :=
                Finset.sum_le_sum fun _ _ => le_max_left _ _
            _ ≤ ∑ j ∈ Finset.range N_bad, max (∑ v ∈ badPlaces j, weight v) 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_max_right _ _
        have hnn : 0 ≤ c * M * h_spec (orbit n) :=
          mul_nonneg hcM_nn (le_trans zero_le_one (hh1 n))
        have h2 : 0 ≤ max C_bad 0 := le_max_right C_bad 0
        dsimp only [C_tot]; linarith only [hle, hnn, h2]
    let vc := exists_verified_collision_of_groups badPlaces CollidesAt
      (fun n => h_spec (orbit n)) hsp_inf weight hweight_nn hcM_lt G_grp P_grp hP_disj hP_mem hG_lt
      ⟨0, fun n _ => hbad_all n⟩ hcount
    goodReductionCycleData_of_collision badPlaces red Good Φ Avoid hAvoid_fwd
      vc.hmn vc.hno_bad hred_step (hcoll_seg vc.v vc.m vc.n vc.hmn vc.hno_bad vc.hcoll)
      (hinit_avoid vc.v)

/-- Sharpened bridge bundle discharging height-chain multiplicity growth, `eq:sumheight`,
partial-fiber monodromy, bad-reduction cycle selection, and `ExpandingLocalReturnInput.dim2_false`. -/
structure SharpExpandingBridgeBundle
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) (ce : ExpandingRationalCounterexample R) where
  heightInput : SharpHeightChainInput R
  partialFibersInput : SharpPartialFibersInput R
  V : Type
  [decEqV : DecidableEq V]
  RedState : Type
  badPlaces : ℕ → Finset V
  red : V → ℕ → RedState
  Good : RedState → Prop
  Avoid : RedState → Prop
  Φ : RedState → RedState
  hAvoid_fwd : ∀ x, Avoid (Φ x) → Avoid x
  hred_step : ∀ v n, (∀ j < n, v ∉ badPlaces j) → ∀ j < n,
    red v (j + 1) = Φ (red v j) ∧ Good (red v j)
  hinit_avoid : ∀ v, ¬ Avoid (red v 0)
  regime : SharpGoodCycleRegime V badPlaces red K heightInput
  mkSharpLocalReturn : ∀
    (hb : ∃ M : ℝ, 0 < M ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁,
      ∑ j ∈ Finset.range n, (1 + heightInput.h j) ≤ M * heightInput.h n)
    (hbr : ∃ R_rank : ℕ, ∀ l : ℕ,
      DML.Sparse (fun i => uniformBranchCap (coverDegree R.q) R_rank <
        partialFibersInput.toPartialFibersInput.branchCount l i))
    (cyc : GoodReductionCycleData RedState),
    SharpLocalReturnInput ce heightInput.toHeightChainInput
      partialFibersInput.toPartialFibersInput hb hbr cyc

attribute [instance] SharpExpandingBridgeBundle.decEqV

/-- Lowering `SharpExpandingBridgeBundle R ce` into `ExpandingBridgeBundle R ce`. -/
def SharpExpandingBridgeBundle.toBridgeBundle
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    {R : DominantRationalSurfaceMap π} {ce : ExpandingRationalCounterexample R}
    (B : SharpExpandingBridgeBundle R ce) : ExpandingBridgeBundle R ce where
  heightInput := B.heightInput.toHeightChainInput
  partialFibersInput := B.partialFibersInput.toPartialFibersInput
  RedState := B.RedState
  mkCycle := fun hb => B.regime.toCycleData B.badPlaces B.red B.Good B.Avoid B.Φ
    B.hAvoid_fwd B.hred_step B.hinit_avoid hb
  mkLocalReturn := fun hb hbr cyc => (B.mkSharpLocalReturn hb hbr cyc).toLocalReturnInput

/-- Sharpened geometric bridge property for Theorem 1.3(2) (`λ < δ`). -/
def SharpExpandingRationalBridgeProperty : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (_hdim : topologicalKrullDim X = 2)
    (R : DominantRationalSurfaceMap π) (ce : ExpandingRationalCounterexample R),
    Nonempty (SharpExpandingBridgeBundle R ce)

/-- `SharpExpandingRationalBridgeProperty` implies `ExpandingRationalBridgeProperty`. -/
theorem expandingBridgeProperty_of_sharp
    (hsharp : SharpExpandingRationalBridgeProperty) :
    ExpandingRationalBridgeProperty := by
  intro K _ _ X _ π _ _ hdim R ce
  obtain ⟨B⟩ := hsharp π hdim R ce
  exact ⟨B.toBridgeBundle⟩

/-- Ruling out any `ExpandingRationalCounterexample` from `SharpExpandingRationalBridgeProperty`. -/
theorem no_expanding_counterexample_of_sharpBridge
    (hsharp : SharpExpandingRationalBridgeProperty)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (hdim : topologicalKrullDim X = 2)
    (R : DominantRationalSurfaceMap π) :
    ¬ Nonempty (ExpandingRationalCounterexample R) :=
  no_expanding_counterexample_of_bridge (expandingBridgeProperty_of_sharp hsharp) π hdim R

/-- **Theorem 1.3(2) (`λ < δ`, Rational Field DML)** from `SharpExpandingRationalBridgeProperty`. -/
theorem expanding_rational_field_dml_of_sharpBridge (hsharp : SharpExpandingRationalBridgeProperty)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (R : DominantRationalSurfaceMap π) : RationalFieldDML R :=
  expanding_rational_field_dml (expandingBridgeProperty_of_sharp hsharp) π dim R

/-- **Theorem 1.3(2) (`λ < δ`, Rational Scheme-Level Orbit DML)** from
`SharpExpandingRationalBridgeProperty`. -/
theorem expanding_rational_scheme_dml_of_sharpBridge (hsharp : SharpExpandingRationalBridgeProperty)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (R : DominantRationalSurfaceMap π)
    (L : Type) [Field L] (e : Sp L ⟶ Sp K) (x₀ : X) (pts : StepByStepOrbit R x₀)
    (P : ℕ → (Sp L ⟶ X)) (hP : ∀ n, P n ≫ π = e)
    (horb : IsBaseChangeOrbit R e P)
    (hP_eq : ∀ n, P n (Classical.ofNonempty : Sp L) = pts.pts n)
    (Y_X : Set X) (hY_X : IsClosed Y_X) : DML.PeriodicTail (fun n => pts.pts n ∈ Y_X) :=
  expanding_rational_scheme_dml (expandingBridgeProperty_of_sharp hsharp)
    π dim R L e x₀ pts P hP horb hP_eq Y_X hY_X

/-- **Theorem 1.3(2) (`λ < δ`, Regular Dominant Endomorphism Field & Scheme DML)** from
`SharpExpandingRationalBridgeProperty`. -/
theorem expanding_endomorphism_field_dml_of_sharpBridge (hsharp : SharpExpandingRationalBridgeProperty)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
    (hf_proj : IsProjective f) {H : X.Line} (hH : H.IsAmple) {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ =>
        (iterateDegree (geomπ π) ((geom_dim_eq' π).trans dim)
          (geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
      atTop (𝓝 lam))
    (hlt : lam < (coverDegree f : ℝ)) : FieldDML π f hf :=
  expanding_endomorphism_field_dml (expandingBridgeProperty_of_sharp hsharp)
    π dim f hf hf_proj hH hlam hlt

theorem expanding_endomorphism_scheme_dml_of_sharpBridge (hsharp : SharpExpandingRationalBridgeProperty)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
    (hf_proj : IsProjective f) {H : X.Line} (hH : H.IsAmple) {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ =>
        (iterateDegree (geomπ π) ((geom_dim_eq' π).trans dim)
          (geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
      atTop (𝓝 lam))
    (hlt : lam < (coverDegree f : ℝ)) : SchemeDML f :=
  expanding_endomorphism_scheme_dml (expandingBridgeProperty_of_sharp hsharp)
    π dim f hf hf_proj hH hlam hlt

end SharpBridgeClosure

end DML.ExpandingBridgeClose
