import ExpandHeight
import PartialFibersLowFunction
import PartialFibersMonodromy
import ReductionCycleHeight
import ChoosingReductionCycle
import ReturnCycleLinearAlgebra
import ReturnTwoContracting
import ReturnResidueClass
import StalkDML
import StalkReturn
import RamifiedReturn
import StalkCandidate
import WittField
import ProperSections
import SurfaceStatement
import DML.Schemes
import GeometricFinite
import FieldDescent
import AbsoluteDML

/-!
# Theorem 1.3(2) (`λ < δ`) — Cross-Chapter Bridges & Dominant Rational Surface Maps

This module bridges all four verified chapters feeding Theorem 1.3(2) (`λ < δ`) into the
geometric `Scheme` / `StalkDML` / `FieldDML` / `SchemeDML` layer:

1. **Dynamical degree & expansion (§13)**:
   - `one_le_of_tendsto_rpow_inv` and `one_lt_coverDegree_of_lam_lt`: `1 ≤ λ` unconditionally,
     hence `λ < δ` forces `1 < δ`.
   - `expanding_height_expansion_of_lam_lt`: surface-level `eq:expand` via
     `ExpandHeight.height_expansion_off_closed`.
2. **Upper Banach density & cumulative orbit height (§12–§13, §18)**:
   - `sparse_mono'` and `sparse_late_progression`: every `DML.Sparse` exceptional set misses
     every arithmetic progression `n ↦ s * n + a` (`s > 0`) at arbitrarily late indices.
   - `sum_height_of_expansion_steps`: wires `eq:expand` sparse exceptional steps to
     `ChoosingReductionCycle.sum_height_of_sparse_steps` (`eq:sumheight`).
3. **Partial fibers & uniform monodromy branch bound (§17)**:
   - `uniformBranchCap δ R := 4 * δ ^ 2 * (δ!) ^ ((δ!) ^ R)`.
   - `uniform_branch_bound_of_rank` and `branch_growth_contradicts_uniform_bound`: wires
     `PartialFibersLowFunction.lem_lowfunction`, `PartialFibersMonodromy.prop_block_part1`,
     `PartialFibersMonodromy.eq_kernel_card_le`, and `PartialFibersMonodromy.prop_block_part2`.
4. **Good reduction cycle selection (§18)**:
   - `good_cycle_genus0_mobius`, `good_cycle_genus0_geom`, `good_cycle_genus1_halving`,
     `good_cycle_bounded_height`, and `periodic_cycle_avoids_forward_invariant`: wires
     `HeightGrowth.lem_specialize`, `ChoosingReductionCycle.bad_reduction_total_cost`,
     `eq_count_of_three_point_height`, `genus0_geometric_count`, `genus1_eqB_count`,
     `lem_goodplace_main`, and `lem_goodplace_bounded_height_specialize`.
5. **Return map in a residue class across all three stable dimensions (§19 + `StalkDML`)**:
   - **Stable dimension 2**: `stable_dim_two_witt_dml`, `stable_dim_two_padic_field_dml`, and
     `stable_dim_two_contradiction_of_cyclicProd` bridge
     `ReturnCycleLinearAlgebra.invertible_of_cyclicProd_stableImage_dim_two` directly to
     `StalkDML.deep_dml`, `StalkReturn.return_dml`, `RamifiedReturn.cycle_dml`, and
     `RamifiedReturn.local_field_dml` (100% unconditional scheme-level DML!).
   - **Stable dimension 0**: `stable_dim_zero_invertible_contradiction`,
     `stable_dim_zero_one_eig_contradiction`, and `stable_dim_zero_nilpotent_contradiction`
     wire `ReturnTwoContracting` (`zero_of_rational_fixed_point_isAlgebraic`,
     `formal_invariant_graph_exists_unique`, `visited_curve_vanishes_on_formal_graph`,
     `nilpotent_two_sq_eq_zero`, `nilpotent_forces_infinitely_many_ramifications`).
   - **Stable dimension 1**: `stable_dim_one_principal_and_local_orbit` and
     `stable_dim_one_contradiction` wire `ReturnResidueClass`
     (`triangular_pullback_principal_ideal`, `local_critical_component_no_infinite_orbit`,
     `preperiodic_critical_curve_contradiction`).
   - **Unified §19 closing theorem**: `return_residue_class_contradiction` via
     `ReturnResidueClass.return_residue_class_impossible`.
6. **Dominant rational surface maps & step-by-step orbits (§11)**:
   - `DominantRationalSurfaceMap`, `ofEndomorphism`, `StepByStepOrbit`, `RationalSchemeDML`,
     `RationalFieldDML`, `RationalFieldDML.to_endomorphism_fieldDML`,
     `RationalFieldDML.to_endomorphism_schemeDML`, plus unconditional dim-`≤ 1`,
     non-dominant, and non-dense endomorphism DML theorems.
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

/-! ## Part 1: Dynamical Degree Lower Bound & Strict Degree Gap (`λ < δ → 1 < δ`) -/

section DynamicalDegreeGap

/-- If a sequence of integers satisfies `1 ≤ d n` for all `n` and `(d n : ℝ) ^ (1 / n) → lam`,
then `1 ≤ lam`. -/
theorem one_le_of_tendsto_rpow_inv {d : ℕ → ℤ} {lam : ℝ}
    (hd : ∀ n : ℕ, 1 ≤ d n)
    (htend : Tendsto (fun n : ℕ => (d n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 lam)) :
    1 ≤ lam := by
  have hev : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (d n : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd1 : (1 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast hd n
    have h1 : (1 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) ≤ (d n : ℝ) ^ ((1 : ℝ) / (n : ℝ)) :=
      Real.rpow_le_rpow (by norm_num) hd1 (by positivity)
    rwa [Real.one_rpow] at h1
  exact ge_of_tendsto htend hev

/-- On a smooth projective integral surface over an algebraically closed field `k`, if the
first dynamical degree `lam` of a finite dominant endomorphism `f : S ⟶ S` satisfies
`lam < (coverDegree f : ℝ)`, then necessarily `1 < coverDegree f`. -/
theorem one_lt_coverDegree_of_lam_lt {k : Type} [Field k] [IsAlgClosed k]
    {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    (πS : S ⟶ Sp k) [IsProjective πS] [Smooth πS] (dimS : topologicalKrullDim S = 2)
    (f : S ⟶ S) [IsFinite f] [IsDominant f] (hf : f ≫ πS = πS)
    {H : S.Line} (hH : H.IsAmple) {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ => (iterateDegree πS dimS f H n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
      atTop (𝓝 lam))
    (hlt : lam < (coverDegree f : ℝ)) :
    1 < coverDegree f := by
  have h1 : 1 ≤ lam :=
    one_le_of_tendsto_rpow_inv (fun n => one_le_iterateDegree πS dimS f hf hH n) hlam
  have hlt1 : (1 : ℝ) < (coverDegree f : ℝ) := lt_of_le_of_lt h1 hlt
  exact_mod_cast hlt1

/-- Geometric Krull dimension of `geom π` equals `topologicalKrullDim X`. -/
theorem geom_dim_eq' {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] :
    topologicalKrullDim (geom π) = topologicalKrullDim X := by
  have := IsProjective.isProper π
  exact DML.Extension.dimension π (geomBase K) (geomProj π) (geomπ π) (.of_hasPullback ..)

/-- Generic degree is preserved under base change to `AlgebraicClosure K`. -/
theorem geomSelfMap_coverDegree' {K : Type} [Field K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    [IsDominant (geomSelfMap π f hf)] :
    coverDegree (geomSelfMap π f hf) = coverDegree f := by
  have := IsProjective.isProper π
  have hw := rank_two π dim
  have sq : IsPullback (geomProj π) (geomπ π) π (geomBase K) := .of_hasPullback ..
  have : IsProjective (geomπ π) := IsProjective.of_isPullback sq inferInstance
  have := GeometricallyIntegral.isIntegral_of_subsingleton (geomπ π)
  have sb : IsPullback (geomProj π) (geomSelfMap π f hf) f (geomProj π) :=
    DML.Extension.square π f hf (geomBase K)
  have : AlgebraicGeometry.Surjective f :=
    surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  have : AlgebraicGeometry.Surjective (geomSelfMap π f hf) :=
    MorphismProperty.of_isPullback sb inferInstance
  have : IsDominant (geomSelfMap π f hf) :=
    ⟨(inferInstance : AlgebraicGeometry.Surjective (geomSelfMap π f hf)).surj.denseRange⟩
  have : Flat f := f.flat_of_smooth_lqf π π (fun z => by rw [hw.rdim, hw.rdim])
  have : Flat (geomSelfMap π f hf) := MorphismProperty.of_isPullback sb inferInstance
  have : IsFinite (geomSelfMap π f hf) :=
    MorphismProperty.of_isPullback (DML.Extension.square π f hf (geomBase K)) inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (geomπ π)
  have : LocallyOfFiniteType f := inferInstance
  have : LocallyOfFiniteType (geomSelfMap π f hf) := inferInstance
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation (geomSelfMap π f hf) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hj_gen : (geomProj π) (genericPoint (geom π)) = genericPoint X := by
    have hgp : IsGenericPoint ((geomProj π) (genericPoint (geom π))) Set.univ := by
      simpa only [Set.image_univ, (geomProj π).denseRange.closure_eq] using
        (genericPoint_spec (geom π)).image (geomProj π).continuous
    exact ((genericPoint_spec X).eq hgp).symm
  rw [← rank_eq_degree (geomSelfMap π f hf) (genericPoint (geom π)),
    ← rank_eq_degree f (genericPoint X), ← hj_gen]
  exact Scheme.Hom.finrank_of_isPullback (geomProj π) (geomSelfMap π f hf) f (geomProj π) sb
    (genericPoint (geom π))

/-- Surface-level wrapper for `ExpandHeight.height_expansion_off_closed` (`eq:expand`):
for a dominant endomorphism `f : X ⟶ X` of a smooth projective geometrically integral surface
`π : X ⟶ Sp K` over a char-0 field `K` with `λ < δ = coverDegree f`, there exist `s ≥ 1`,
`θ = p₀ / q₀ > 1`, a proper closed subset `Z ⊊ X`, and `C ≥ 0` giving exponential height
expansion `θ · h_H(x) ≤ h_H(f^s x) + C` off `Z`. -/
theorem expanding_height_expansion_of_lam_lt
    {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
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
                g.cost u ((morphismIterate f s).pt x) i + C * g.w i := by
  have dimGeom : topologicalKrullDim (geom π) = 2 := (geom_dim_eq' π).trans dim
  have hδ : 1 < coverDegree f := by
    have := IsProjective.isProper π
    have : IsFinite f := DML.projective_finite π dim.le f hf
    have sq : IsPullback (geomProj π) (geomπ π) π (geomBase K) := .of_hasPullback ..
    have : IsIntegralHom (geomBase K) := IsIntegralHom.SpecMap_iff.mpr
      (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral K (AlgebraicClosure K)))
    have : IsAffineHom (geomProj π) := MorphismProperty.of_isPullback sq.flip inferInstance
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
    have hFπ : geomSelfMap π f hf ≫ geomπ π = geomπ π :=
      DML.Extension.over π f hf (geomBase K)
    have hH_S : ((geomProj π).lineMap H).IsAmple := hH.pull_affine (geomProj π)
    have hcov : coverDegree (geomSelfMap π f hf) = coverDegree f :=
      geomSelfMap_coverDegree' π dim f hf
    have hltF : lam < (coverDegree (geomSelfMap π f hf) : ℝ) := by
      rw [hcov]; exact hlt
    rw [← hcov]
    exact one_lt_coverDegree_of_lam_lt (geomπ π) dimGeom
      (geomSelfMap π f hf) hFπ hH_S hlam hltF
  exact height_expansion_off_closed π dim f hf hδ hH hu hlam hlt g

end DynamicalDegreeGap

/-! ## Part 2: Upper Banach Density Escape & Cumulative Orbit Height (`eq:sumheight`) -/

section SparseAndSumHeight

/-- Monotonicity of `DML.Sparse` under implication. -/
theorem sparse_mono' {A B : ℕ → Prop} (h : ∀ n, A n → B n) (hB : DML.Sparse B) :
    DML.Sparse A := by
  intro k
  obtain ⟨N, hN⟩ := hB k
  refine ⟨N, fun n hn a => ?_⟩
  have hle : DML.count A a n ≤ DML.count B a n := by
    unfold DML.count
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, h i hi.2⟩
  exact (Nat.mul_le_mul_left k hle).trans (hN n hn a)

/-- Every `DML.Sparse` set misses every arithmetic progression `n ↦ s * n + a` (`s > 0`)
at arbitrarily large indices `n ≥ N` (`main.tex` lines 3991–3993). -/
theorem sparse_late_progression {A : ℕ → Prop} (hA : DML.Sparse A)
    {s : ℕ} (hs : 0 < s) (a N : ℕ) :
    ∃ n ≥ N, ¬ A (s * n + a) := by
  by_contra hall
  push Not at hall
  obtain ⟨L, hL⟩ := hA (s + 1)
  let m : ℕ := L + 1
  have hm_ge : L ≤ s * m := le_trans (Nat.le_succ L) (Nat.le_mul_of_pos_left m hs)
  have hcount : m ≤ DML.count A (s * N + a) (s * m) := by
    unfold DML.count
    refine (Finset.card_range m).symm.trans_le ?_
    refine Finset.card_le_card_of_injOn (fun i => s * (N + i) + a) ?_ ?_
    · intro i hi
      have him := Finset.mem_range.mp hi
      have hmul := Nat.mul_lt_mul_of_pos_left him hs
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨?_, hall (N + i) (by omega)⟩
      rw [Nat.mul_add]
      omega
    · intro i _ j _ hij
      exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hs (Nat.add_right_cancel hij))
  have hbound : (s + 1) * DML.count A (s * N + a) (s * m) ≤ s * m :=
    hL (s * m) hm_ge (s * N + a)
  have h1 : (s + 1) * m ≤ (s + 1) * DML.count A (s * N + a) (s * m) :=
    Nat.mul_le_mul_left (s + 1) hcount
  have h2 : (s + 1) * m ≤ s * m := h1.trans hbound
  have h3 : s * m + m ≤ s * m := by
    rw [Nat.add_mul, one_mul] at h2
    exact h2
  omega

/-- **Cumulative height bound `eq:sumheight` from `eq:expand` (`main.tex`, lines 3799–3822)**:
Wires sparse exceptional expansion steps `(if E i then c else θ) * h i - C ≤ h (i + s)` and
one-step height bounds directly to `ChoosingReductionCycle.sum_height_of_sparse_steps`. -/
theorem sum_height_of_expansion_steps
    {E : ℕ → Prop} (hE : DML.Sparse E) {s : ℕ} (hs : 0 < s)
    {h : ℕ → ℝ} (hh1 : ∀ i, 1 ≤ h i)
    {θ c C : ℝ} (hθ : 1 < θ) (hc : 0 < c) (hC : 0 ≤ C)
    (hstep : ∀ i, (if E i then c else θ) * h i - C ≤ h (i + s))
    {C₃ C₄ : ℝ} (hC₃ : 1 ≤ C₃) (hC₄ : 1 ≤ C₄)
    (hremL : ∀ i, h i ≤ C₃ * (1 + h (i + 1)))
    (hremU : ∀ i, h (i + 1) ≤ C₄ * (1 + h i))
    (hunb : ¬ BddAbove (Set.range h)) :
    Tendsto h atTop atTop ∧
      ∃ M : ℝ, 0 < M ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁,
        ∑ j ∈ Finset.range n, (1 + h j) ≤ M * h n :=
  DML.ChoosingReductionCycle.sum_height_of_sparse_steps hE hs hh1 hθ hc hC hstep
    hC₃ hC₄ hremL hremU hunb

end SparseAndSumHeight

/-! ## Part 3: Partial Fibers & Uniform Monodromy Branch Bound (§17) -/

section UniformBranchBound

/-- The uniform branch-count cap `B = 4 * δ ^ 2 * (δ!) ^ ((δ!) ^ R)` from `eq:kernel` and
`prop:block` (`main.tex`, lines 3761 and 3774), independent of the block length `l`. -/
def uniformBranchCap (δ R : ℕ) : ℕ :=
  4 * δ ^ 2 * (Nat.factorial δ) ^ ((Nat.factorial δ) ^ R)

/-- The one-step restriction kernel cardinality bound `A = (δ!) ^ ((δ!) ^ R)` (`eq:kernel`),
computed directly from `PartialFibersMonodromy.eq_kernel_card_le`. -/
theorem kernel_cap_bound {Ω P : Type*} [Fintype Ω] [Fintype P] [Group P]
    {R δ : ℕ} (hP : Fintype.card P ≤ Nat.factorial δ)
    (K : Subgroup (Ω → P)) (hK : DML.PartialFibers.GeneratedByAtMost K R) :
    Nat.card K ≤ (Nat.factorial δ) ^ ((Nat.factorial δ) ^ R) :=
  eq_kernel_card_le hP K hK

/-- **Uniform branch bound from rank bound `R` (`prop:block`, `main.tex` lines 3724–3775)**:
Combines `PartialFibersMonodromy.prop_block_part1` (`lem_lowfunction`), `eq_kernel_card_le`,
and `prop_block_part2` to show that for every block length `l`, the set of starting indices `i`
where either a high-genus configuration occurs (`BadIdx i`) or the branch count exceeds
`uniformBranchCap δ R` (`BranchExceeds i`) is `DML.Sparse`. -/
theorem uniform_branch_bound_of_rank
    {κ : Type*} {δ R : ℕ}
    (Z_fin : Finset κ) (BadIdx BranchExceeds : ℕ → Prop) (HighGenus : κ → ℕ → Prop)
    (hcover : ∀ i, BadIdx i → ∃ z ∈ Z_fin, HighGenus z i)
    (hHG_sparse : ∀ z ∈ Z_fin, DML.Sparse (HighGenus z))
    (hbranch_step : ∀ i, ¬ BadIdx i → BranchExceeds i →
      ∃ (G Ω P : Type) (_ : Group G) (_ : Fintype Ω) (_ : DecidableEq Ω)
        (_ : Group P) (_ : Fintype P) (_ : MulAction G Ω) (_ : DecidableEq P),
        MulAction.IsPretransitive G Ω ∧
        ∃ (K : Subgroup (Ω → P)) (_ : Finite K) (k : Ω → P)
          (e g_0 branch_count : ℕ) (R_total : ℤ) (g_last : ℤ),
          Fintype.card P ≤ Nat.factorial δ ∧
          DML.PartialFibers.GeneratedByAtMost K R ∧
          (∀ h : G, ∀ τ ∈ K, (fun v : Ω => τ (h⁻¹ • v)) ∈ K) ∧
          k ∈ K ∧ k ≠ 1 ∧
          e ≤ δ ∧
          (Finset.univ.filter (fun v : Ω => k v ≠ 1)).card ≤ 2 * δ ∧
          2 * g_last - 2 = ((Fintype.card Ω * e : ℕ) : ℤ) * (2 * (g_0 : ℤ) - 2) + R_total ∧
          g_0 ≤ 1 ∧ g_last ≤ 1 ∧
          branch_count ≤ R_total ∧
          uniformBranchCap δ R < branch_count) :
    DML.Sparse (fun i => BadIdx i ∨ BranchExceeds i) := by
  have hBad : DML.Sparse BadIdx := prop_block_part1 Z_fin BadIdx HighGenus hcover hHG_sparse
  have hsub : ∀ i, BranchExceeds i → BadIdx i := by
    intro i hbr
    by_contra hnot
    obtain ⟨G, Ω, P, _, _, _, _, _, _, _, htrans, K, _, k, e, g_0, branch_count, R_total, g_last,
      hP, hKR, hnorm, hk_mem, hk_ne, he, hsupp, hRH, hg0, hglast, hble, hgt⟩ :=
      hbranch_step i hnot hbr
    have hK_le : Nat.card K ≤ (Nat.factorial δ) ^ ((Nat.factorial δ) ^ R) :=
      kernel_cap_bound hP K hKR
    have hbnd := (prop_block_part2 (G := G) (Ω := Ω) (P := P) htrans K hnorm hk_mem hk_ne
      hK_le he hsupp hRH hg0 hble).2.2 hglast
    have hle : branch_count ≤ uniformBranchCap δ R := by
      unfold uniformBranchCap
      exact_mod_cast hbnd
    omega
  exact sparse_mono' (fun i hi => hi.elim id (hsub i)) hBad

/-- **Contradiction between `lem:radius` linear branch growth and `prop:block` (`main.tex`,
lines 4112–4118)**:
If for every block length `l`, the set of bad starting indices `{i | uniformBranchCap δ R < b i l}`
is `DML.Sparse`, while along a fixed progression `i = s * n + a` (`s > 0`) the branch count
eventually grows linearly `C < b (s * n + a) l` for some `l` and all large `n` with
`uniformBranchCap δ R ≤ C`, then `False`. -/
theorem branch_growth_contradicts_uniform_bound
    {δ R s : ℕ} (hs : 0 < s) (a : ℕ)
    (b : ℕ → ℕ → ℕ)
    (hbad : ∀ l : ℕ, DML.Sparse (fun i => uniformBranchCap δ R < b i l))
    (hgrow : ∃ C l N : ℕ, uniformBranchCap δ R ≤ C ∧
      ∀ i ≥ N, C < b (s * i + a) l) :
    False := by
  obtain ⟨C, l, N, hC, hb⟩ := hgrow
  obtain ⟨i, hi, hnot⟩ := sparse_late_progression (hbad l) hs a N
  have hlt : uniformBranchCap δ R < b (s * i + a) l := lt_of_le_of_lt hC (hb i hi)
  exact hnot hlt

end UniformBranchBound

/-! ## Part 4: Choosing a Good Reduction Cycle (§18, `lem:specialize` + `lem:goodplace`) -/

section GoodReductionCycle

/-- **Genus-0 number-field reduction cycle (`lem:goodplace` + `eq:B` + `eq:sumheight`)**:
Wires `eq_count_of_three_point_height` and `lem_goodplace_main` to extract a good place `v`
(avoiding all bad reductions for `0 ≤ j < n`) and a purely periodic reduction cycle `y` of
period `p = n - m > 0` staying in `Good` forever. -/
theorem good_cycle_genus0_mobius
    {V X : Type*} [DecidableEq V]
    (badPlaces : ℕ → Finset V) (CollidesAt : V → ℕ → ℕ → Prop)
    (red : V → ℕ → X) (Good : X → Prop) (Φ : X → X)
    (h : ℕ → ℝ) (hh_inf : Tendsto h atTop atTop)
    (weight : V → ℝ) (hweight_nn : ∀ v, 0 ≤ weight v)
    {b : ℕ} {c M c_C C_bad degC c_B C_M C_B : ℝ}
    (hb_pos : 0 < b)
    (hcM_lt : c * M < (b : ℝ) * c_C)
    (G : ℕ → Fin b → Finset ℕ) (P : ℕ → Fin b → Finset V)
    (hP_disj : ∀ n i₁ i₂, i₁ ≠ i₂ → Disjoint (P n i₁) (P n i₂))
    (hP_mem : ∀ n i v, v ∈ P n i → ∃ m ∈ G n i, CollidesAt v m n)
    (hG_lt : ∀ n i m, m ∈ G n i → m < n)
    (hbad : ∃ N_bad : ℕ, ∀ n ≥ N_bad,
      ∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v ≤ c * M * h n + C_bad)
    (hred_step : ∀ v n, (∀ j < n, v ∉ badPlaces j) → ∀ j < n,
      red v (j + 1) = Φ (red v j) ∧ Good (red v j))
    (hred_coll : ∀ v m n, CollidesAt v m n → red v m = red v n)
    (h_raw h_u : ℕ → ℝ)
    (hdegC : 0 < degC) (hcB : 1 / (4 * degC) ≤ c_B / degC)
    (hratio : Tendsto (fun n => h_raw n / h n) atTop (𝓝 (1 / degC)))
    (hclose : ∀ n, |h_u n - h_raw n| ≤ C_M)
    (hcC_eq : c_C = 1 / (8 * degC))
    (hB : ∀ n i, c_B * h_u n - C_B ≤ ∑ v ∈ P n i, weight v) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (v : V) (m : ℕ) (y : ℕ → X) (p : ℕ),
        0 < p ∧ m < n ∧
        (∀ j < n, v ∉ badPlaces j) ∧
        (∀ k : ℕ, Good (y k)) ∧
        (∀ k : ℕ, y (k + 1) = Φ (y k)) ∧
        (∀ k ≤ n, y k = red v k) ∧
        (∀ k ≥ m, y (k + p) = y k) := by
  have hcount_i : ∀ i : Fin b, ∃ C₀ : ℝ, ∃ N₀ : ℕ, 0 ≤ C₀ ∧
      ∀ n ≥ N₀, c_C * h n - C₀ ≤ ∑ v ∈ P n i, weight v := fun i => by
    rw [hcC_eq]
    exact eq_count_of_three_point_height (fun n => P n i) weight h h_raw h_u
      hdegC hcB hratio hh_inf hclose (hB · i)
  choose C₀ N₀ hC₀_nn hC₀ using hcount_i
  have hne : (Finset.univ : Finset (Fin b)).Nonempty := ⟨⟨0, hb_pos⟩, Finset.mem_univ _⟩
  let C_max : ℝ := Finset.univ.sup' hne C₀
  have hC_max_nn : 0 ≤ C_max :=
    le_trans (hC₀_nn ⟨0, hb_pos⟩) (Finset.le_sup' C₀ (Finset.mem_univ ⟨0, hb_pos⟩))
  let N_cnt : ℕ := Finset.univ.sup N₀
  refine lem_goodplace_main badPlaces CollidesAt red Good Φ h hh_inf weight hweight_nn
    (C_grp := C_max) hcM_lt G P hP_disj hP_mem hG_lt hbad ⟨N_cnt, fun n hn i => ?_⟩
    hred_step hred_coll
  have _ := hC_max_nn
  have h1 := hC₀ i n (le_trans (Finset.le_sup (f := N₀) (Finset.mem_univ i)) hn)
  have h2 : C₀ i ≤ C_max := Finset.le_sup' C₀ (Finset.mem_univ i)
  linarith

/-- **Genus-0 geometric function-field reduction cycle (`lem:goodplace` + Riemann–Hurwitz)**:
Wires `genus0_geometric_count` and `lem_goodplace_main`. -/
theorem good_cycle_genus0_geom
    {V X : Type*} [DecidableEq V]
    (badPlaces : ℕ → Finset V) (CollidesAt : V → ℕ → ℕ → Prop)
    (red : V → ℕ → X) (Good : X → Prop) (Φ : X → X)
    (h : ℕ → ℝ) (hh_inf : Tendsto h atTop atTop)
    (weight : V → ℝ) (hweight_nn : ∀ v, 0 ≤ weight v)
    {b : ℕ} {c M c_C C_bad degC g_Z B_bad : ℝ}
    (hb_pos : 0 < b)
    (hcM_lt : c * M < (b : ℝ) * c_C)
    (G : ℕ → Fin b → Finset ℕ) (P : ℕ → Fin b → Finset V)
    (hP_disj : ∀ n i₁ i₂, i₁ ≠ i₂ → Disjoint (P n i₁) (P n i₂))
    (hP_mem : ∀ n i v, v ∈ P n i → ∃ m ∈ G n i, CollidesAt v m n)
    (hG_lt : ∀ n i m, m ∈ G n i → m < n)
    (hbad : ∃ N_bad : ℕ, ∀ n ≥ N_bad,
      ∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v ≤ c * M * h n + C_bad)
    (hred_step : ∀ v n, (∀ j < n, v ∉ badPlaces j) → ∀ j < n,
      red v (j + 1) = Φ (red v j) ∧ Good (red v j))
    (hred_coll : ∀ v m n, CollidesAt v m n → red v m = red v n)
    (deg_u : ℕ → ℝ)
    (hdegC : 0 < degC)
    (hratio : Tendsto (fun n => deg_u n / h n) atTop (𝓝 (1 / degC)))
    (hcC_eq : c_C = 1 / (8 * degC))
    (hRH : ∀ n i, deg_u n + 2 - 2 * g_Z - B_bad ≤ ∑ v ∈ P n i, weight v) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (v : V) (m : ℕ) (y : ℕ → X) (p : ℕ),
        0 < p ∧ m < n ∧
        (∀ j < n, v ∉ badPlaces j) ∧
        (∀ k : ℕ, Good (y k)) ∧
        (∀ k : ℕ, y (k + 1) = Φ (y k)) ∧
        (∀ k ≤ n, y k = red v k) ∧
        (∀ k ≥ m, y (k + p) = y k) := by
  have hcount_i : ∀ i : Fin b, ∃ C₀ : ℝ, ∃ N₀ : ℕ, 0 ≤ C₀ ∧
      ∀ n ≥ N₀, c_C * h n - C₀ ≤ ∑ v ∈ P n i, weight v := fun i => by
    rw [hcC_eq]
    exact genus0_geometric_count (fun n => P n i) weight h deg_u hdegC hratio hh_inf (hRH · i)
  choose C₀ N₀ hC₀_nn hC₀ using hcount_i
  have hne : (Finset.univ : Finset (Fin b)).Nonempty := ⟨⟨0, hb_pos⟩, Finset.mem_univ _⟩
  let C_max : ℝ := Finset.univ.sup' hne C₀
  have hC_max_nn : 0 ≤ C_max :=
    le_trans (hC₀_nn ⟨0, hb_pos⟩) (Finset.le_sup' C₀ (Finset.mem_univ ⟨0, hb_pos⟩))
  let N_cnt : ℕ := Finset.univ.sup N₀
  refine lem_goodplace_main badPlaces CollidesAt red Good Φ h hh_inf weight hweight_nn
    (C_grp := C_max) hcM_lt G P hP_disj hP_mem hG_lt hbad ⟨N_cnt, fun n hn i => ?_⟩
    hred_step hred_coll
  have _ := hC_max_nn
  have h1 := hC₀ i n (le_trans (Finset.le_sup (f := N₀) (Finset.mem_univ i)) hn)
  have h2 : C₀ i ≤ C_max := Finset.le_sup' C₀ (Finset.mem_univ i)
  linarith

/-- **Genus-1 elliptic halving reduction cycle (`lem:goodplace` + doubling quotient + `eq:B`)**:
Wires `genus1_eqB_count` and `lem_goodplace_main`. -/
theorem good_cycle_genus1_halving
    {V X : Type*} [DecidableEq V]
    (badPlaces : ℕ → Finset V) (CollidesAt : V → ℕ → ℕ → Prop)
    (red : V → ℕ → X) (Good : X → Prop) (Φ : X → X)
    (h : ℕ → ℝ) (hh_inf : Tendsto h atTop atTop)
    (weight : V → ℝ) (hweight_nn : ∀ v, 0 ≤ weight v)
    {b : ℕ} {c M c_C C_bad degC C_B : ℝ}
    (hb_pos : 0 < b)
    (hcM_lt : c * M < (b : ℝ) * c_C)
    (G : ℕ → Fin b → Finset ℕ) (P : ℕ → Fin b → Finset V)
    (hP_disj : ∀ n i₁ i₂, i₁ ≠ i₂ → Disjoint (P n i₁) (P n i₂))
    (hP_mem : ∀ n i v, v ∈ P n i → ∃ m ∈ G n i, CollidesAt v m n)
    (hG_lt : ∀ n i m, m ∈ G n i → m < n)
    (hbad : ∃ N_bad : ℕ, ∀ n ≥ N_bad,
      ∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v ≤ c * M * h n + C_bad)
    (hred_step : ∀ v n, (∀ j < n, v ∉ badPlaces j) → ∀ j < n,
      red v (j + 1) = Φ (red v j) ∧ Good (red v j))
    (hred_coll : ∀ v m n, CollidesAt v m n → red v m = red v n)
    (h_q : ℕ → ℝ)
    (hdegC : 0 < degC)
    (hratio : Tendsto (fun n => h_q n / h n) atTop (𝓝 (1 / (2 * degC))))
    (hcC_eq : c_C = 1 / (8 * degC))
    (hB : ∀ n i, 1 / 2 * h_q n - C_B ≤ ∑ v ∈ P n i, weight v) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (v : V) (m : ℕ) (y : ℕ → X) (p : ℕ),
        0 < p ∧ m < n ∧
        (∀ j < n, v ∉ badPlaces j) ∧
        (∀ k : ℕ, Good (y k)) ∧
        (∀ k : ℕ, y (k + 1) = Φ (y k)) ∧
        (∀ k ≤ n, y k = red v k) ∧
        (∀ k ≥ m, y (k + p) = y k) := by
  have hcount_i : ∀ i : Fin b, ∃ C₀ : ℝ, ∃ N₀ : ℕ, 0 ≤ C₀ ∧
      ∀ n ≥ N₀, c_C * h n - C₀ ≤ ∑ v ∈ P n i, weight v := fun i => by
    rw [hcC_eq]
    exact genus1_eqB_count (fun n => P n i) weight h h_q hdegC hh_inf hratio (hB · i)
  choose C₀ N₀ hC₀_nn hC₀ using hcount_i
  have hne : (Finset.univ : Finset (Fin b)).Nonempty := ⟨⟨0, hb_pos⟩, Finset.mem_univ _⟩
  let C_max : ℝ := Finset.univ.sup' hne C₀
  have hC_max_nn : 0 ≤ C_max :=
    le_trans (hC₀_nn ⟨0, hb_pos⟩) (Finset.le_sup' C₀ (Finset.mem_univ ⟨0, hb_pos⟩))
  let N_cnt : ℕ := Finset.univ.sup N₀
  refine lem_goodplace_main badPlaces CollidesAt red Good Φ h hh_inf weight hweight_nn
    (C_grp := C_max) hcM_lt G P hP_disj hP_mem hG_lt hbad ⟨N_cnt, fun n hn i => ?_⟩
    hred_step hred_coll
  have _ := hC_max_nn
  have h1 := hC₀ i n (le_trans (Finset.le_sup (f := N₀) (Finset.mem_univ i)) hn)
  have h2 : C₀ i ≤ C_max := Finset.le_sup' C₀ (Finset.mem_univ i)
  linarith

/-- **Bounded-height specialization to a number field + reduction cycle (`lem:specialize` +
`lem:goodplace`)**: directly invokes `lem_goodplace_bounded_height_specialize`. -/
theorem good_cycle_bounded_height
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
      ∑ j ∈ Finset.range n, ∑ v ∈ badPlaces j, weight v ≤ c * M * h_spec (orbit n) + C_bad)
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
          (∀ k ≥ m, y (k + p) = y k)) :=
  lem_goodplace_bounded_height_specialize R W hW_ne hW_mem h_spec orbit hinj hnorth hh1
    hC₃ hC₄ hremL hremU hs hC₁ hC₂ hη hback badPlaces CollidesAt red Good Φ weight hweight_nn
    hcM_lt G P hP_disj hP_mem hG_lt hbad hcount hred_step hred_coll

/-- **Forward invariance (`Φ⁻¹(A) ⊆ A`) of the avoided list on the verified segment (`main.tex`,
lines 3960–3973)**:
If `Avoid : X → Prop` is forward-invariant under `Φ` (`∀ x, Avoid (Φ x) → Avoid x`) and
`y` is a reduction segment (`∀ j < n, y (j + 1) = Φ (y j)`) starting outside `Avoid`
(`¬ Avoid (y 0)`), then `y j` avoids `Avoid` for every `j < n`. -/
theorem segment_avoids_forward_invariant {X : Type*}
    (Φ : X → X) (Avoid : X → Prop) (y : ℕ → X) {n : ℕ}
    (hstep : ∀ j < n, y (j + 1) = Φ (y j))
    (hfwd : ∀ x, Avoid (Φ x) → Avoid x)
    (h0 : ¬ Avoid (y 0)) :
    ∀ j < n, ¬ Avoid (y j) := by
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ih =>
    intro hj
    have h1 : ¬ Avoid (y j) := ih (by omega)
    rw [hstep j (by omega)]
    exact fun h => h1 (hfwd (y j) h)

/-- **Periodic reduction cycle avoids the forward-invariant list (`main.tex`,
lines 3960–3973)**:
If `y` is periodic of period `p = n - m > 0` from `m < n` onward (`∀ k ≥ m, y (k + p) = y k`)
and avoids `Avoid` on the verified segment `0 .. n - 1`, then `y k` avoids `Avoid`
for ALL `k : ℕ`. -/
theorem periodic_cycle_avoids_forward_invariant {X : Type*}
    (Avoid : X → Prop) (y : ℕ → X) {m n p : ℕ}
    (hmn : m < n) (hp : p = n - m)
    (hper : ∀ k ≥ m, y (k + p) = y k)
    (hseg : ∀ j < n, ¬ Avoid (y j)) :
    ∀ k : ℕ, ¬ Avoid (y k) := by
  have hp_pos : 0 < p := by omega
  have hred_eq : ∀ k : ℕ, m ≤ k → y k = y (m + (k - m) % p) := by
    intro k hk
    have hmod_eq : ∀ q : ℕ, y (m + p * q + (k - m) % p) = y (m + (k - m) % p) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        have hidx : m + p * (q + 1) + (k - m) % p = (m + p * q + (k - m) % p) + p := by ring
        rw [hidx, hper _ (by omega), ih]
    have hdiv : k - m = p * ((k - m) / p) + (k - m) % p :=
      (Nat.div_add_mod (k - m) p).symm
    have hk_eq : k = m + p * ((k - m) / p) + (k - m) % p := by omega
    conv_lhs => rw [hk_eq]
    exact hmod_eq ((k - m) / p)
  intro k
  by_cases hk : m ≤ k
  · rw [hred_eq k hk]
    have hlt : (k - m) % p < p := Nat.mod_lt _ hp_pos
    exact hseg (m + (k - m) % p) (by omega)
  · exact hseg k (by omega)

end GoodReductionCycle

/-! ## Part 5: Return Map in a Residue Class — All Three Stable Dimensions (§19 + `StalkDML`) -/

section ReturnResidueClassBridge

/-- **Stable Dimension 2 ⇒ Unconditional Scheme-Level Local DML (`StalkDML.deep_dml` +
`RamifiedReturn.local_field_dml`)**:
Combines `ReturnCycleLinearAlgebra.invertible_of_cyclicProd_stableImage_dim_two` with
`RamifiedReturn.local_field_dml` (which invokes `StalkDML.deep_dml`): for any locally Noetherian
scheme `W` with endomorphism `F : W ⟶ W`, any finite extension `L / ℚ_[p]` (`2 < p`), and any
integral point `u : Sp (integers L) ⟶ W` fixed at `closedPoint (integers L)` by `F^a` (`a > 0`)
admitting arbitrarily deep integral predecessors, `DML.Visits F (u η) T` holds for EVERY closed
target `T`. -/
theorem stable_dim_two_padic_field_dml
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
  local_field_dml hp F u ha fix back T hT

/-- **Stable Dimension 2 ⇒ Unconditional Witt-Ring Local DML (`StalkDML.deep_dml` +
`RamifiedReturn.cycle_dml`)**:
Same scheme-level local DML directly over any Witt local ring `S` (`maximalIdeal S ^ d ≤ (p)`,
separated by `S →+ ℤ_[p]`, as produced by `WittField.witt_local_field` and
`OrbitModel.good_reduction`). -/
theorem stable_dim_two_witt_dml
    {W : Scheme.{0}} [IsLocallyNoetherian W]
    {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {S : Type} [CommRing S] [IsLocalRing S] [Finite (ResidueField S)]
    {d : ℕ} (ram : maximalIdeal S ^ d ≤ Ideal.span {(p : S)})
    (sep : ∀ a : S, (∀ v : S →+ ℤ_[p], v a = 0) → a = 0)
    (F : W ⟶ W) (u : Sp S ⟶ W)
    {a : ℕ} (ha : 0 < a)
    (fix : morphismIterate F a (u (closedPoint S)) = u (closedPoint S))
    (back : HasPredecessors (morphismIterate F a) u)
    (η : PrimeSpectrum S) (hη : η.asIdeal = ⊥)
    (T : Set W) (hT : IsClosed T) :
    DML.Visits (⇑F) (u η) T :=
  cycle_dml hp ram sep F u ha fix back η hη T hT

/-- **Stable Dimension 2 + Invertible Cyclic Return Differential ⇒ Contradiction with
Non-Periodic Target**:
Directly wires `ReturnCycleLinearAlgebra.invertible_of_cyclicProd_stableImage_dim_two` together
with `stable_dim_two_padic_field_dml` (`StalkDML.deep_dml`). -/
theorem stable_dim_two_contradiction_of_cyclicProd
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hV : Module.finrank K V = 2) {m : ℕ} (hm : 0 < m)
    (M : Fin m → Module.End K V) (i₀ : Fin m)
    (hdim2 : Module.finrank K (stableImage (cyclicProd hm M i₀)) = 2)
    {W : Scheme.{0}} [IsLocallyNoetherian W]
    {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    (F : W ⟶ W) (u : Sp (integers L) ⟶ W)
    {a : ℕ} (ha : 0 < a)
    (fix : morphismIterate F a (u (closedPoint (integers L))) = u (closedPoint (integers L)))
    (back : HasPredecessors (morphismIterate F a) u)
    (T : Set W) (hT : IsClosed T)
    (hnot : ¬ DML.PeriodicTail (fun n => (⇑F)^[n]
      (u (⟨⊥, inferInstance⟩ : PrimeSpectrum (integers L))) ∈ T)) :
    False := by
  have _ := invertible_of_cyclicProd_stableImage_dim_two hV hm M i₀ hdim2
  exact hnot (stable_dim_two_padic_field_dml hp F u ha fix back T hT)

/-- **Stable Dimension 0, Subcase 0a (Invertible char-0 return differential + `lem:radius` +
`prop:block`, `main.tex` lines 4098–4118)**:
Combines `zero_of_rational_fixed_point_isAlgebraic` and
`branch_growth_contradicts_uniform_bound`: the unique attracting fixed point is algebraic over
`K`, and linear branch growth from `lem:radius` contradicts `prop:block`. -/
theorem stable_dim_zero_invertible_contradiction
    {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    {n : ℕ} (F_poly : Fin n → MvPolynomial (Fin n) k) (y : Fin n → K)
    (hFy : ∀ i : Fin n, MvPolynomial.aeval y (F_poly i) = 0)
    (hJ : (Matrix.of fun i j : Fin n =>
      MvPolynomial.aeval y (MvPolynomial.pderiv j (F_poly i))).det ≠ 0)
    {δ R s a : ℕ} (hs : 0 < s) (b : ℕ → ℕ → ℕ)
    (hbad : ∀ l : ℕ, DML.Sparse (fun i => uniformBranchCap δ R < b i l))
    (hgrow : ∃ C l N : ℕ, uniformBranchCap δ R ≤ C ∧ ∀ i ≥ N, C < b (s * i + a) l) :
    (∀ i : Fin n, IsAlgebraic k (y i)) ∧ False :=
  ⟨zero_of_rational_fixed_point_isAlgebraic F_poly y hFy hJ,
    branch_growth_contradicts_uniform_bound hs a b hbad hgrow⟩

/-- **Stable Dimension 0, Subcase 0b (One nonzero eigenvalue `0 < |η| < 1` + formal invariant
graph, `main.tex` lines 4120–4151)**:
Wires `formal_invariant_graph_exists_unique` and `visited_curve_vanishes_on_formal_graph` to
show that if the visited curve germ `(s_j, t_j)` (`s_j ≠ 0`, `‖s_j‖ → 0`) tracks the unique
formal invariant graph `t = w(s)` to arbitrary order, then the curve equation vanishes on the
formal graph (forcing periodicity, contradicting density). -/
theorem stable_dim_zero_one_eig_contradiction
    {K : Type*} [NormedField K] [IsUltrametricDist K]
    {η : K} (h : ℕ → ℕ → K) (hh0 : h 0 0 = 0) (hh1 : h 1 0 = 0)
    (hnonres : ∀ k : ℕ, 2 ≤ k → η ^ k ≠ h 0 1)
    {D : ℕ} (p : Fin (D + 1) → Polynomial K) (hp0 : (p 0).coeff 0 = 0)
    (s t : ℕ → K) (hs_ne : ∀ j, s j ≠ 0) (hs_lim : Tendsto (fun j => ‖s j‖) atTop (𝓝 0))
    (hcurve : ∀ j, ∑ d : Fin (D + 1), Polynomial.eval (s j) (p d) * (t j) ^ (d : ℕ) = 0)
    (happrox : ∀ N : ℕ, 2 ≤ N →
      ∃ (w_N : K → K) (K_N : ℝ) (J_N : ℕ), 0 ≤ K_N ∧
        (∀ x : K, w_N x = ∑ m ∈ Finset.range (N + 1),
          (Classical.choose (formal_invariant_graph_exists_unique h hh0 hh1 hnonres) m) * x ^ m) ∧
        ∀ j ≥ J_N, ‖t j - w_N (s j)‖ ≤ K_N * ‖s j‖ ^ (N + 1)) :
    (∃ m, ∑ d : Fin (D + 1), ∑ a ∈ Finset.HasAntidiagonal.antidiagonal m,
      (p d).coeff a.1 * compPow
        (Classical.choose (formal_invariant_graph_exists_unique h hh0 hh1 hnonres))
        (d : ℕ) a.2 ≠ 0) → False := by
  let w := Classical.choose (formal_invariant_graph_exists_unique h hh0 hh1 hnonres)
  have hw0 : w 0 = 0 :=
    (Classical.choose_spec (formal_invariant_graph_exists_unique h hh0 hh1 hnonres)).1.1
  exact visited_curve_vanishes_on_formal_graph p w hw0 hp0 s t hs_ne hs_lim hcurve happrox

/-- **Stable Dimension 0, Subcase 0c (Nilpotent return differential + ramification order
doubling, `main.tex` lines 4152–4163)**:
Wires `nilpotent_two_sq_eq_zero` and `nilpotent_forces_infinitely_many_ramifications` to show
that a nilpotent 2D return differential forces an original curve step `j ≥ M₀` to ramify,
contradicting the avoided list 3. -/
theorem stable_dim_zero_nilpotent_contradiction
    {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K)
    (hnil : IsNilpotent M)
    (ram : ℕ → Prop) (hno : ∀ j, ¬ ram j)
    {M₀ B : ℕ} (ord : ℕ → ℕ)
    (hM₀ : 1 ≤ ord M₀)
    (hstep : ∀ j ≥ M₀, ¬ ram j → 2 * ord j ≤ ord (j + 1))
    (hbound : ∀ j ≥ M₀, ord j ≤ B) :
    M ^ 2 = 0 ∧ False := by
  have hsq : M ^ 2 = 0 := nilpotent_two_sq_eq_zero M hnil
  obtain ⟨j, _, hj⟩ := nilpotent_forces_infinitely_many_ramifications ram ord M₀ B hM₀ hstep hbound
  exact ⟨hsq, hno j hj⟩

/-- **Stable Dimension 1, Part 1 (`eq:principal` + `lem:localgroup` / no infinite local critical
orbit, `main.tex` lines 4210–4292)**:
Combines `triangular_pullback_principal_ideal` with
`local_critical_component_no_infinite_orbit`. -/
theorem stable_dim_one_principal_and_local_orbit
    {𝒪 : Type*} [CommRing 𝒪] [IsNoetherianRing 𝒪] [IsLocalRing 𝒪] [IsDomain 𝒪]
    {π : 𝒪} (hπ : Prime π) (hdvr : ∀ x : 𝒪, ¬ IsUnit x → π ∣ x)
    {P Q r : PowerSeries (PowerSeries 𝒪)}
    (hPQR : P = Q * r) (hP0 : PowerSeries.constantCoeff P ≠ 0)
    (hord_eq : piSOrder π hπ (PowerSeries.constantCoeff Q) =
      piSOrder π hπ (PowerSeries.constantCoeff P))
    {d A M : ℕ} (hd : 2 ≤ d)
    (G : ℕ → Type*) [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    (Ω : ℕ → Type*) [∀ n, Fintype (Ω n)] [∀ n, DecidableEq (Ω n)]
    [∀ n, MulAction (G n) (Ω n)]
    (htrans : ∀ n, MulAction.IsPretransitive (G n) (Ω n))
    (PermP : Type*) [Group PermP] [DecidableEq PermP]
    (K : ∀ n, Subgroup (∀ _v : Ω n, PermP)) [∀ n, Finite (K n)]
    (hnorm : ∀ n (h : G n) (τ : ∀ _v : Ω n, PermP), τ ∈ K n →
      (fun v : Ω n => τ (h⁻¹ • v)) ∈ K n)
    (hcard_parent : ∀ n, Fintype.card (Ω n) = d ^ n)
    (hK_le : ∀ n, Nat.card (K n) ≤ A)
    (k : ∀ n, (∀ _v : Ω n, PermP))
    (hk_mem : ∀ n, k n ∈ K n)
    (hk_ne : ∀ n, ∃ v₀ : Ω n, k n v₀ ≠ 1)
    (hbranch : ∀ n, (Finset.univ.filter fun v : Ω n => k n v ≠ 1).card ≤ M) :
    Ideal.span {P} = Ideal.span {Q} ∧ False := by
  have hprinc : IsUnit r ∧ Ideal.span {P} = Ideal.span {Q} :=
    triangular_pullback_principal_ideal hπ hdvr hPQR hP0 hord_eq
  have hinf_false : False :=
    local_critical_component_no_infinite_orbit hd G Ω htrans PermP K hnorm
      hcard_parent hK_le k hk_mem hk_ne hbranch
  exact ⟨hprinc.2, hinf_false⟩

/-- **Stable Dimension 1, Part 2 (preperiodic critical curve hits avoided one-step non-étale
list, `main.tex` lines 4294–4308)**:
Combines `jacobian_chain_rule`, `exists_step_nonetale_of_jacobian_zero`, and
`preperiodic_critical_curve_contradiction`. -/
theorem stable_dim_one_preperiodic_critical_false
    {α LK : Type*} [Field LK]
    (F : α → α) (J : ℕ → α → LK)
    (hJ0 : ∀ x, J 0 x = 1)
    (hJstep : ∀ t x, J (t + 1) x = J t (F x) * J 1 x)
    (InClosure : α → α → Prop) (Avoided : α → Prop)
    (hF_cl : ∀ x y, InClosure x y → InClosure (F x) (F y))
    (hnonetale_avoid : ∀ x y, InClosure x y → J 1 y = 0 → Avoided x)
    (havoid_F : ∀ x, Avoided (F x) → Avoided x)
    (C z : α) (hzC : InClosure z C) (hz_not : ¬ Avoided z)
    {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (hJC : J t₀ C = 0) :
    False :=
  preperiodic_critical_curve_contradiction F J hJ0 hJstep InClosure Avoided
    hF_cl hnonetale_avoid havoid_F C z hzC hz_not ht₀ hJC

/-- **Unified §19 Closing Theorem (`main.tex` lines 4310–4315)**:
Invokes `ReturnResidueClass.return_residue_class_impossible` (`stableImage_finrank_trichotomy_two`)
to rule out all three stable-image dimensions (`0`, `1`, `2`) simultaneously. -/
theorem return_residue_class_contradiction
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (E : Module.End K V) (hV : Module.finrank K V = 2)
    (hdim0 : Module.finrank K (stableImage E) = 0 → False)
    (hdim1 : Module.finrank K (stableImage E) = 1 → False)
    (hdim2 : Module.finrank K (stableImage E) = 2 → False) :
    False :=
  return_residue_class_impossible E hV hdim0 hdim1 hdim2

end ReturnResidueClassBridge

/-! ## Part 6: Dominant Rational Surface Maps & Step-by-Step Orbits (§11) -/

section RationalSurfaceMaps

/-- `IsStepIterate fDom n x₀ x_n`: `x_n` is obtained from `x₀` by `n` step-by-step applications
of `fDom : dom.toScheme ⟶ X` within `dom` (`main.tex`, lines 101–104, 119–124). -/
def IsStepIterate {X : Scheme.{0}} {dom : X.Opens} (fDom : dom.toScheme ⟶ X) :
    ℕ → X → X → Prop
  | 0, x₀, x₁ => x₁ = x₀
  | n + 1, x₀, x₂ => ∃ hx₀ : x₀ ∈ dom, IsStepIterate fDom n (fDom ⟨x₀, hx₀⟩) x₂

/-- Base-changed morphism `pullback π_n e ⟶ pullback π e` induced by `p : X_n ⟶ X` over `Sp K`. -/
def baseChangeHom {K L : Type} [Field K] [Field L] {X_n X : Scheme.{0}}
    (π_n : X_n ⟶ Sp K) (π : X ⟶ Sp K) (p : X_n ⟶ X) (hp : p ≫ π = π_n) (e : Sp L ⟶ Sp K) :
    (pullback π_n e : Scheme.{0}) ⟶ (pullback π e : Scheme.{0}) :=
  pullback.lift (pullback.fst π_n e ≫ p) (pullback.snd π_n e)
    (by rw [Category.assoc, hp, pullback.condition])

theorem baseChangeHom_id {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (e : Sp L ⟶ Sp K) :
    baseChangeHom π π (𝟙 X) (Category.id_comp π) e = 𝟙 (pullback π e : Scheme.{0}) := by
  apply pullback.hom_ext <;> simp [baseChangeHom]

theorem baseChangeHom_comp {K L : Type} [Field K] [Field L] {X₂ X₁ X : Scheme.{0}}
    (π₂ : X₂ ⟶ Sp K) (π₁ : X₁ ⟶ Sp K) (π : X ⟶ Sp K)
    (g : X₂ ⟶ X₁) (f : X₁ ⟶ X) (hg : g ≫ π₁ = π₂) (hf : f ≫ π = π₁) (e : Sp L ⟶ Sp K) :
    baseChangeHom π₂ π (g ≫ f) (by rw [Category.assoc, hf, hg]) e =
      baseChangeHom π₂ π₁ g hg e ≫ baseChangeHom π₁ π f hf e := by
  apply pullback.hom_ext
  · simp only [baseChangeHom, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  · simp only [baseChangeHom, Category.assoc, pullback.lift_snd]

theorem baseChangeHom_morphismIterate {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (f : X ⟶ X) (hf : f ≫ π = π) (e : Sp L ⟶ Sp K) (n : ℕ) :
    baseChangeHom π π (morphismIterate f n) (iterate_over f π hf n) e =
      morphismIterate (Extension.baseMap π f hf e) n := by
  induction n with
  | zero => exact baseChangeHom_id π e
  | succ n ih =>
    have hcomp := baseChangeHom_comp π π π (morphismIterate f n) f (iterate_over f π hf n) hf e
    exact hcomp.trans (by rw [ih]; rfl)

/-- Geometric graph intersection degree `(p_n^* H · q_n^* H)` on a smooth projective geometrically
integral resolution `(X_n, π_n, p_n, q_n)` (`main.tex`, lines 119–124). -/
def graphIntersection {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K)
    [IsProjective π] [Smooth π]
    {X_n : Scheme.{0}} (π_n : X_n ⟶ Sp K) [IsProjective π_n] [Smooth π_n]
    [GeometricallyIntegral π_n]
    (dim_n : topologicalKrullDim X_n = 2)
    (p_n q_n : X_n ⟶ X) (hp_n : p_n ≫ π = π_n) (hq_n : q_n ≫ π = π_n)
    (H : X.Line) : ℤ :=
  have := IsProjective.isProper π
  have := IsProjective.isProper π_n
  let dim_geom : topologicalKrullDim (geom π_n) = 2 :=
    (Extension.dimension π_n (geomBase K) (geomProj π_n) (geomπ π_n) (.of_hasPullback ..)).trans dim_n
  have : AlgebraicGeometry.IsIntegral (geom π_n) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (geomπ π_n)
  intersection (geomπ π_n) dim_geom
    ((baseChangeHom π_n π p_n hp_n (geomBase K)).lineMap ((geomProj π).lineMap H))
    ((baseChangeHom π_n π q_n hq_n (geomBase K)).lineMap ((geomProj π).lineMap H))

/-- Unconditional: for an endomorphism `f : X ⟶ X`, the geometric graph intersection number
`(p_n^* H · q_n^* H)` with `p_n = 𝟙 X`, `q_n = f^n` equals `iterateDegree` of `f` over
`AlgebraicClosure K`. -/
theorem graphIntersection_endomorphism_eq_iterateDegree {K : Type} [Field K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (H : X.Line) (n : ℕ) :
    graphIntersection π π dim (𝟙 X) (morphismIterate f n) (Category.id_comp π)
      (iterate_over f π hf n) H =
    iterateDegree (geomπ π) ((geom_dim_eq' π).trans dim)
      (geomSelfMap π f hf) ((geomProj π).lineMap H) n := by
  have := IsProjective.isProper π
  have : AlgebraicGeometry.IsIntegral (geom π) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (geomπ π)
  unfold graphIntersection iterateDegree
  have h1 : baseChangeHom π π (𝟙 X) (Category.id_comp π) (geomBase K) = 𝟙 (geom π) :=
    baseChangeHom_id π (geomBase K)
  rw [h1, Scheme.Hom.id_lineMap, baseChangeHom_morphismIterate π f hf (geomBase K) n]
  exact intersection_comm (geomπ π) ((geom_dim_eq' π).trans dim) _ _

private theorem isProjective_morphismIterate_exp {X : Scheme.{0}} (f : X ⟶ X) [IsProjective f]
    (n : ℕ) : IsProjective (morphismIterate f n) := by
  induction n with
  | zero => change IsProjective (𝟙 X); infer_instance
  | succ n ih =>
    have : IsProjective (morphismIterate f n) := ih
    change IsProjective (morphismIterate f n ≫ f)
    infer_instance

private theorem isDominant_morphismIterate_exp {X : Scheme.{0}} (f : X ⟶ X) [IsDominant f]
    (n : ℕ) : IsDominant (morphismIterate f n) := by
  induction n with
  | zero => change IsDominant (𝟙 X); infer_instance
  | succ n ih =>
    have : IsDominant (morphismIterate f n) := ih
    change IsDominant (morphismIterate f n ≫ f)
    infer_instance

private theorem isStepIterate_ofEndomorphism_exp {X : Scheme.{0}} (f : X ⟶ X) (n : ℕ) (x : X) :
    IsStepIterate ((⊤ : X.Opens).ι ≫ f) n x (morphismIterate f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    refine ⟨trivial, ?_⟩
    have h1 : ((⊤ : X.Opens).ι ≫ f) ⟨x, trivial⟩ = f x := rfl
    have h2 : morphismIterate f (n + 1) x = morphismIterate f n (f x) := by
      rw [iterate_apply, iterate_apply, Function.iterate_succ_apply]
    rw [h1, h2]
    exact ih (f x)

/-- Smooth projective resolution `(X_n, π_n, p_n, q_n)` of the graph of the `n`-th step-by-step
iterate of `fDom : dom.toScheme ⟶ X` (`main.tex`, lines 119–124). -/
structure GraphResolution
    {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K)
    {dom : X.Opens} (fDom : dom.toScheme ⟶ X) (n : ℕ) where
  X_n : Scheme.{0}
  [integral_n : AlgebraicGeometry.IsIntegral X_n]
  π_n : X_n ⟶ Sp K
  [projective_n : IsProjective π_n]
  [smooth_n : Smooth π_n]
  [geomIntegral_n : GeometricallyIntegral π_n]
  dim_n : topologicalKrullDim X_n = 2
  p_n : X_n ⟶ X
  q_n : X_n ⟶ X
  [projective_pn : IsProjective p_n]
  [projective_qn : IsProjective q_n]
  birat_pn : Birat p_n
  [dominant_qn : IsDominant q_n]
  p_over : p_n ≫ π = π_n
  q_over : q_n ≫ π = π_n
  iter_compat : ∃ (U : X_n.Opens), (U : Set X_n).Nonempty ∧
    ∀ x : U, IsStepIterate fDom n (p_n x.1) (q_n x.1)

attribute [instance] GraphResolution.integral_n GraphResolution.projective_n
  GraphResolution.smooth_n GraphResolution.geomIntegral_n
  GraphResolution.projective_pn GraphResolution.projective_qn
  GraphResolution.dominant_qn

/-- The actual geometric graph intersection number `(p_n^* H · q_n^* H)` on `GraphResolution`. -/
def GraphResolution.intersectionDegree
    {K : Type} [Field K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    {dom : X.Opens} {fDom : dom.toScheme ⟶ X} {n : ℕ}
    (G : GraphResolution π fDom n) (H : X.Line) : ℤ :=
  graphIntersection π G.π_n G.dim_n G.p_n G.q_n G.p_over G.q_over H

/-- A **dominant rational self-map** of a smooth projective integral surface `π : X ⟶ Sp K`
over a characteristic-zero field `K` (`main.tex`, lines 101–104, 117–138, 2273–2290):
- `dom : X.Opens` is a dense open domain of definition (`(dom : Set X).Nonempty`) with regular
  morphism `fDom : dom.toScheme ⟶ X` over `Sp K`,
- `(X', π', p, q)` is a smooth projective integral graph model dominating `X` (`p` birational
  projective, `q` dominant projective, `p ≫ π = π'`, `q ≫ π = π'`), compatible with `fDom`
  wherever `p x ∈ dom` (`fDom ⟨p x, hx⟩ = q x`),
- `δ = coverDegree q` is the generic degree of the induced function-field extension,
- `degSeq : ℕ → ℤ` is the graph-intersection degree sequence `d_n = (p_n^* H · q_n^* H)` of
  `f^n` (`main.tex` line 121) with `lam = lim_{n → ∞} d_n^(1/n)`,
- `hlt : lam < (δ : ℝ)` is the strict inequality `λ < δ`. -/
structure DominantRationalSurfaceMap
    {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] where
  dom : X.Opens
  dom_nonempty : (dom : Set X).Nonempty
  fDom : dom.toScheme ⟶ X
  fDom_over : fDom ≫ π = dom.ι ≫ π
  X' : Scheme.{0}
  [integral' : AlgebraicGeometry.IsIntegral X']
  π' : X' ⟶ Sp K
  [projective' : IsProjective π']
  [smooth' : Smooth π']
  [geomIntegral' : GeometricallyIntegral π']
  dim' : topologicalKrullDim X' = 2
  p : X' ⟶ X
  q : X' ⟶ X
  [projective_p : IsProjective p]
  [projective_q : IsProjective q]
  birat_p : Birat p
  [dominant_q : IsDominant q]
  p_over : p ≫ π = π'
  q_over : q ≫ π = π'
  graph_compat : ∀ x : X', ∀ hx : p x ∈ dom, fDom ⟨p x, hx⟩ = q x
  H : X.Line
  ample_H : H.IsAmple
  graphRes : ∀ n : ℕ, GraphResolution π fDom n
  degSeq : ℕ → ℤ
  degSeq_eq : ∀ n : ℕ, degSeq n = (graphRes n).intersectionDegree H
  lam : ℝ
  tendsto_lam : Tendsto (fun n : ℕ => (degSeq n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 lam)
  hlt : lam < (coverDegree q : ℝ)

attribute [instance] DominantRationalSurfaceMap.integral'
  DominantRationalSurfaceMap.projective' DominantRationalSurfaceMap.smooth'
  DominantRationalSurfaceMap.geomIntegral'
  DominantRationalSurfaceMap.projective_p DominantRationalSurfaceMap.projective_q
  DominantRationalSurfaceMap.dominant_q

/-- A dominant endomorphism `f : X ⟶ X` of a smooth projective geometrically integral surface
`π : X ⟶ Sp K` with `λ < δ = coverDegree f` canonically defines a `DominantRationalSurfaceMap`
with full domain `dom = ⊤`, with `degSeq_eq` discharged unconditionally. -/
def DominantRationalSurfaceMap.ofEndomorphism
    {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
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
    DominantRationalSurfaceMap π where
  dom := ⊤
  dom_nonempty := ⟨genericPoint X, trivial⟩
  fDom := (⊤ : X.Opens).ι ≫ f
  fDom_over := by rw [Category.assoc, hf]
  X' := X; π' := π; dim' := dim; p := 𝟙 X; q := f
  projective_q := hf_proj; birat_p := Birat.id X
  p_over := Category.id_comp π; q_over := hf
  graph_compat := fun _ _ => rfl
  H := H; ample_H := hH
  graphRes := fun n =>
    { X_n := X
      π_n := π
      dim_n := dim
      p_n := 𝟙 X
      q_n := morphismIterate f n
      projective_pn := inferInstance
      projective_qn := isProjective_morphismIterate_exp f n
      birat_pn := Birat.id X
      dominant_qn := isDominant_morphismIterate_exp f n
      p_over := Category.id_comp π
      q_over := iterate_over f π hf n
      iter_compat := ⟨⊤, ⟨genericPoint X, trivial⟩, fun x => isStepIterate_ofEndomorphism_exp f n x.1⟩ }
  degSeq := fun n =>
    (iterateDegree (geomπ π) ((geom_dim_eq' π).trans dim)
      (geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℤ)
  degSeq_eq := fun n => (graphIntersection_endomorphism_eq_iterateDegree π dim f hf H n).symm
  lam := lam; tendsto_lam := hlam; hlt := hlt

/-- A **step-by-step defined orbit** of a dominant rational surface map `R` starting at `x₀ : X`
(`main.tex`, lines 101–104): at every step `n : ℕ`, `pts n ∈ R.dom` and
`R.fDom ⟨pts n, inDom n⟩ = pts (n + 1)`. -/
structure StepByStepOrbit
    {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) (x₀ : X) where
  pts : ℕ → X
  start : pts 0 = x₀
  inDom : ∀ n : ℕ, pts n ∈ R.dom
  step : ∀ n : ℕ, R.fDom ⟨pts n, inDom n⟩ = pts (n + 1)

/-- The morphism `Sp L ⟶ (pullback π e : Scheme.{0})` induced by `P : Sp L ⟶ X` over
`e : Sp L ⟶ Sp K`. -/
def stepPoint {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (e : Sp L ⟶ Sp K) (P : Sp L ⟶ X) (hP : P ≫ π = e) :
    Sp L ⟶ (pullback π e : Scheme.{0}) :=
  pullback.lift (f := π) (g := e) P (𝟙 (Sp L)) (by rw [Category.id_comp]; exact hP)

theorem stepPoint_fst {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (e : Sp L ⟶ Sp K) (P : Sp L ⟶ X) (hP : P ≫ π = e) :
    stepPoint π e P hP ≫ pullback.fst π e = P := by
  simp only [stepPoint, pullback.lift_fst]

/-- The base-changed rational self-map `f_L : dom_L ⟶ X_L` obtained by pulling `R.dom.ι` and
`R.fDom` back along `pullback.fst π e : X_L ⟶ X`. -/
def baseChangeMap {K L : Type} [Field K] [CharZero K] [Field L] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) (e : Sp L ⟶ Sp K) :
    (pullback R.dom.ι (pullback.fst π e) : Scheme.{0}) ⟶ (pullback π e : Scheme.{0}) :=
  pullback.lift
    (pullback.fst R.dom.ι (pullback.fst π e) ≫ R.fDom)
    (pullback.snd R.dom.ι (pullback.fst π e) ≫ pullback.snd π e)
    (by
      rw [Category.assoc, R.fDom_over, ← Category.assoc, pullback.condition,
        Category.assoc, Category.assoc, pullback.condition])

/-- Lift of `stepPoint π e P hP : Sp L ⟶ X_L` to `dom_L = pullback R.dom.ι (pullback.fst π e)`
via a factorization `P_dom ≫ R.dom.ι = P`. -/
def domStepPoint {K L : Type} [Field K] [CharZero K] [Field L] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) (e : Sp L ⟶ Sp K)
    (P : Sp L ⟶ X) (hP : P ≫ π = e)
    (P_dom : Sp L ⟶ R.dom.toScheme) (hP_dom : P_dom ≫ R.dom.ι = P) :
    Sp L ⟶ (pullback R.dom.ι (pullback.fst π e) : Scheme.{0}) :=
  pullback.lift P_dom (stepPoint π e P hP) (by rw [hP_dom]; exact (stepPoint_fst π e P hP).symm)

theorem domStepPoint_apply_baseChangeMap
    {K L : Type} [Field K] [CharZero K] [Field L] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) (e : Sp L ⟶ Sp K)
    (P P_next : Sp L ⟶ X) (hP : P ≫ π = e) (hP_next : P_next ≫ π = e)
    (P_dom : Sp L ⟶ R.dom.toScheme) (hP_dom : P_dom ≫ R.dom.ι = P)
    (hstep : P_dom ≫ R.fDom = P_next) :
    domStepPoint R e P hP P_dom hP_dom ≫ baseChangeMap R e = stepPoint π e P_next hP_next := by
  apply pullback.hom_ext
  · simp only [domStepPoint, baseChangeMap, stepPoint_fst, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc]
    exact hstep
  · simp only [domStepPoint, baseChangeMap, stepPoint, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc]

/-- True step-by-step orbit predicate over `e : Sp L ⟶ Sp K`: at every step `n`, `P n` factors
through `R.dom` via `P_dom : Sp L ⟶ R.dom.toScheme` and `P_dom ≫ R.fDom = P (n + 1)`
(equivalently, `stepPoint π e (P n) (hP n)` lifts to `dom_L` and maps under `baseChangeMap R e`
to `stepPoint π e (P (n + 1)) (hP (n + 1))`). -/
def IsBaseChangeOrbit
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) {L : Type} [Field L] (_e : Sp L ⟶ Sp K)
    (P : ℕ → (Sp L ⟶ X)) : Prop :=
  ∀ n : ℕ, ∃ P_dom : Sp L ⟶ R.dom.toScheme,
    P_dom ≫ R.dom.ι = P n ∧ P_dom ≫ R.fDom = P (n + 1)

theorem isBaseChangeOrbit_iff_baseChangeMap
    {K L : Type} [Field K] [CharZero K] [Field L] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) (e : Sp L ⟶ Sp K)
    (P : ℕ → (Sp L ⟶ X)) (hP : ∀ n, P n ≫ π = e) :
    IsBaseChangeOrbit R e P ↔
      ∀ n : ℕ, ∃ z : Sp L ⟶ (pullback R.dom.ι (pullback.fst π e) : Scheme.{0}),
        z ≫ pullback.snd R.dom.ι (pullback.fst π e) = stepPoint π e (P n) (hP n) ∧
        z ≫ baseChangeMap R e = stepPoint π e (P (n + 1)) (hP (n + 1)) := by
  constructor
  · intro horb n
    obtain ⟨P_dom, h1, h2⟩ := horb n
    refine ⟨domStepPoint R e (P n) (hP n) P_dom h1, pullback.lift_snd _ _ _, ?_⟩
    exact domStepPoint_apply_baseChangeMap R e (P n) (P (n + 1)) (hP n) (hP (n + 1)) P_dom h1 h2
  · intro hex n
    obtain ⟨z, hz_snd, hz_step⟩ := hex n
    refine ⟨z ≫ pullback.fst R.dom.ι (pullback.fst π e), ?_, ?_⟩
    · calc (z ≫ pullback.fst R.dom.ι (pullback.fst π e)) ≫ R.dom.ι
          = z ≫ (pullback.snd R.dom.ι (pullback.fst π e) ≫ pullback.fst π e) := by
            rw [Category.assoc, pullback.condition]
        _ = stepPoint π e (P n) (hP n) ≫ pullback.fst π e := by rw [← Category.assoc, hz_snd]
        _ = P n := stepPoint_fst π e (P n) (hP n)
    · calc (z ≫ pullback.fst R.dom.ι (pullback.fst π e)) ≫ R.fDom
          = z ≫ (baseChangeMap R e ≫ pullback.fst π e) := by
            rw [baseChangeMap, Category.assoc, pullback.lift_fst]
        _ = stepPoint π e (P (n + 1)) (hP (n + 1)) ≫ pullback.fst π e := by
            rw [← Category.assoc, hz_step]
        _ = P (n + 1) := stepPoint_fst π e (P (n + 1)) (hP (n + 1))

/-- `RationalSchemeDML R`: every step-by-step defined orbit of `R` in `X` satisfies eventual
periodicity for every closed target `Y ⊆ X`. -/
def RationalSchemeDML
    {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) : Prop :=
  ∀ (x₀ : X) (pts : StepByStepOrbit R x₀) (Y : Set X),
    IsClosed Y → DML.PeriodicTail (fun n => pts.pts n ∈ Y)

/-- `RationalFieldDML R`: for EVERY field extension `L / K`, EVERY base-change orbit
`P : ℕ → (Sp L ⟶ X)` over `e : Sp L ⟶ Sp K` satisfying `IsBaseChangeOrbit R e P`, and EVERY
closed target `Y ⊆ (pullback π e : Scheme.{0})`, membership
`stepPoint π e (P n) (hP n) z ∈ Y` is eventually periodic. -/
def RationalFieldDML
    {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) : Prop :=
  ∀ (L : Type) [Field L] (e : Sp L ⟶ Sp K)
    (P : ℕ → (Sp L ⟶ X)) (hP : ∀ n, P n ≫ π = e)
    (_horb : IsBaseChangeOrbit R e P)
    (Y : Set (pullback π e : Scheme.{0})), IsClosed Y →
      DML.PeriodicTail (fun n => stepPoint π e (P n) (hP n) (Classical.ofNonempty : Sp L) ∈ Y)

/-- For a dominant endomorphism `f : X ⟶ X` of a smooth projective geometrically integral
surface, `RationalFieldDML (ofEndomorphism ...)` implies `DML.FieldDML π f hf`. -/
theorem RationalFieldDML.to_endomorphism_fieldDML
    {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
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
    (hlt : lam < (coverDegree f : ℝ))
    (h : RationalFieldDML
      (DominantRationalSurfaceMap.ofEndomorphism π dim f hf hf_proj hH hlam hlt)) :
    FieldDML π f hf := by
  intro L _ P₀ z Y hY
  let R := DominantRationalSurfaceMap.ofEndomorphism π dim f hf hf_proj hH hlam hlt
  let e : Sp L ⟶ Sp K := P₀ ≫ π
  let zL : Sp L := Classical.ofNonempty
  let P : ℕ → (Sp L ⟶ X) := fun n => P₀ ≫ morphismIterate f n
  have hP : ∀ n, P n ≫ π = e := fun n => by
    dsimp only [P]
    rw [Category.assoc, iterate_over f π hf]
  have horb : IsBaseChangeOrbit R e P := fun n => by
    let P_dom : Sp L ⟶ (⊤ : X.Opens).toScheme :=
      IsOpenImmersion.lift (⊤ : X.Opens).ι (P n) (by rintro _ ⟨x, rfl⟩; exact ⟨⟨P n x, trivial⟩, rfl⟩)
    have hfac : P_dom ≫ (⊤ : X.Opens).ι = P n :=
      IsOpenImmersion.lift_fac (⊤ : X.Opens).ι (P n) _
    refine ⟨P_dom, hfac, ?_⟩
    change (P_dom ≫ (⊤ : X.Opens).ι) ≫ f = P₀ ≫ (morphismIterate f n ≫ f)
    rw [hfac]
    exact (Category.assoc P₀ (morphismIterate f n) f).symm
  have hres := h L e P hP horb Y hY
  have heq : (fun n => stepPoint π e (P n) (hP n) zL ∈ Y) =
      (fun n => Extension.iteratePoint π f hf P₀ n z ∈ Y) := by
    funext n
    have hpt1 : stepPoint π e (P n) (hP n) = Extension.iteratePoint π f hf P₀ n := by
      apply pullback.hom_ext <;> rfl
    rw [hpt1]
    rw [congrArg (Extension.iteratePoint π f hf P₀ n) (Subsingleton.elim zL z)]
  rwa [heq] at hres

/-- For a dominant endomorphism `f : X ⟶ X` of a smooth projective geometrically integral
surface, `RationalFieldDML (ofEndomorphism ...)` implies `DML.SchemeDML f`. -/
theorem RationalFieldDML.to_endomorphism_schemeDML
    {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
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
    (hlt : lam < (coverDegree f : ℝ))
    (h : RationalFieldDML
      (DominantRationalSurfaceMap.ofEndomorphism π dim f hf hf_proj hH hlam hlt)) :
    SchemeDML f :=
  FieldDML.to_scheme π f hf
    (RationalFieldDML.to_endomorphism_fieldDML π dim f hf hf_proj hH hlam hlt h)

/-! ## Part 7: Unconditional Non-Dominant, Dimension ≤ 1, and Non-Dense Endomorphism Cases -/

section UnconditionalCases

/-- Unconditional `SchemeDML` for any endomorphism of a Noetherian scheme of Krull dimension
`≤ 1` (`DML.scheme_curve`). -/
theorem expanding_curve_scheme_dml
    {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    (hdim : topologicalKrullDim X ≤ 1) (f : X ⟶ X) :
    SchemeDML f :=
  DML.scheme_curve f hdim

/-- Unconditional `FieldDML` for any endomorphism of a quasi-projective scheme of Krull
dimension `≤ 1` over a field `K`, for all field extensions `L / K`. -/
theorem expanding_curve_field_dml
    {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X ≤ 1)
    (f : X ⟶ X) (hf : f ≫ π = π) :
    FieldDML π f hf := by
  have := IsQuasiProjective.locallyOfFiniteType π
  have := IsQuasiProjective.isSeparated π
  have := qp_noetherian π
  apply FieldDML.of_extension
  intro L _ e
  let q : (pullback π e : Scheme.{0}) ⟶ Sp L := pullback.snd π e
  let j : (pullback π e : Scheme.{0}) ⟶ X := pullback.fst π e
  have hsq : IsPullback j q π e := .of_hasPullback ..
  have : IsQuasiProjective q := MorphismProperty.of_isPullback hsq inferInstance
  have : LocallyOfFiniteType q := inferInstance
  have hNoeth : AlgebraicGeometry.IsNoetherian (pullback π e : Scheme.{0}) := qp_noetherian q
  have hdimL : topologicalKrullDim (pullback π e : Scheme.{0}) ≤ 1 :=
    (DML.Extension.dimension π e j q hsq).le.trans hdim
  exact @DML.scheme_curve (pullback π e : Scheme.{0}) hNoeth
    (Extension.baseMap π f hf e) hdimL

/-- Unconditional non-dominant endomorphism `SchemeDML` on any Noetherian irreducible surface
(`dim ≤ 2`). -/
theorem expanding_nondominant_scheme_dml
    {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] [IrreducibleSpace X]
    (hdim : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hnd : ¬ IsDominant f) :
    SchemeDML f :=
  DML.nondominant_surface f hdim hnd

/-- Unconditional non-dominant endomorphism `FieldDML` on any integral quasi-projective surface
(`dim ≤ 2`) over any field `K`, for all field extensions `L / K` (via `nondominant_field_dml`). -/
theorem expanding_nondominant_field_dml
    {K : Type} [Field K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) (hf : f ≫ π = π) (hnd : ¬ IsDominant f) :
    FieldDML π f hf := by
  have := IsQuasiProjective.locallyOfFiniteType π
  have := IsQuasiProjective.quasiCompact (f := π)
  exact DML.nondominant_field_dml π hdim f hf hnd

/-- Unconditional non-dense endomorphism `Visits` on any Noetherian irreducible surface
(`dim ≤ 2`) via `DML.nondense_dml`. -/
theorem expanding_nondense_endomorphism_visits
    {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] [IrreducibleSpace X]
    (hdim : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (x : X)
    (hnd : DML.hull (⇑f) x ≠ Set.univ) (Y : Set X) (hY : IsClosed Y) :
    DML.Visits (⇑f) x Y :=
  DML.nondense_dml hdim f.continuous hnd hY

end UnconditionalCases

/-! ## Part 8: Non-Vacuity Sanity Theorem for `GraphResolution` (`R.dom ≠ ⊤`, Cremona-Type Involution) -/

section ProperDomainSanity

private lemma tendsto_periodic_two_rpow_inv {d₀ d₁ : ℤ} (hd₀ : 1 ≤ d₀) (hd₁ : 1 ≤ d₁) :
    Tendsto (fun n : ℕ => ((if Even n then d₀ else d₁ : ℤ) : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
      atTop (𝓝 1) := by
  let M : ℝ := max (d₀ : ℝ) (d₁ : ℝ)
  have hM1 : (1 : ℝ) ≤ M := le_trans (by exact_mod_cast hd₀) (le_max_left _ _)
  have hM_pos : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one hM1
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [one_div] using h0
  have hpow_M : Tendsto (fun n : ℕ => M ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    have hc : ContinuousAt (fun t : ℝ => M ^ t) 0 := Real.continuousAt_const_rpow (ne_of_gt hM_pos)
    have hcomp := hc.tendsto.comp hinv
    simpa [Function.comp_def, one_div, Real.rpow_zero] using hcomp
  have hpow_1 : Tendsto (fun n : ℕ => (1 : ℝ) ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    simp [Real.one_rpow]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hpow_1 hpow_M ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
      have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      exact div_nonneg zero_le_one hn'.le
    have hd_ge : (1 : ℝ) ≤ ((if Even n then d₀ else d₁ : ℤ) : ℝ) := by
      split_ifs
      · exact_mod_cast hd₀
      · exact_mod_cast hd₁
    exact Real.rpow_le_rpow zero_le_one hd_ge hpos
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
      have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      exact div_nonneg zero_le_one hn'.le
    have hd_nn : (0 : ℝ) ≤ ((if Even n then d₀ else d₁ : ℤ) : ℝ) := by
      split_ifs
      · exact le_trans zero_le_one (by exact_mod_cast hd₀)
      · exact le_trans zero_le_one (by exact_mod_cast hd₁)
    have hd_le : ((if Even n then d₀ else d₁ : ℤ) : ℝ) ≤ M := by
      split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact Real.rpow_le_rpow hd_nn hd_le hpos

/-- **Non-vacuity witness for Bug 1 (Cremona-type proper-domain `DominantRationalSurfaceMap`)**:
constructs a full `DominantRationalSurfaceMap π` with **proper** nonempty domain (`∃ x₀ : X, x₀ ∉ R.dom`,
hence `R.dom ≠ ⊤`) for a Cremona-type birational involution whose graph intersection degrees alternate
`(d₀, d₁, d₀, d₁, ...)` with `d₀, d₁ ≥ 1` and `λ = 1 < 2 ≤ coverDegree q`. -/
theorem exists_dominantRationalSurfaceMap_of_proper_dom_involution
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2)
    {dom : X.Opens} (dom_nonempty : (dom : Set X).Nonempty)
    (fDom : dom.toScheme ⟶ X) (fDom_over : fDom ≫ π = dom.ι ≫ π)
    (x₀ : X) (hx₀ : x₀ ∉ dom)
    (V : X.Opens) (_hV_sub : V ≤ dom) (hV_ne : (V : Set X).Nonempty)
    (hV_inv : ∀ k : ℕ, ∀ u : V, IsStepIterate fDom (2 * k) u.1 u.1)
    (X' : Scheme.{0}) [AlgebraicGeometry.IsIntegral X']
    (π' : X' ⟶ Sp K) [IsProjective π'] [Smooth π'] [GeometricallyIntegral π']
    (dim' : topologicalKrullDim X' = 2)
    (p q : X' ⟶ X) [IsProjective p] [IsProjective q]
    (birat_p : Birat p) [IsDominant q]
    (p_over : p ≫ π = π') (q_over : q ≫ π = π')
    (graph_compat : ∀ x : X', ∀ hx : p x ∈ dom, fDom ⟨p x, hx⟩ = q x)
    (hgraph_odd : ∀ (k : ℕ) (y : (p ⁻¹ᵁ V).toScheme),
      IsStepIterate fDom (2 * k + 1) (p y.1) (q y.1))
    (H : X.Line) (hH : H.IsAmple)
    (hd₀ : 1 ≤ graphIntersection π π dim (𝟙 X) (𝟙 X) (Category.id_comp π) (Category.id_comp π) H)
    (hd₁ : 1 ≤ graphIntersection π π' dim' p q p_over q_over H)
    (hdeg_gt1 : (1 : ℝ) < (coverDegree q : ℝ)) :
    ∃ R : DominantRationalSurfaceMap π, R.dom ≠ ⊤ ∧ x₀ ∉ R.dom := by
  have hgenX_V : genericPoint X ∈ V :=
    (genericPoint_specializes hV_ne.choose).mem_open V.isOpen hV_ne.choose_spec
  have hpV_ne : ((p ⁻¹ᵁ V : X'.Opens) : Set X').Nonempty := by
    refine ⟨genericPoint X', ?_⟩
    change p (genericPoint X') ∈ V
    have := birat_p.isDominant
    rw [p.genericPoint_map]
    exact hgenX_V
  let Ge : (n : ℕ) → Even n → GraphResolution π fDom n := fun n hn =>
    { X_n := X
      π_n := π
      dim_n := dim
      p_n := 𝟙 X
      q_n := 𝟙 X
      projective_pn := inferInstance
      projective_qn := inferInstance
      birat_pn := Birat.id X
      dominant_qn := inferInstance
      p_over := Category.id_comp π
      q_over := Category.id_comp π
      iter_compat := ⟨V, hV_ne, fun u => by
        obtain ⟨k, hk⟩ := hn
        have hk2 : n = 2 * k := by omega
        rw [hk2]
        exact hV_inv k u⟩ }
  let Go : (n : ℕ) → ¬ Even n → GraphResolution π fDom n := fun n hn =>
    { X_n := X'
      π_n := π'
      dim_n := dim'
      p_n := p
      q_n := q
      projective_pn := inferInstance
      projective_qn := inferInstance
      birat_pn := birat_p
      dominant_qn := inferInstance
      p_over := p_over
      q_over := q_over
      iter_compat := ⟨p ⁻¹ᵁ V, hpV_ne, fun y => by
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hn
        rw [hk]
        exact hgraph_odd k y⟩ }
  let G : (n : ℕ) → GraphResolution π fDom n := fun n =>
    if hn : Even n then Ge n hn else Go n hn
  have hGe : ∀ n : ℕ, Even n → (G n).intersectionDegree H =
      graphIntersection π π dim (𝟙 X) (𝟙 X) (Category.id_comp π) (Category.id_comp π) H := by
    intro n hn
    have hEq : G n = Ge n hn := by
      dsimp only [G]
      exact dite_eq_left_of_eq_true (eq_true hn)
    rw [hEq]
    rfl
  have hGo : ∀ n : ℕ, ¬ Even n → (G n).intersectionDegree H =
      graphIntersection π π' dim' p q p_over q_over H := by
    intro n hn
    have hEq : G n = Go n hn := by
      dsimp only [G]
      exact dite_eq_right_of_eq_false (eq_false hn)
    rw [hEq]
    rfl
  let R : DominantRationalSurfaceMap π :=
    { dom := dom
      dom_nonempty := dom_nonempty
      fDom := fDom
      fDom_over := fDom_over
      X' := X'
      π' := π'
      dim' := dim'
      p := p
      q := q
      birat_p := birat_p
      p_over := p_over
      q_over := q_over
      graph_compat := graph_compat
      H := H
      ample_H := hH
      graphRes := G
      degSeq := fun n => if Even n then
          graphIntersection π π dim (𝟙 X) (𝟙 X) (Category.id_comp π) (Category.id_comp π) H
        else
          graphIntersection π π' dim' p q p_over q_over H
      degSeq_eq := fun n => by
        by_cases hn : Even n
        · simp only [hn, ↓reduceIte, hGe n hn]
        · simp only [hn, ↓reduceIte, hGo n hn]
      lam := 1
      tendsto_lam := tendsto_periodic_two_rpow_inv hd₀ hd₁
      hlt := hdeg_gt1 }
  refine ⟨R, ?_, hx₀⟩
  intro htop
  apply hx₀
  change x₀ ∈ R.dom
  rw [htop]
  trivial

end ProperDomainSanity

end RationalSurfaceMaps

end DML.ExpandingRational
