import ExpandHeight
import HodgeIndex
import ReductionCycleHeight
import ChoosingReductionCycle
import ExpandingRationalDML
import CostNorthcott
import PencilNorthcott
import NormalizedChain
import CurveHeightSteps
import FlatCurveTarget
import PrimeIntersectionSign
import GeneratedCurves
import GeometricSamples
import GeneratedTests
import AlgebraicTests
import NumericFinitePull

/-!
# Expanding Height Chain (`lem:expand` Parts 2–4 & `eq:sumheight`, §13 & §18)

Discharges Part 1 (`ExpandingHeightChainInput`) of `ExpandingRationalBridgeProperty`
(`main.tex`, lines 2750–2803 & 3785–3823) with zero `sorry`, zero `admit`, and zero custom axioms.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter Function Order Topology
open IsLocalRing
open scoped Classical nonZeroDivisors
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open OAI.NumberTheory.Transcendence.Arith
open DML.Ramification DML.Picard DML.Numeric DML.Specialization DML.Specialization.Geometric
open DML.Equations DML.HeightGrowth DML.Graph DML.ExpandingRational
open DML.ChoosingReductionCycle

namespace DML.ExpandingHeightChain

/-! ## Part 1: Curve-Slope Boundedness & Multiplicity Divergence (`lem:expand` Part 2) -/

section Part1MultiplicityGrowth

/-- Finite-dimensional nondegenerate quotient `Q = NOne X ⧸ rad(B)` of the numerical space
of a smooth projective surface over an algebraically closed field. It inherits the Hodge Index
Theorem strictly on the orthogonal complement of any very ample class `L`. -/
theorem hodge_index_strict_quot {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp k) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    {L : X.Line} (hL : L.IsVeryAmple π) :
    ∃ (Q : Type 1) (_ : AddCommGroup Q) (_ : Module ℝ Q) (_ : FiniteDimensional ℝ Q)
      (qMap : NOne X →ₗ[ℝ] Q) (B_Q : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ),
      (∀ x y, B_Q (qMap x) (qMap y) = DML.HodgeIndex.intersectionBilinear π dim x y) ∧
      (∀ u v, B_Q u v = B_Q v u) ∧
      (∀ q : Q, (∀ v, B_Q q v = 0) → q = 0) ∧
      (∀ q : Q, B_Q q (qMap (numClass L)) = 0 → q ≠ 0 → B_Q q q < 0) := by
  classical
  have := IsProjective.isProper π
  have : FiniteDimensional ℝ (NOne X) := nOne_finite π
  let B := DML.HodgeIndex.intersectionBilinear π dim
  have hB_symm : ∀ x y : NOne X, B x y = B y x := DML.HodgeIndex.intersectionBilinear_symm π dim
  let rad : Submodule ℝ (NOne X) :=
    { carrier := {x | ∀ y, B x y = 0}
      add_mem' := fun hx hy y => by rw [map_add, LinearMap.add_apply, hx y, hy y, add_zero]
      zero_mem' := fun y => by simp
      smul_mem' := fun c x hx y => by rw [map_smul, LinearMap.smul_apply, hx y, smul_zero] }
  let Q := NOne X ⧸ rad
  let qMap : NOne X →ₗ[ℝ] Q := Submodule.mkQ rad
  have hQ_fd : FiniteDimensional ℝ Q := Module.Finite.of_surjective qMap (Submodule.mkQ_surjective rad)
  have hB_rad : ∀ x ∈ rad, ∀ y, B y x = 0 := fun x hx y => by rw [hB_symm]; exact hx y
  let B_R : NOne X →ₗ[ℝ] Q →ₗ[ℝ] ℝ :=
    { toFun := fun x =>
        Submodule.liftQ rad (B x) (fun y hy => LinearMap.mem_ker.mpr (hB_rad y hy x))
      map_add' := fun x₁ x₂ => LinearMap.ext fun q => by
        obtain ⟨y, hy⟩ := Submodule.mkQ_surjective rad q
        rw [← hy, LinearMap.add_apply]
        simp only [Submodule.mkQ_apply, Submodule.liftQ_apply, map_add, LinearMap.add_apply]
      map_smul' := fun c x => LinearMap.ext fun q => by
        obtain ⟨y, hy⟩ := Submodule.mkQ_surjective rad q
        rw [← hy, LinearMap.smul_apply, RingHom.id_apply]
        simp only [Submodule.mkQ_apply, Submodule.liftQ_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] }
  let B_Q : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ :=
    Submodule.liftQ rad B_R (fun x hx => LinearMap.ext fun q => by
      obtain ⟨y, hy⟩ := Submodule.mkQ_surjective rad q
      rw [← hy]
      simp only [Submodule.mkQ_apply, LinearMap.zero_apply]
      have h2 : B_R x (Submodule.Quotient.mk y) = B x y := Submodule.liftQ_apply rad (B x) _
      rw [h2]
      exact hx y)
  have hBQ_eq : ∀ x y : NOne X, B_Q (qMap x) (qMap y) = B x y := fun x y => by
    have h1 : B_Q (qMap x) = B_R x := Submodule.liftQ_apply rad B_R _
    have h2 : B_R x (qMap y) = B x y := Submodule.liftQ_apply rad (B x) _
    rw [h1, h2]
  have hBQ_symm : ∀ u v : Q, B_Q u v = B_Q v u := by
    intro u v
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective rad u
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective rad v
    rw [hBQ_eq, hBQ_eq, hB_symm]
  have hBQ_nondeg : ∀ q : Q, (∀ v, B_Q q v = 0) → q = 0 := by
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective rad q
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    intro y
    exact hq (qMap y)
  refine ⟨Q, inferInstance, inferInstance, hQ_fd, qMap, B_Q, hBQ_eq, hBQ_symm, hBQ_nondeg, ?_⟩
  have ha_pos : 0 < B (numClass L) (numClass L) := by
    rw [DML.HodgeIndex.intersectionBilinear_numClass]
    exact_mod_cast very_ample_intersection_pos π dim hL
  have hBQ_L : 0 < B_Q (qMap (numClass L)) (qMap (numClass L)) := by
    rw [hBQ_eq]; exact ha_pos
  have hL_amp : L.IsAmple := ample_of_very hL
  have hva_span : ∀ q : Q, (∀ M : X.Line, M.IsVeryAmple π → B_Q q (qMap (numClass M)) = 0) →
      ∀ v : Q, B_Q q v = 0 := by
    intro q hM v
    have hle : NOne X ≤
        (Submodule.span ℝ {w : NOne X | ∃ M : X.Line, M.IsVeryAmple π ∧ w = numClass M}).map
          (NOne X).subtype := by
      intro y hy
      refine Submodule.span_induction
        (p := fun z (_ : z ∈ NOne X) => z ∈
          (Submodule.span ℝ {w : NOne X | ∃ M : X.Line, M.IsVeryAmple π ∧ w = numClass M}).map
            (NOne X).subtype)
        (fun z hz => by
          obtain ⟨N, rfl⟩ := hz
          obtain ⟨m, hm1⟩ := (hL_amp.eventually_isVeryAmple_mul N π).exists
          have hM_va : (L ^ m * N).IsVeryAmple π := by simpa [zpow_natCast] using hm1
          have hM_mem : numClass (L ^ m * N) ∈
              Submodule.span ℝ {w : NOne X | ∃ M : X.Line, M.IsVeryAmple π ∧ w = numClass M} :=
            Submodule.subset_span ⟨L ^ m * N, hM_va, rfl⟩
          have hL_mem : numClass L ∈
              Submodule.span ℝ {w : NOne X | ∃ M : X.Line, M.IsVeryAmple π ∧ w = numClass M} :=
            Submodule.subset_span ⟨L, hL, rfl⟩
          have heq : numClass (L ^ m * N) - (m : ℝ) • numClass L = numClass N := by
            have h1 : numClass (L ^ m * N) = (m : ℝ) • numClass L + numClass N := by
              have hm1 := numClass_mul π (L ^ m) N
              have hLm : (L ^ m : X.Line) = L ^ (m : ℤ) := by simp
              have hz1 : numClass (L ^ (m : ℤ)) = (m : ℝ) • numClass L := by
                rw [numClass_zpow π L (m : ℤ)]
                ext t
                simp
              rw [hm1, hLm, hz1]
            rw [h1, add_sub_cancel_left]
          change (numClass N : NOne X).val ∈ _
          rw [← heq]
          exact Submodule.sub_mem _ (Submodule.mem_map_of_mem hM_mem)
            (Submodule.mem_map_of_mem (Submodule.smul_mem _ _ hL_mem)))
        (Submodule.zero_mem _)
        (fun _ _ _ _ ih₁ ih₂ => Submodule.add_mem _ ih₁ ih₂)
        (fun _ _ _ ih => Submodule.smul_mem _ _ ih) hy
    have hspanQ : Submodule.span ℝ {w : Q | ∃ M : X.Line, M.IsVeryAmple π ∧ w = qMap (numClass M)} = ⊤ := by
      rw [eq_top_iff]
      intro w _
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective rad w
      obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.mp (hle x.2)
      have hqzx : qMap z = qMap x := congrArg qMap (Subtype.ext hzx)
      rw [← hqzx]
      refine Submodule.span_induction
        (p := fun z (_ : z ∈ Submodule.span ℝ {u : NOne X | ∃ M : X.Line, M.IsVeryAmple π ∧ u = numClass M}) =>
          qMap z ∈ Submodule.span ℝ {w : Q | ∃ M : X.Line, M.IsVeryAmple π ∧ w = qMap (numClass M)})
        (fun z hz' => by
          obtain ⟨M, hMva, rfl⟩ := hz'
          exact Submodule.subset_span ⟨M, hMva, rfl⟩)
        (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ ih₁ ih₂ => by rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂)
        (fun c _ _ ih => by rw [map_smul]; exact Submodule.smul_mem _ _ ih) hz
    have hq_mem : v ∈ Submodule.span ℝ {w : Q | ∃ M : X.Line, M.IsVeryAmple π ∧ w = qMap (numClass M)} := by
      rw [hspanQ]; trivial
    refine Submodule.span_induction
      (p := fun w (_ : w ∈ Submodule.span ℝ {u : Q | ∃ M : X.Line, M.IsVeryAmple π ∧ u = qMap (numClass M)}) =>
        B_Q q w = 0)
      (fun w hw => by obtain ⟨M, hMva, rfl⟩ := hw; exact hM M hMva)
      (map_zero _)
      (fun _ _ _ _ ih₁ ih₂ => by rw [map_add, ih₁, ih₂, add_zero])
      (fun c _ _ ih => by rw [map_smul, ih, smul_zero]) hq_mem
  intro q hqL hqne
  have hle : B_Q q q ≤ 0 := by
    obtain ⟨x, hxq⟩ := Submodule.mkQ_surjective rad q
    have hqx : qMap x = q := hxq
    rw [← hqx, hBQ_eq]
    exact DML.HodgeIndex.hodge_index π dim hL (by rw [← hBQ_eq, hqx]; exact hqL)
  by_contra hnot
  push Not at hnot
  have hqq0 : B_Q q q = 0 := le_antisymm hle hnot
  have hex : ∃ v : Q, B_Q q v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hqne (hBQ_nondeg q hall)
  obtain ⟨v, hqv⟩ := hex
  let v' : Q := v - (B_Q v (qMap (numClass L)) / B_Q (qMap (numClass L)) (qMap (numClass L))) •
    qMap (numClass L)
  have hv'_L : B_Q v' (qMap (numClass L)) = 0 := by
    change B_Q (v - (B_Q v (qMap (numClass L)) / B_Q (qMap (numClass L)) (qMap (numClass L))) •
      qMap (numClass L)) (qMap (numClass L)) = 0
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hBQ_symm v (qMap (numClass L))]
    field_simp [hBQ_L.ne']
    ring
  have hqv' : B_Q q v' ≠ 0 := by
    change B_Q q (v - (B_Q v (qMap (numClass L)) / B_Q (qMap (numClass L)) (qMap (numClass L))) •
      qMap (numClass L)) ≠ 0
    rw [map_sub, map_smul, smul_eq_mul, hqL, mul_zero, sub_zero]
    exact hqv
  have hquad : ∀ t : ℝ, B_Q (v' + t • q) (v' + t • q) ≤ 0 := fun t => by
    obtain ⟨y, hy⟩ := Submodule.mkQ_surjective rad v'
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective rad q
    have hy' : qMap y = v' := hy
    have hx' : qMap x = q := hx
    rw [← hy', ← hx', ← map_smul, ← map_add, hBQ_eq]
    apply DML.HodgeIndex.hodge_index π dim hL
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have hyL : B y (numClass L) = 0 := by rw [← hBQ_eq, hy']; exact hv'_L
    have hxL : B x (numClass L) = 0 := by rw [← hBQ_eq, hx']; exact hqL
    rw [hyL, hxL, mul_zero, add_zero]
  have hlin : ∀ t : ℝ, B_Q v' v' + 2 * t * B_Q q v' ≤ 0 := fun t => by
    have h := hquad t
    change B_Q (v' + t • q) (v' + t • q) ≤ 0 at h
    rw [map_add, map_add, map_smul, map_smul] at h
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hBQ_symm v' q, hqq0] at h
    linarith
  let t₀ : ℝ := (|B_Q v' v'| + 1) / (2 * B_Q q v')
  have hpos : 0 < B_Q v' v' + 2 * t₀ * B_Q q v' := by
    have habs : -|B_Q v' v'| ≤ B_Q v' v' := neg_abs_le _
    have hmul : 2 * t₀ * B_Q q v' = |B_Q v' v'| + 1 := by
      dsimp only [t₀]
      field_simp [hqv']
    rw [hmul]
    linarith
  linarith [hlin t₀]

/-- In `Fin d → ℝ`, any sequence `w : ℕ → (Fin d → ℝ)` has a subsequence that either converges,
or whose normalized vectors `‖w (φ n)‖⁻¹ • w (φ n)` converge to a unit vector `q ≠ 0`. -/
private lemma exists_convergent_subseq_euclid {d : ℕ} (w : ℕ → (Fin d → ℝ)) :
    (∃ (q : Fin d → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun n => w (φ n)) atTop (𝓝 q)) ∨
    (∃ (q : Fin d → ℝ) (φ : ℕ → ℕ) (r : ℕ → ℝ), StrictMono φ ∧ q ≠ 0 ∧
      (∀ n, 0 < r n) ∧ Tendsto r atTop atTop ∧
      Tendsto (fun n => (r n)⁻¹ • w (φ n)) atTop (𝓝 q)) := by
  classical
  by_cases hbdd : ∃ R : ℝ, {n : ℕ | ‖w n‖ ≤ R}.Infinite
  · obtain ⟨R, hR_inf⟩ := hbdd
    have hcomp : IsCompact (Metric.closedBall (0 : Fin d → ℝ) R) := isCompact_closedBall 0 R
    have hex_in : ∀ m : ℕ, ∃ n : ℕ, m < n ∧ ‖w n‖ ≤ R := fun m => by
      have hfin : {n : ℕ | n ≤ m}.Finite := Set.finite_le_nat m
      have hinf' : {n : ℕ | ‖w n‖ ≤ R ∧ m < n}.Infinite :=
        (hR_inf.sdiff hfin).mono fun n hn => ⟨hn.1, not_le.mp hn.2⟩
      obtain ⟨n, hn1, hn2⟩ := hinf'.nonempty
      exact ⟨n, hn2, hn1⟩
    let raw : ℕ → ℕ := Nat.rec (Classical.choose hR_inf.nonempty)
      (fun _ prev => Classical.choose (hex_in prev))
    have hraw_step : ∀ k : ℕ, raw k < raw (k + 1) ∧ ‖w (raw (k + 1))‖ ≤ R := fun k => by
      cases k with
      | zero => exact Classical.choose_spec (hex_in (Classical.choose hR_inf.nonempty))
      | succ k => exact Classical.choose_spec (hex_in (raw (k + 1)))
    have hraw_mono : StrictMono raw := strictMono_nat_of_lt_succ fun k => (hraw_step k).1
    have hmem : ∀ k : ℕ, w (raw k) ∈ Metric.closedBall (0 : Fin d → ℝ) R := fun k => by
      rw [Metric.mem_closedBall, dist_zero_right]
      cases k with
      | zero => exact Classical.choose_spec hR_inf.nonempty
      | succ k => exact (hraw_step k).2
    obtain ⟨y, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hmem
    exact Or.inl ⟨y, fun k => raw (φ k), hraw_mono.comp hφ, hlim⟩
  · push Not at hbdd
    have hex_pos : ∃ n : ℕ, 0 < ‖w n‖ := by
      have hfin : {n : ℕ | ‖w n‖ ≤ 0}.Finite := hbdd 0
      obtain ⟨n, hn⟩ := hfin.eventually_cofinite_notMem.exists
      exact ⟨n, by simpa using hn⟩
    have hex : ∀ m : ℕ, ∃ n : ℕ, m < n ∧ ‖w m‖ + 1 < ‖w n‖ := fun m => by
      let M : ℝ := max (m : ℝ) (‖w m‖ + 1)
      have hfin : {n : ℕ | ‖w n‖ ≤ M}.Finite := hbdd M
      have hfin2 : {n : ℕ | n ≤ m ∨ ‖w n‖ ≤ M}.Finite :=
        (Set.finite_le_nat m).union hfin
      have hne : {n : ℕ | ¬ (n ≤ m ∨ ‖w n‖ ≤ M)}.Nonempty :=
        (hfin2.eventually_cofinite_notMem).exists
      obtain ⟨n, hn⟩ := hne
      push Not at hn
      exact ⟨n, hn.1, by linarith [hn.2, le_max_right (m : ℝ) (‖w m‖ + 1)]⟩
    let raw : ℕ → ℕ := Nat.rec (Classical.choose hex_pos)
      (fun _ prev => Classical.choose (hex prev))
    have hraw_step : ∀ k : ℕ, raw k < raw (k + 1) ∧
        ‖w (raw k)‖ + 1 < ‖w (raw (k + 1))‖ := fun k => by
      cases k with
      | zero => exact Classical.choose_spec (hex (Classical.choose hex_pos))
      | succ k => exact Classical.choose_spec (hex (raw (k + 1)))
    have hraw_mono : StrictMono raw := strictMono_nat_of_lt_succ fun k => (hraw_step k).1
    let r : ℕ → ℝ := fun n => ‖w (raw n)‖
    have hr0_pos : 0 < r 0 := Classical.choose_spec hex_pos
    have hr_pos : ∀ n : ℕ, 0 < r n := fun n => by
      induction n with
      | zero => exact hr0_pos
      | succ k ih =>
        have h1 : r k + 1 < r (k + 1) := (hraw_step k).2
        linarith
    have hr_ge : ∀ n : ℕ, (n : ℝ) ≤ r n := fun n => by
      induction n with
      | zero => simpa using hr0_pos.le
      | succ k ih =>
        have h1 : r k + 1 < r (k + 1) := (hraw_step k).2
        push_cast
        linarith
    have hr_tend : Tendsto r atTop atTop :=
      tendsto_atTop_mono hr_ge tendsto_natCast_atTop_atTop
    let u : ℕ → (Fin d → ℝ) := fun n => (r n)⁻¹ • w (raw n)
    have hu_sphere : ∀ n, u n ∈ Metric.sphere (0 : Fin d → ℝ) 1 := fun n => by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos n).le),
        inv_mul_cancel₀ (hr_pos n).ne']
    have hcomp : IsCompact (Metric.sphere (0 : Fin d → ℝ) 1) := isCompact_sphere 0 1
    obtain ⟨y, hy_s, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hu_sphere
    have hy_ne : y ≠ 0 := by
      intro h0
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hy_s
      exact zero_ne_one hy_s
    exact Or.inr ⟨y, fun n => raw (φ n), fun n => r (φ n),
      hraw_mono.comp hφ, hy_ne, fun n => hr_pos (φ n), hr_tend.comp hφ.tendsto_atTop, hlim⟩

/-- Uniform upper bound on the degree ratio `weight L z / weight H z` over all prime curves `z`
on a smooth projective integral surface over an algebraically closed field, for any ample
line bundles `H` and `L`. -/
theorem exists_weight_ratio_bound {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp k) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    {H L : X.Line} (hH : H.IsAmple) (hL : L.IsAmple) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : X, Order.height z = 1 →
      (weight L z : ℝ) ≤ M * (weight H z : ℝ) := by
  classical
  have := IsProjective.isProper π
  obtain ⟨mH, hmH_pos, hH_va⟩ := hH.exists_isVeryAmple π
  obtain ⟨mL, hmL_pos, hL_va⟩ := hL.exists_isVeryAmple π
  let A : X.Line := (H ^ mH * L ^ mL) ^ mH
  have hHL_va : (H ^ mH * L ^ mL).IsVeryAmple π := by
    simpa [zpow_natCast] using hH_va.mul hL_va
  have hA_va : A.IsVeryAmple π := by
    simpa [A, zpow_natCast] using hHL_va.pow hmH_pos
  let H' : X.Line := H ^ mH
  have hH'_va : H'.IsVeryAmple π := by simpa [H', zpow_natCast] using hH_va
  obtain ⟨Q, _, _, hQ_fd, qMap, B_Q, hBQ_eq, hBQ_symm, _, hBQ_strict⟩ :=
    hodge_index_strict_quot π dim hH'_va
  let toE : Q ≃ₗ[ℝ] (Fin (Module.finrank ℝ Q) → ℝ) := (Module.finBasis ℝ Q).equivFun
  let B_E : (Fin (Module.finrank ℝ Q) → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ Q) → ℝ) →ₗ[ℝ] ℝ :=
    (B_Q.comp toE.symm.toLinearMap).compl₂ toE.symm.toLinearMap
  have hBE_eq : ∀ u v, B_E (toE u) (toE v) = B_Q u v := fun u v => by simp [B_E]
  have hAw : ∀ z : X, Order.height z = 1 →
      weight A z = (mH : ℤ) * ((mH : ℤ) * weight H z + (mL : ℤ) * weight L z) := fun z hz => by
    dsimp only [A]
    rw [← zpow_natCast, weight_zpow_prime π hz, weight_mul_prime π hz,
      ← zpow_natCast, ← zpow_natCast, weight_zpow_prime π hz, weight_zpow_prime π hz]
  have hH'w : ∀ z : X, Order.height z = 1 → weight H' z = (mH : ℤ) * weight H z := fun z hz => by
    dsimp only [H']
    rw [← zpow_natCast, weight_zpow_prime π hz]
  have hAw_pos : ∀ z : X, Order.height z = 1 → (0 : ℝ) < (weight A z : ℝ) := fun z hz => by
    have h1 : (0 : ℝ) < (weight H z : ℝ) := by exact_mod_cast weight_pos z π hz hH
    have h2 : (0 : ℝ) < (weight L z : ℝ) := by exact_mod_cast weight_pos z π hz hL
    have hmH : (0 : ℝ) < mH := Nat.cast_pos.mpr hmH_pos
    have hmL : (0 : ℝ) < mL := Nat.cast_pos.mpr hmL_pos
    rw [hAw z hz]; push_cast; positivity
  have hH'w_pos : ∀ z : X, Order.height z = 1 → (0 : ℝ) < (weight H' z : ℝ) := fun z hz => by
    have h1 : (0 : ℝ) < (weight H z : ℝ) := by exact_mod_cast weight_pos z π hz hH
    have hmH : (0 : ℝ) < mH := Nat.cast_pos.mpr hmH_pos
    rw [hH'w z hz]; push_cast; positivity
  suffices hcore : ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ z : X, Order.height z = 1 →
      (weight A z : ℝ) ≤ M₀ * (weight H' z : ℝ) by
    obtain ⟨M₀, _, hM₀⟩ := hcore
    let M : ℝ := max 1 (M₀ - (mH : ℝ) + 1)
    refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz => ?_⟩
    have hA_le := hM₀ z hz
    rw [hAw z hz, hH'w z hz] at hA_le
    push_cast at hA_le
    have hmH_rpos : (0 : ℝ) < mH := Nat.cast_pos.mpr hmH_pos
    have hH_pos : 0 ≤ (weight H z : ℝ) := by exact_mod_cast (weight_pos z π hz hH).le
    have hL_pos : 0 ≤ (weight L z : ℝ) := by exact_mod_cast (weight_pos z π hz hL).le
    have hA_le' : (mH : ℝ) * (weight H z : ℝ) + (mL : ℝ) * (weight L z : ℝ) ≤
        M₀ * (weight H z : ℝ) := by nlinarith
    have hM_ge : M₀ - (mH : ℝ) ≤ M := by dsimp only [M]; linarith [le_max_right (1 : ℝ) (M₀ - (mH : ℝ) + 1)]
    have hmL_ge1 : (1 : ℝ) ≤ mL := by exact_mod_cast hmL_pos
    have hmul := mul_le_mul_of_nonneg_right hM_ge hH_pos
    have h1 : (weight L z : ℝ) ≤ (mL : ℝ) * (weight L z : ℝ) := by nlinarith
    linarith
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ z : X, Order.height z = 1 ∧
      ((n : ℝ) + 1) * (weight H' z : ℝ) < (weight A z : ℝ) := fun n => by
    obtain ⟨z, hz, hlt⟩ := hno ((n : ℝ) + 1) (by positivity)
    exact ⟨z, hz, hlt⟩
  choose z hz hlt using hseq
  let v : ℕ → Q := fun n => ((weight H' (z n) : ℝ)⁻¹) • qMap (numClass (primeLine (z n)))
  let w : ℕ → Q := fun n => ((weight A (z n) : ℝ)⁻¹) • qMap (numClass (primeLine (z n)))
  have hBQ_prime_line : ∀ (n : ℕ) (M : X.Line),
      B_Q (qMap (numClass (primeLine (z n)))) (qMap (numClass M)) = (weight M (z n) : ℝ) := fun n M => by
    rw [hBQ_eq, DML.HodgeIndex.intersectionBilinear_prime (K := k) π dim (hz n)]
    rfl
  have hBQ_prime : ∀ (z₁ z₂ : X) (h₁ : Order.height z₁ = 1) (h₂ : Order.height z₂ = 1),
      B_Q (qMap (numClass (primeLine z₁))) (qMap (numClass (primeLine z₂))) =
        (weight (primeLine z₁) z₂ : ℝ) := fun z₁ z₂ _ h₂ => by
    rw [hBQ_eq, DML.HodgeIndex.intersectionBilinear_symm,
      DML.HodgeIndex.intersectionBilinear_prime (K := k) π dim h₂]
    rfl
  have hvH : ∀ n, B_Q (v n) (qMap (numClass H')) = 1 := fun n => by
    simp only [v, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hBQ_prime_line n H']
    exact inv_mul_cancel₀ (hH'w_pos (z n) (hz n)).ne'
  have hwA : ∀ n, B_Q (w n) (qMap (numClass A)) = 1 := fun n => by
    simp only [w, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hBQ_prime_line n A]
    exact inv_mul_cancel₀ (hAw_pos (z n) (hz n)).ne'
  have hwH : ∀ n, B_Q (w n) (qMap (numClass H')) = (weight H' (z n) : ℝ) / (weight A (z n) : ℝ) :=
    fun n => by
      simp only [w, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [hBQ_prime_line n H', div_eq_inv_mul]
  have hwH_tend : Tendsto (fun n => B_Q (w n) (qMap (numClass H'))) atTop (𝓝 0) := by
    have hle : ∀ n, 0 ≤ B_Q (w n) (qMap (numClass H')) ∧
        B_Q (w n) (qMap (numClass H')) ≤ ((n : ℝ) + 1)⁻¹ := fun n => by
      rw [hwH n]
      have hA := hAw_pos (z n) (hz n)
      have hH' := hH'w_pos (z n) (hz n)
      refine ⟨div_nonneg hH'.le hA.le, ?_⟩
      rw [div_le_iff₀ hA]
      have hlt' := hlt n
      have hinv_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      calc (weight H' (z n) : ℝ) = ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1) * (weight H' (z n) : ℝ)) := by
            field_simp
        _ ≤ ((n : ℝ) + 1)⁻¹ * (weight A (z n) : ℝ) :=
            mul_le_mul_of_nonneg_left hlt'.le hinv_pos.le
    refine squeeze_zero (fun n => (hle n).1) (fun n => (hle n).2) ?_
    have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact h0
  have hvw_ev : ∀ n : ℕ, ∀ᶠ k in atTop, 0 ≤ B_Q (v n) (w k) := fun n => by
    let K : ℕ := ⌈(weight A (z n) : ℝ) / (weight H' (z n) : ℝ)⌉₊ + 1
    filter_upwards [eventually_ge_atTop K] with k hk
    have hne : z n ≠ z k := by
      intro heq
      have h1 := hlt k
      rw [← heq] at h1
      have hH' := hH'w_pos (z n) (hz n)
      have hge : ((k : ℝ) + 1) < (weight A (z n) : ℝ) / (weight H' (z n) : ℝ) :=
        (lt_div_iff₀ hH').mpr (by linarith)
      have hceil : (weight A (z n) : ℝ) / (weight H' (z n) : ℝ) ≤
          (⌈(weight A (z n) : ℝ) / (weight H' (z n) : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      have hk' : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      dsimp only [K] at hk'
      push_cast at hk'
      linarith
    simp only [v, w, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hBQ_prime _ _ (hz n) (hz k)]
    have hnn : (0 : ℝ) ≤ (weight (primeLine (z n)) (z k) : ℝ) := by
      exact_mod_cast distinct_prime_nonnegative π dim (hz n) (hz k) hne
    have hmul_assoc : (weight A (z k) : ℝ)⁻¹ * ((weight H' (z n) : ℝ)⁻¹ * (weight (primeLine (z n)) (z k) : ℝ)) =
        ((weight A (z k) : ℝ)⁻¹ * (weight H' (z n) : ℝ)⁻¹) * (weight (primeLine (z n)) (z k) : ℝ) := by
      ring
    rw [hmul_assoc]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (hAw_pos (z k) (hz k)).le)
      (inv_nonneg.mpr (hH'w_pos (z n) (hz n)).le)) hnn
  have hBE_tend : ∀ (u_seq : ℕ → Q) (u₀ : Q),
      Tendsto (fun m => toE (u_seq m)) atTop (𝓝 (toE u₀)) →
      ∀ x : Q, Tendsto (fun m => B_Q (u_seq m) x) atTop (𝓝 (B_Q u₀ x)) := by
    intro u_seq u₀ hlim x
    have hcont := (B_E.flip (toE x)).continuous_of_finiteDimensional.tendsto (toE u₀)
    have hcomp := hcont.comp hlim
    change Tendsto (fun m => B_E (toE (u_seq m)) (toE x)) atTop (𝓝 (B_E (toE u₀) (toE x))) at hcomp
    have heq : (fun m => B_E (toE (u_seq m)) (toE x)) = (fun m => B_Q (u_seq m) x) :=
      funext fun m => hBE_eq _ _
    rw [heq, hBE_eq] at hcomp
    exact hcomp
  have hvn_eq : ∀ k : ℕ, v k = B_Q (v k) (qMap (numClass A)) • w k := fun k => by
    simp only [v, w, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_smul]
    congr 1
    rw [hBQ_prime_line k A]
    field_simp [(hH'w_pos (z k) (hz k)).ne', (hAw_pos (z k) (hz k)).ne']
  have hvA_pos : ∀ k : ℕ, 0 < B_Q (v k) (qMap (numClass A)) := fun k => by
    simp only [v, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hBQ_prime_line k A]
    exact mul_pos (inv_pos.mpr (hH'w_pos (z k) (hz k))) (hAw_pos (z k) (hz k))
  -- Extract a limit `qE : Fin (finrank ℝ Q) → ℝ` (either direct limit of `toE ∘ w`, or normalized limit).
  rcases exists_convergent_subseq_euclid (fun n => toE (w n)) with
    ⟨qE, φ, hφ, hw_lim⟩ | ⟨qE, φ, r, hφ, hqE_ne, hr_pos, hr_tend, hw_lim⟩
  · let q : Q := toE.symm qE
    have hw_lim' : Tendsto (fun m => toE (w (φ m))) atTop (𝓝 (toE q)) := by
      simpa only [q, toE.apply_symm_apply] using hw_lim
    have hqA : B_Q q (qMap (numClass A)) = 1 := by
      have h1 := hBE_tend (fun m => w (φ m)) q hw_lim' (qMap (numClass A))
      have h2 : (fun m => B_Q (w (φ m)) (qMap (numClass A))) = fun _ => (1 : ℝ) :=
        funext fun m => hwA (φ m)
      rw [h2] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    have hqH : B_Q q (qMap (numClass H')) = 0 := by
      have h1 := hBE_tend (fun m => w (φ m)) q hw_lim' (qMap (numClass H'))
      have h2 := hwH_tend.comp hφ.tendsto_atTop
      exact tendsto_nhds_unique h1 h2
    have hq_ne : q ≠ 0 := fun h0 => by rw [h0, map_zero, LinearMap.zero_apply] at hqA; exact zero_ne_one hqA
    have hqq_neg : B_Q q q < 0 := hBQ_strict q hqH hq_ne
    have hvq_nonneg : ∀ n : ℕ, 0 ≤ B_Q (v n) q := fun n => by
      have h1 : Tendsto (fun m => B_Q (v n) (w (φ m))) atTop (𝓝 (B_Q (v n) q)) := by
        have h := hBE_tend (fun m => w (φ m)) q hw_lim' (v n)
        have heq1 : (fun m => B_Q (w (φ m)) (v n)) = (fun m => B_Q (v n) (w (φ m))) :=
          funext fun m => hBQ_symm _ _
        rw [heq1, hBQ_symm q (v n)] at h
        exact h
      have h2 : ∀ᶠ m in atTop, 0 ≤ B_Q (v n) (w (φ m)) :=
        hφ.tendsto_atTop.eventually (hvw_ev n)
      exact ge_of_tendsto h1 h2
    have hqq_lim : Tendsto (fun m => B_Q (w (φ m)) q) atTop (𝓝 (B_Q q q)) :=
      hBE_tend (fun m => w (φ m)) q hw_lim' q
    obtain ⟨m, hm⟩ := (hqq_lim.eventually (gt_mem_nhds hqq_neg)).exists
    have hneg : B_Q (v (φ m)) q < 0 := by
      rw [hvn_eq (φ m), map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_neg_of_pos_of_neg (hvA_pos (φ m)) hm
    linarith [hvq_nonneg (φ m)]
  · let q : Q := toE.symm qE
    have hw_lim' : Tendsto (fun m => toE ((r m)⁻¹ • w (φ m))) atTop (𝓝 (toE q)) := by
      have h1 : (fun m => (r m)⁻¹ • toE (w (φ m))) = (fun m => toE ((r m)⁻¹ • w (φ m))) :=
        funext fun m => (map_smul toE _ _).symm
      rw [h1] at hw_lim
      simpa only [q, toE.apply_symm_apply] using hw_lim
    have hq_ne : q ≠ 0 := fun h0 => hqE_ne (by rw [← toE.apply_symm_apply qE]; simp [q, h0])
    have hqH : B_Q q (qMap (numClass H')) = 0 := by
      have h1 := hBE_tend (fun m => (r m)⁻¹ • w (φ m)) q hw_lim' (qMap (numClass H'))
      have h2 : Tendsto (fun m => B_Q ((r m)⁻¹ • w (φ m)) (qMap (numClass H'))) atTop (𝓝 0) := by
        have hmul := (tendsto_inv_atTop_zero.comp hr_tend).mul
          (hwH_tend.comp hφ.tendsto_atTop)
        simpa [map_smul, smul_eq_mul] using hmul
      exact tendsto_nhds_unique h1 h2
    have hqq_neg : B_Q q q < 0 := hBQ_strict q hqH hq_ne
    have hvq_nonneg : ∀ n : ℕ, 0 ≤ B_Q (v n) q := fun n => by
      have h1 : Tendsto (fun m => B_Q (v n) ((r m)⁻¹ • w (φ m))) atTop (𝓝 (B_Q (v n) q)) := by
        have h := hBE_tend (fun m => (r m)⁻¹ • w (φ m)) q hw_lim' (v n)
        have heq1 : (fun m => B_Q ((r m)⁻¹ • w (φ m)) (v n)) =
            (fun m => B_Q (v n) ((r m)⁻¹ • w (φ m))) := funext fun m => hBQ_symm _ _
        rw [heq1, hBQ_symm q (v n)] at h
        exact h
      have h2 : ∀ᶠ m in atTop, 0 ≤ B_Q (v n) ((r m)⁻¹ • w (φ m)) := by
        filter_upwards [hφ.tendsto_atTop.eventually (hvw_ev n)] with m hm
        rw [map_smul, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr (hr_pos m).le) hm
      exact ge_of_tendsto h1 h2
    have hqq_lim : Tendsto (fun m => B_Q ((r m)⁻¹ • w (φ m)) q) atTop (𝓝 (B_Q q q)) :=
      hBE_tend (fun m => (r m)⁻¹ • w (φ m)) q hw_lim' q
    obtain ⟨m, hm⟩ := (hqq_lim.eventually (gt_mem_nhds hqq_neg)).exists
    have hneg : B_Q (v (φ m)) q < 0 := by
      have hmul_smul : ∀ (c : ℝ) (u₁ u₂ : Q), B_Q (c • u₁) u₂ = c * B_Q u₁ u₂ := fun c u₁ u₂ => by
        rw [B_Q.map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hm' : (r m)⁻¹ * B_Q (w (φ m)) q < 0 := by
        rw [← hmul_smul (r m)⁻¹ (w (φ m)) q]
        exact hm
      have h1 : B_Q (v (φ m)) q = B_Q (v (φ m)) (qMap (numClass A)) * B_Q (w (φ m)) q := by
        conv_lhs => rw [hvn_eq (φ m)]
        exact hmul_smul _ _ _
      have hw_neg : B_Q (w (φ m)) q < 0 := by
        by_contra hge
        push Not at hge
        have := mul_nonneg (inv_pos.mpr (hr_pos m)).le hge
        linarith
      rw [h1]
      exact mul_neg_of_pos_of_neg (hvA_pos (φ m)) hw_neg
    linarith [hvq_nonneg (φ m)]

private instance normalizedChain_down_finite {k : Type} [Field k]
    {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    {πS : S ⟶ Sp k} {f : S ⟶ S} (c : NormalizedChain πS f) (i l : ℕ) :
    IsFinite (c.down i l) := (c.finite_down i l).1

private instance normalizedChain_down_dominant {k : Type} [Field k]
    {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    {πS : S ⟶ Sp k} {f : S ⟶ S} (c : NormalizedChain πS f) (i l : ℕ) :
    IsDominant (c.down i l) := (c.finite_down i l).2

private theorem coverDegree_pos_finite_dom {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (f : X ⟶ Y) [IsFinite f] [IsDominant f] : 0 < coverDegree f := by
  unfold coverDegree
  let _ := f.mapFn.toAlgebra
  have hg : IsFinite (Sp.map f.mapFn) :=
    MorphismProperty.of_isPullback (DML.Ramification.generic_square f) (inferInstance : IsFinite f)
  have : Module.Finite Y.Fn X.Fn := (IsFinite.SpecMap_iff _).mp hg
  exact Module.finrank_pos

private theorem coverDegree_comp_finite_dom {X Y Z : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [AlgebraicGeometry.IsIntegral Z]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsFinite f] [IsDominant f] [IsFinite g] [IsDominant g] :
    coverDegree (f ≫ g) = coverDegree f * coverDegree g := by
  have : IsFinite (f ≫ g) := inferInstance
  have : IsDominant (f ≫ g) := inferInstance
  unfold coverDegree
  let _ := f.mapFn.toAlgebra
  let _ := g.mapFn.toAlgebra
  let _ := (f ≫ g).mapFn.toAlgebra
  have : IsScalarTower Z.Fn Y.Fn X.Fn := IsScalarTower.of_algebraMap_eq fun a => by
    change (f ≫ g).mapFn a = f.mapFn (g.mapFn a)
    rw [Scheme.Hom.mapFn_comp]
    rfl
  change Module.finrank Z.Fn X.Fn = Module.finrank Y.Fn X.Fn * Module.finrank Z.Fn Y.Fn
  rw [← Module.finrank_mul_finrank Z.Fn Y.Fn X.Fn, mul_comm]

private theorem coverDegree_eq_one_of_birat {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (f : X ⟶ Y) (hf : Birat f) [IsDominant f] : coverDegree f = 1 := by
  let _ := f.mapFn.toAlgebra
  unfold coverDegree
  let lin : Y.Fn ≃ₗ[Y.Fn] X.Fn := LinearEquiv.ofBijective (Algebra.ofId Y.Fn X.Fn) hf.bijective_mapFn
  have h1 : Module.finrank Y.Fn X.Fn = Module.finrank Y.Fn Y.Fn := lin.symm.finrank_eq
  rw [h1, Module.finrank_self]

/-- If `f z ∈ isoLocus f`, then `f.mapOs z` is bijective (local isomorphism on stalks). -/
private theorem birat_bijective_mapOs_of_mem_isoLocus {X Y : Scheme.{0}}
    (f : X ⟶ Y) [LocallyOfFiniteType f] (z : X) (hz : f z ∈ isoLocus f) :
    Function.Bijective (f.mapOs z) := by
  obtain ⟨U, hU, hzU⟩ := mem_isoLocus.mp hz
  have : IsIso (f ∣_ U) := hU
  have : IsOpenImmersion (f ∣_ U) := inferInstance
  let V := f ⁻¹ᵁ U
  let z' : V.toScheme := ⟨z, hzU⟩
  have hb : Function.Bijective ((V.ι ≫ f).mapOs z') := by
    have he : V.ι ≫ f = (f ∣_ U) ≫ U.ι := (morphismRestrict_ι f U).symm
    rw [he, Scheme.Hom.comp_mapOs]
    exact ((f ∣_ U).bijective_mapOs z').comp (U.ι.bijective_mapOs _)
  rw [Scheme.Hom.comp_mapOs] at hb
  constructor
  · intro a b hab
    apply hb.injective
    change V.ι.mapOs z' (f.mapOs z a) = V.ι.mapOs z' (f.mapOs z b)
    rw [hab]
  · intro b
    obtain ⟨a, ha⟩ := hb.surjective (V.ι.mapOs z' b)
    exact ⟨a, (V.ι.bijective_mapOs z').injective ha⟩

/-- A ring isomorphism `e : R ≃+* S` preserves module length of quotients by principal ideals. -/
private theorem length_quotient_span_ringEquiv {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) (a : R) :
    Module.length R (R ⧸ Ideal.span {a}) = Module.length S (S ⧸ Ideal.span {e a}) := by
  let _ : Algebra R S := e.toRingHom.toAlgebra
  have h1 : Module.length S (S ⧸ Ideal.span {e a}) = Module.length R (S ⧸ Ideal.span {e a}) :=
    (Module.length_eq_of_surjective e.surjective).symm
  rw [h1]
  let f : (R ⧸ Ideal.span {a}) →ₗ[R] (S ⧸ Ideal.span {e a}) :=
    { toFun := Ideal.quotientMap (Ideal.span {e a}) e (by
        rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
          Ideal.mem_span_singleton]
        exact ⟨1, by simp⟩)
      map_add' := map_add _
      map_smul' := fun r x => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk (Ideal.span {e a}) (e (r * b)) =
          Ideal.Quotient.mk (Ideal.span {e a}) (e r * e b)
        rw [map_mul] }
  have hf_bij : Function.Bijective f := by
    constructor
    · intro u v huv
      obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective u
      obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective v
      have hmem : e b₁ - e b₂ ∈ Ideal.span {e a} :=
        (Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero.mpr huv)
      have hmem' : e (b₁ - b₂) ∈ Ideal.span {e a} := by rwa [map_sub]
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem'
      have heq : b₁ - b₂ = a * e.symm q := by
        apply e.injective
        rw [map_sub, map_mul, e.apply_symm_apply]
        rw [← map_sub e]
        exact hq
      rw [Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton.mpr ⟨e.symm q, heq⟩
    · intro v
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective v
      exact ⟨Ideal.Quotient.mk (Ideal.span {a}) (e.symm w), by
        change Ideal.Quotient.mk (Ideal.span {e a}) (e (e.symm w)) = _
        rw [e.apply_symm_apply]⟩
  let lEquiv : (R ⧸ Ideal.span {a}) ≃ₗ[R] (S ⧸ Ideal.span {e a}) :=
    LinearEquiv.ofBijective f hf_bij
  let oIso : Submodule R (R ⧸ Ideal.span {a}) ≃o Submodule R (S ⧸ Ideal.span {e a}) :=
    { toFun := fun M => M.map lEquiv.toLinearMap
      invFun := fun N => N.comap lEquiv.toLinearMap
      left_inv := fun M => by
        ext x
        simp only [Submodule.mem_comap, Submodule.mem_map]
        exact ⟨fun ⟨y, hy, hyx⟩ => lEquiv.injective hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
      right_inv := fun N => by
        ext y
        simp only [Submodule.mem_map, Submodule.mem_comap]
        exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx, fun hy => ⟨lEquiv.symm y, by simpa using hy, lEquiv.apply_symm_apply y⟩⟩
      map_rel_iff' := fun {M₁ M₂} => by
        constructor
        · intro h x hx
          obtain ⟨y, hy, hyx⟩ := h ⟨x, hx, rfl⟩
          exact lEquiv.injective hyx ▸ hy
        · intro h y hy
          obtain ⟨x, hx, rfl⟩ := hy
          exact ⟨x, h hx, rfl⟩ }
  have hdim : Order.krullDim (Submodule R (R ⧸ Ideal.span {a})) =
      Order.krullDim (Submodule R (S ⧸ Ideal.span {e a})) :=
    Order.krullDim_eq_of_orderIso oIso
  simp only [Module.length, hdim]

/-- In the local ring `X.Os x`, if `t x` is a unit, every `s x` is an `X.Os x`-multiple of `t x`. -/
private theorem exists_smul_eq_of_isUnit {X : Scheme.{0}} (s t : X.Raw) (x : X)
    (ht : IsUnit (t x)) : ∃ r : X.Os x, s x = r • t x := by
  obtain ⟨U, hU⟩ := ht
  refine ⟨s x * (↑U⁻¹ : X.Os x), ?_⟩
  rw [mul_smul, smul_eq_mul, ← hU, smul_eq_mul, Units.inv_mul, mul_one]

/-- Every proper closed subset of an integral projective curve over a field `k` is finite. -/
private theorem proper_closed_curve_finite {k : Type} [Field k]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp k) [IsProjective π] (dx : topologicalKrullDim X = 1)
    {Z : Set X} (hZ_cl : IsClosed Z) (hZ_ne : Z ≠ Set.univ) : Z.Finite := by
  classical
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  obtain ⟨C, hC_fin, hC_cl, hC_irr, hC_eq⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hZ_cl
  let _ := hC_fin.to_subtype
  let g : C → X := fun c => (hC_irr c.1 c.2).genericPoint
  apply (Set.finite_range g).subset
  intro z hz
  obtain ⟨Y, hYC, hzY⟩ := hC_eq.le hz
  let y₀ : X := g ⟨Y, hYC⟩
  have hg_gen : IsGenericPoint y₀ Y := (hC_irr Y hYC).isGenericPoint_genericPoint (hC_cl Y hYC)
  have hgen_ne : genericPoint X ≠ y₀ := fun heq => by
    have hmem : genericPoint X ∈ Z := hC_eq ▸ Set.mem_sUnion.mpr ⟨Y, hYC, heq ▸ hg_gen.mem⟩
    exact hZ_ne (eq_univ_of_univ_subset fun w _ => (genericPoint_specializes w).mem_closed hZ_cl hmem)
  have hlt1 : Order.height y₀ < ((1 : ℕ) : ℕ∞) := by
    have hgen_ht : Order.height (genericPoint X) = ((1 : ℕ) : ℕ∞) := by
      have h := dx
      rw [Scheme.dim_eq_height (x := genericPoint X) (fun w => genericPoint_specializes w)] at h
      exact WithBot.coe_injective h
    rw [← hgen_ht]
    exact Order.height_strictMono
      ⟨genericPoint_specializes y₀, fun h => hgen_ne (h.antisymm (genericPoint_specializes y₀)).eq.symm⟩
      (π.height_lt_top _)
  have hy0 : Order.height y₀ = 0 := Order.lt_one_iff.mp hlt1
  have hY_sub : ∀ w ∈ Y, w = y₀ := fun w hw => by
    by_contra hne
    have hlt : Order.height w < Order.height y₀ :=
      Order.height_strictMono
        ⟨hg_gen.specializes hw, fun h => hne (h.antisymm (hg_gen.specializes hw)).eq⟩
        (π.height_lt_top _)
    rw [hy0] at hlt
    exact not_lt_of_ge bot_le hlt
  exact ⟨⟨Y, hYC⟩, (hY_sub z hzY).symm⟩

/-- On an integral projective curve over an infinite field, for any ample line bundle `A` and
any finite set `S` of points, there exist `n > 0` and a regular section `s` of `A ^ n` that is
a unit at every point of `S` (and nonzero). -/
private theorem exists_section_unit_on_finset {k : Type} [Field k] [Infinite k]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp k) [IsProjective π] (_dx : topologicalKrullDim X = 1)
    {A : X.Line} (hA : A.IsAmple) (S : Finset X) :
    ∃ (n : ℕ) (s : X.Raw), 0 < n ∧ (A ^ n).Reg s ∧ s ≠ 0 ∧ ∀ y ∈ S, IsUnit (s y) := by
  classical
  have := IsProjective.isProper π
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨n, hn_pos, s, hs_reg, hs_u, _, _⟩ :=
      hA.exists_unitOpen_le (x := genericPoint X) (U := ⊤) trivial
    have hs_ne : s ≠ 0 := fun e => (hs_reg.mem_unitOpen.mp hs_u).ne_zero (congrFun e _)
    exact ⟨n, s, hn_pos, hs_reg, hs_ne, by simp⟩
  | @insert y S hy ih =>
    obtain ⟨n₁, s₁, hn₁, hs₁_reg, hs₁_ne, hs₁_u⟩ := ih
    by_cases hy_gen : y = genericPoint X
    · refine ⟨n₁, s₁, hn₁, hs₁_reg, hs₁_ne, fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hzS
      · rw [hy_gen]; exact gen_unit_of_ne hs₁_reg hs₁_ne
      · exact hs₁_u z hzS
    · obtain ⟨n₂, hn₂, s₂, hs₂_reg, hs₂_y_mem, _, _⟩ :=
        hA.exists_unitOpen_le (x := y) (U := ⊤) trivial
      have hs₂_y_u : IsUnit (s₂ y) := hs₂_reg.mem_unitOpen.mp hs₂_y_mem
      have hs₂_gen_u : IsUnit (s₂ (genericPoint X)) :=
        hs₂_reg.mem_unitOpen.mp ((genericPoint_specializes y).mem_open (X.unitOpen s₂).isOpen hs₂_y_mem)
      let n := n₁ * n₂
      let t₁ : X.Raw := s₁ ^ n₂
      let t₂ : X.Raw := s₂ ^ n₁
      have ht₁_reg : (A ^ n).Reg t₁ := by
        have hpow : A ^ n = (A ^ n₁) ^ n₂ := by
          dsimp only [n]
          rw [← zpow_natCast A (n₁ * n₂), ← zpow_natCast (A ^ n₁) n₂,
            ← zpow_natCast A n₁, ← zpow_mul, Nat.cast_mul]
        rw [hpow]
        exact hs₁_reg.pow n₂
      have ht₂_reg : (A ^ n).Reg t₂ := by
        have hpow : A ^ n = (A ^ n₂) ^ n₁ := by
          dsimp only [n]
          rw [← zpow_natCast A (n₁ * n₂), ← zpow_natCast (A ^ n₂) n₁,
            ← zpow_natCast A n₂, ← zpow_mul, Nat.cast_mul, mul_comm]
        rw [hpow]
        exact hs₂_reg.pow n₁
      have ht₂_y_u : IsUnit (t₂ y) := hs₂_y_u.pow n₁
      have ht₂_ne : t₂ ≠ 0 := fun e => by
        have h0 : (s₂ (genericPoint X)) ^ n₁ = 0 := congrFun e (genericPoint X)
        exact hs₂_gen_u.ne_zero ((pow_eq_zero_iff hn₁.ne').mp h0)
      have ht₂_gen_u : IsUnit (X.atGen t₂) := gen_unit_of_ne ht₂_reg ht₂_ne
      let u₂ := ht₂_gen_u.unit
      let r_gen : X.Fn := X.atGen t₁ * (↑u₂⁻¹ : X.Fn)
      have hr_gen_eq : X.atGen t₁ = r_gen * X.atGen t₂ := by
        dsimp only [r_gen]
        rw [mul_assoc]
        have hinv : (↑u₂⁻¹ : X.Fn) * X.atGen t₂ = 1 := by
          have : X.atGen t₂ = (u₂ : X.Fn) := rfl
          rw [this]
          exact u₂.inv_mul
        rw [hinv, mul_one]
      obtain ⟨r_y, hr_y_eq⟩ := exists_smul_eq_of_isUnit t₁ t₂ y ht₂_y_u
      have hex_rz : ∀ z : X, IsUnit (t₂ z) → ∃ r : X.Os z, t₁ z = r • t₂ z := fun z hz =>
        exists_smul_eq_of_isUnit t₁ t₂ z hz
      let q_z : ∀ z : X, X.Os z →+* (X.Os z ⧸ maximalIdeal (X.Os z)) :=
        fun z => Ideal.Quotient.mk (maximalIdeal (X.Os z))
      let ι_z : ∀ z : X, k →+* (X.Os z ⧸ maximalIdeal (X.Os z)) :=
        fun z => (q_z z).comp (π.spOs z)
      let bad_gen : Set k := {c : k | π.spFn c = -r_gen}
      let bad_y : Set k := {c : k | ι_z y c = -q_z y r_y}
      let S_u : Finset X := S.filter (fun z => IsUnit (t₂ z))
      let bad_z : X → Set k := fun z =>
        ⋃ (hz : z ∈ S_u),
          {c : k | ι_z z c = -q_z z (Classical.choose (hex_rz z (Finset.mem_filter.mp hz).2))}
      let bad_S : Set k := ⋃ z ∈ (S_u : Set X), bad_z z
      have hbad_gen_fin : bad_gen.Finite :=
        (Set.finite_singleton (-r_gen)).preimage (RingHom.injective _).injOn
      have hbad_y_fin : bad_y.Finite :=
        (Set.finite_singleton (-q_z y r_y)).preimage (RingHom.injective (ι_z y)).injOn
      have hbad_S_fin : bad_S.Finite := by
        refine Set.Finite.biUnion S_u.finite_toSet (fun z _ => ?_)
        exact Set.finite_iUnion fun hz =>
          (Set.finite_singleton _).preimage (RingHom.injective (ι_z z)).injOn
      let bad : Set k := bad_gen ∪ bad_y ∪ bad_S
      have hbad_fin : bad.Finite := (hbad_gen_fin.union hbad_y_fin).union hbad_S_fin
      obtain ⟨c, hc_not⟩ := hbad_fin.eventually_cofinite_notMem.exists
      have hc_gen : π.spFn c ≠ -r_gen := fun h => hc_not (Or.inl (Or.inl h))
      have hc_y : ι_z y c ≠ -q_z y r_y := fun h => hc_not (Or.inl (Or.inr h))
      have hc_S : ∀ (z : X) (hz : z ∈ S_u),
          ι_z z c ≠ -q_z z (Classical.choose (hex_rz z (Finset.mem_filter.mp hz).2)) := by
        intro z hz h
        exact hc_not (Or.inr (Set.mem_biUnion hz (Set.mem_iUnion.mpr ⟨hz, h⟩)))
      let cRaw : X.Raw := π.spCoord c
      have hcRaw_reg : (1 : X.Line).Reg cRaw := fun x => X.regAt_𝒪.mpr (π.regAt_spCoord c x)
      let s : X.Raw := t₁ + cRaw * t₂
      have hs_reg : (A ^ n).Reg s := ht₁_reg.add (by simpa using hcRaw_reg.mul ht₂_reg)
      have heval_s : ∀ z : X, s z = t₁ z + π.spOs z c • t₂ z := fun z => by
        change t₁ z + (cRaw * t₂) z = t₁ z + π.spOs z c • t₂ z
        have h1 : (cRaw * t₂) z = cRaw z * t₂ z := rfl
        have h2 : cRaw z = π.spOs z c := (Scheme.Hom.spOs_apply π z c).symm
        rw [h1, h2, smul_eq_mul]
      have hs_ne : s ≠ 0 := by
        intro hs0
        have hat0 : X.atGen s = 0 := congrArg X.atGen hs0
        have hat : X.atGen s = (r_gen + π.spFn c) * X.atGen t₂ := by
          change X.atGen t₁ + X.atGen cRaw * X.atGen t₂ = (r_gen + π.spFn c) * X.atGen t₂
          have hsp : X.atGen cRaw = π.spFn c := rfl
          rw [hsp, hr_gen_eq, add_mul]
        rw [hat0] at hat
        have hprod0 : (r_gen + π.spFn c) * X.atGen t₂ = 0 := hat.symm
        have hsum_ne : r_gen + π.spFn c ≠ 0 := fun h0 => hc_gen (eq_neg_of_add_eq_zero_right h0)
        exact (mul_ne_zero hsum_ne ht₂_gen_u.ne_zero) hprod0
      refine ⟨n, s, Nat.mul_pos hn₁ hn₂, hs_reg, hs_ne, fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with hzy | hzS
      · subst hzy
        rw [heval_s z, hr_y_eq, ← add_smul, smul_eq_mul]
        have hq_ne : q_z z (r_y + π.spOs z c) ≠ 0 := by
          rw [map_add]
          exact fun h0 => hc_y (eq_neg_of_add_eq_zero_right h0)
        have hr_u : IsUnit (r_y + π.spOs z c) := by
          by_contra hnu
          have hmem : r_y + π.spOs z c ∈ maximalIdeal (X.Os z) := (mem_maximalIdeal _).mpr hnu
          exact hq_ne ((Submodule.Quotient.mk_eq_zero _).mpr hmem)
        exact hr_u.mul ht₂_y_u
      · by_cases ht₂_uz : IsUnit (t₂ z)
        · have hzu : z ∈ S_u := Finset.mem_filter.mpr ⟨hzS, ht₂_uz⟩
          have hrz_eq := Classical.choose_spec (hex_rz z ht₂_uz)
          rw [heval_s z, hrz_eq, ← add_smul, smul_eq_mul]
          have hq_ne : q_z z (Classical.choose (hex_rz z ht₂_uz) + π.spOs z c) ≠ 0 := by
            rw [map_add]
            exact fun h0 => hc_S z hzu (eq_neg_of_add_eq_zero_right h0)
          have hr_u : IsUnit (Classical.choose (hex_rz z ht₂_uz) + π.spOs z c) := by
            by_contra hnu
            have hmem : Classical.choose (hex_rz z ht₂_uz) + π.spOs z c ∈ maximalIdeal (X.Os z) :=
              (mem_maximalIdeal _).mpr hnu
            exact hq_ne ((Submodule.Quotient.mk_eq_zero _).mpr hmem)
          exact hr_u.mul ht₂_uz
        · have ht₂_mem : t₂ z ∈ maximalIdeal (X.Os z) := (mem_maximalIdeal _).mpr ht₂_uz
          have h2_mem : π.spOs z c • t₂ z ∈ maximalIdeal (X.Os z) :=
            Submodule.smul_mem _ _ ht₂_mem
          have ht₁_uz : IsUnit (t₁ z) := (hs₁_u z hzS).pow n₂
          by_contra hnu
          have hs_mem : s z ∈ maximalIdeal (X.Os z) := (mem_maximalIdeal _).mpr hnu
          rw [heval_s z] at hs_mem
          have ht₁_mem : t₁ z ∈ maximalIdeal (X.Os z) := by
            have hsub := Ideal.sub_mem _ hs_mem h2_mem
            simpa using hsub
          exact (notMem_maximalIdeal.mpr ht₁_uz) ht₁_mem

/-- On a smooth projective curve over an algebraically closed field, the degree of `L` restricted
to a `CurveModel` of a prime curve `x` equals its weight `weight L x`. -/
theorem curveModel_deg_eq_weight {k : Type} [Field k] [IsAlgClosed k]
    {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    (πS : S ⟶ Sp k) [IsProjective πS] [Smooth πS]
    {x : S} (hx : Order.height x = 1) (cm : CurveModel πS x) (L : S.Line) :
    degree (cm.map.lineMap L) = weight L x := by
  classical
  have := IsProjective.isProper πS
  have := IsProjective.of_isClosedImmersion (incl x)
  have := IsProjective.comp (incl x) πS
  have := LocallyOfFiniteType.isLocallyNoetherian πS
  have := LocallyOfFiniteType.isLocallyNoetherian (incl x ≫ πS)
  have hj_fin : IsFinite cm.j := cm.finite
  have hj_dom : IsDominant cm.j := cm.birat.isDominant
  have hj_surj : Function.Surjective cm.j := by
    have hcl : IsClosed (range cm.j) := cm.j.isClosedMap.isClosed_range
    have huniv : range cm.j = Set.univ := by
      rw [← hcl.closure_eq]
      exact hj_dom.denseRange.closure_eq
    intro y
    have hy : y ∈ range cm.j := by rw [huniv]; trivial
    exact hy
  have hvan_zero : ∀ {Z : Scheme.{0}} {t : Z.Raw} {z : Z}, IsUnit (t z) → vanishing t z = 0 := by
    intro Z t z htu
    rw [vanishing, Ideal.span_singleton_eq_top.mpr htu]
    have : Subsingleton (Z.Os z ⧸ (⊤ : Ideal (Z.Os z))) := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [Ideal.Quotient.eq]; trivial
    exact Module.length_eq_zero
  -- First prove `degree (cm.j.lineMap B) = degree B` for every ample line bundle `B` on `locus x`.
  have hample_eq : ∀ (B : (locus x).Line), B.IsAmple → degree (cm.j.lineMap B) = degree B := by
    intro B hB_amp
    let U_iso : (locus x).Opens := isoLocus cm.j
    have hZ_cl : IsClosed ((U_iso : Set (locus x))ᶜ) := U_iso.isOpen.isClosed_compl
    have hZ_ne : ((U_iso : Set (locus x))ᶜ) ≠ Set.univ := fun h => by
      have hmem : genericPoint (locus x) ∈ (U_iso : Set (locus x))ᶜ := by rw [h]; trivial
      exact hmem (Birat.genericPoint_mem_isoLocus cm.birat)
    have hZ_fin : ((U_iso : Set (locus x))ᶜ).Finite :=
      proper_closed_curve_finite (incl x ≫ πS) (locus_dim x hx) hZ_cl hZ_ne
    let Z_fin : Finset (locus x) := hZ_fin.toFinset
    obtain ⟨n, s, hn_pos, hs_reg, hs_ne, hs_u⟩ :=
      exists_section_unit_on_finset (incl x ≫ πS) (locus_dim x hx) hB_amp Z_fin
    have hvan : ∀ z : cm.C, vanishing (cm.j.rawMap s) z = vanishing s (cm.j z) := fun z => by
      by_cases hz : cm.j z ∈ U_iso
      · have hbij : Function.Bijective (cm.j.mapOs z) :=
          birat_bijective_mapOs_of_mem_isoLocus cm.j z hz
        let e : (locus x).Os (cm.j z) ≃+* cm.C.Os z := RingEquiv.ofBijective (cm.j.mapOs z) hbij
        have hraw : (cm.j.rawMap s) z = e (s (cm.j z)) := rfl
        rw [vanishing, vanishing, hraw]
        exact (length_quotient_span_ringEquiv e (s (cm.j z))).symm
      · have hyS : cm.j z ∈ Z_fin := hZ_fin.mem_toFinset.mpr hz
        have hsu : IsUnit (s (cm.j z)) := hs_u (cm.j z) hyS
        have htu : IsUnit ((cm.j.rawMap s) z) := (cm.j.isUnit_rawMap s z).mpr hsu
        rw [hvan_zero htu, hvan_zero hsu]
    have hj_inj_on_iso : ∀ {z₁ z₂ : cm.C}, cm.j z₁ ∈ U_iso → cm.j z₁ = cm.j z₂ → z₁ = z₂ := by
      intro z₁ z₂ hz₁ heq
      obtain ⟨U, hU, hz₁U⟩ := mem_isoLocus.mp hz₁
      have : IsIso (cm.j ∣_ U) := hU
      let V := cm.j ⁻¹ᵁ U
      have hz₁V : z₁ ∈ V := hz₁U
      have hz₂V : z₂ ∈ V := by show cm.j z₂ ∈ U; rw [← heq]; exact hz₁U
      have hι : ∀ z : V.toScheme, U.ι ((cm.j ∣_ U) z) = cm.j z.1 := fun z =>
        (Scheme.Hom.comp_apply (cm.j ∣_ U) U.ι z).symm.trans
          ((congrFun (congrArg (fun g : V.toScheme ⟶ locus x => (g : V.toScheme → locus x))
            (morphismRestrict_ι cm.j U)) z).trans
            (Scheme.Hom.comp_apply V.ι cm.j z))
      have h_app : (cm.j ∣_ U) ⟨z₁, hz₁V⟩ = (cm.j ∣_ U) ⟨z₂, hz₂V⟩ :=
        Subtype.ext ((hι ⟨z₁, hz₁V⟩).trans (heq.trans (hι ⟨z₂, hz₂V⟩).symm))
      have hsub := (cm.j ∣_ U).injective h_app
      exact congrArg Subtype.val hsub
    let t : cm.C.Raw := cm.j.rawMap s
    have ht_reg : (cm.j.lineMap (B ^ n)).Reg t := hs_reg.pull cm.j
    have ht_ne : t ≠ 0 := by
      intro e
      have h1 : cm.C.atGen t = 0 := congrArg cm.C.atGen e
      rw [Scheme.Hom.atGen_rawMap cm.j s] at h1
      have h2 : (locus x).atGen s = 0 := (map_eq_zero_iff _ cm.j.mapFn.injective).mp h1
      exact (gen_unit_of_ne hs_reg hs_ne).ne_zero h2
    have hz_fin : FiniteZeros t :=
      finiteZeros (cm.map ≫ πS) (dim_curve cm.smooth).le ht_reg ht_ne
    have hy_fin : FiniteZeros s :=
      finiteZeros (incl x ≫ πS) (locus_dim x hx).le hs_reg hs_ne
    have hzeros_eq : zeros t = zeros s := by
      have hsupp_z : Function.support (fun z => (vanishing t z).toNat) ⊆
          (hz_fin.finite.toFinset : Set cm.C) :=
        fun z hz => hz_fin.finite.mem_toFinset.mpr (fun h0 => hz (by simp [h0]))
      have hsupp_y : Function.support (fun y => (vanishing s y).toNat) ⊆
          (hy_fin.finite.toFinset : Set (locus x)) :=
        fun y hy => hy_fin.finite.mem_toFinset.mpr (fun h0 => hy (by simp [h0]))
      have hs1 : zeros t = ∑ z ∈ hz_fin.finite.toFinset, (vanishing t z).toNat :=
        finsum_eq_sum_of_support_subset (fun z => (vanishing t z).toNat) hsupp_z
      have hs2 : zeros s = ∑ y ∈ hy_fin.finite.toFinset, (vanishing s y).toNat :=
        finsum_eq_sum_of_support_subset (fun y => (vanishing s y).toNat) hsupp_y
      rw [hs1, hs2]
      refine Finset.sum_bij (fun z _ => cm.j z) ?_ ?_ ?_ ?_
      · intro z hz
        rw [Set.Finite.mem_toFinset, Function.mem_support] at hz ⊢
        intro h0
        exact hz (by rw [hvan z, h0])
      · intro z₁ _ z₂ hz₂ heq
        rw [Set.Finite.mem_toFinset, Function.mem_support] at hz₂
        have hnot_u : ¬ IsUnit (s (cm.j z₂)) := fun hu => by
          have htu := (cm.j.isUnit_rawMap s z₂).mpr hu
          have h0 : vanishing t z₂ = 0 := hvan_zero htu
          exact hz₂ (by rw [h0])
        have hy_iso : cm.j z₂ ∈ U_iso := by
          by_contra hnot
          exact hnot_u (hs_u (cm.j z₂) (hZ_fin.mem_toFinset.mpr hnot))
        have hz₁_iso : cm.j z₁ ∈ U_iso := heq.symm ▸ hy_iso
        exact hj_inj_on_iso hz₁_iso heq
      · intro y hy
        rw [Set.Finite.mem_toFinset, Function.mem_support] at hy
        have hnot_u : ¬ IsUnit (s y) := fun hu =>
          hy (by rw [hvan_zero hu])
        have hy_iso : y ∈ U_iso := by
          by_contra hnot
          exact hnot_u (hs_u y (hZ_fin.mem_toFinset.mpr hnot))
        obtain ⟨z, rfl⟩ := hj_surj y
        refine ⟨z, ?_, rfl⟩
        rw [Set.Finite.mem_toFinset, Function.mem_support]
        intro h0
        exact hy (by rw [hvan z] at h0; exact h0)
      · intro z _
        rw [hvan z]
    have hdeg_eq : (n : ℤ) * degree (cm.j.lineMap B) = (n : ℤ) * degree B := by
      have h1 := degree_eq_zeros (cm.map ≫ πS) (dim_curve cm.smooth) ht_reg ht_ne
      rw [map_pow, Numeric.power_degree (cm.map ≫ πS) (dim_curve cm.smooth), hzeros_eq] at h1
      have h2 := degree_eq_zeros (incl x ≫ πS) (locus_dim x hx) hs_reg hs_ne
      rw [Numeric.power_degree (incl x ≫ πS) (locus_dim x hx)] at h2
      exact h1.trans h2.symm
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hn_pos.ne') hdeg_eq
  -- Extend from ample bundles on `locus x` to all `L : S.Line` via `curve_pull_proportional`.
  obtain ⟨H, hH_va⟩ := IsProjective.exists_isVeryAmple πS
  have hH_amp : H.IsAmple := ample_of_very hH_va
  have hH_loc_amp : ((incl x).lineMap H).IsAmple := hH_amp.pull_affine (incl x)
  have hH_eq : degree (cm.j.lineMap ((incl x).lineMap H)) = degree ((incl x).lineMap H) :=
    hample_eq _ hH_loc_amp
  obtain ⟨m, hm_va⟩ := (hH_amp.eventually_isVeryAmple_mul L πS).exists
  have hL₁_amp : ((incl x).lineMap (H ^ m * L)).IsAmple :=
    (ample_of_very hm_va).pull_affine (incl x)
  have hprop := DML.Numeric.curve_pull_proportional (incl x ≫ πS) (locus_dim x hx)
    (cm.map ≫ πS) (dim_curve cm.smooth) cm.j ((incl x).lineMap H) hH_loc_amp
  have hL₁_eq : degree (cm.j.lineMap ((incl x).lineMap (H ^ m * L))) =
      degree ((incl x).lineMap (H ^ m * L)) := by
    refine mul_right_cancel₀ hprop.1.ne' ?_
    have hmul : degree (cm.j.lineMap ((incl x).lineMap (H ^ m * L))) *
        degree (cm.j.lineMap ((incl x).lineMap H)) =
        degree ((incl x).lineMap (H ^ m * L)) * degree (cm.j.lineMap ((incl x).lineMap H)) := by
      calc degree (cm.j.lineMap ((incl x).lineMap (H ^ m * L))) *
              degree (cm.j.lineMap ((incl x).lineMap H))
          = degree (cm.j.lineMap ((incl x).lineMap (H ^ m * L))) *
              degree ((incl x).lineMap H) := by rw [hH_eq]
        _ = degree (cm.j.lineMap ((incl x).lineMap H)) *
              degree ((incl x).lineMap (H ^ m * L)) := hprop.2 _
        _ = degree ((incl x).lineMap (H ^ m * L)) *
              degree (cm.j.lineMap ((incl x).lineMap H)) := mul_comm _ _
    exact hmul
  have hcm_comp : ∀ M : S.Line, cm.j.lineMap ((incl x).lineMap M) = cm.map.lineMap M := fun M => by
    change (cm.j.lineMap.comp (incl x).lineMap) M = cm.map.lineMap M
    rw [← Scheme.Hom.comp_lineMap]
  have hdeg_sum_cm : degree (cm.map.lineMap (H ^ m * L)) =
      (m : ℤ) * degree (cm.map.lineMap H) + degree (cm.map.lineMap L) := by
    rw [map_mul, map_pow, degree_mul (cm.map ≫ πS) (dim_curve cm.smooth),
      Numeric.power_degree (cm.map ≫ πS) (dim_curve cm.smooth)]
  have hdeg_sum_loc : degree ((incl x).lineMap (H ^ m * L)) =
      (m : ℤ) * degree ((incl x).lineMap H) + degree ((incl x).lineMap L) := by
    rw [map_mul, map_pow, degree_mul (incl x ≫ πS) (locus_dim x hx),
      Numeric.power_degree (incl x ≫ πS) (locus_dim x hx)]
  have hH_cm : degree (cm.map.lineMap H) = degree ((incl x).lineMap H) := by
    rw [← hcm_comp]; exact hH_eq
  have hL₁_cm : degree (cm.map.lineMap (H ^ m * L)) = degree ((incl x).lineMap (H ^ m * L)) := by
    rw [← hcm_comp]; exact hL₁_eq
  rw [hdeg_sum_cm, hdeg_sum_loc, hH_cm] at hL₁_cm
  exact add_left_cancel hL₁_cm

/-- Uniform ratio bound on curve degrees along any `NormalizedChain`: for any ample line bundles
`H` and `L`, there exists `M > 0` such that `(c.deg L i : ℝ) ≤ M * (c.deg H i : ℝ)` for all `i`. -/
theorem chain_deg_ratio_bound {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    (πS : S ⟶ Sp k) [IsProjective πS] [Smooth πS] (dimS : topologicalKrullDim S = 2)
    (f : S ⟶ S) (c : NormalizedChain πS f)
    {H L : S.Line} (hH : H.IsAmple) (hL : L.IsAmple) :
    ∃ M : ℝ, 0 < M ∧ ∀ i : ℕ, (c.deg L i : ℝ) ≤ M * (c.deg H i : ℝ) := by
  obtain ⟨M, hM_pos, hM⟩ := exists_weight_ratio_bound πS dimS hH hL
  refine ⟨M, hM_pos, fun i => ?_⟩
  have hL_eq : c.deg L i = weight L (c.x i) :=
    curveModel_deg_eq_weight πS (c.prime i) (c.curves i) L
  have hH_eq : c.deg H i = weight H (c.x i) :=
    curveModel_deg_eq_weight πS (c.prime i) (c.curves i) H
  rw [hL_eq, hH_eq]
  exact hM (c.x i) (c.prime i)

/-- Projection formula for arbitrary line bundles `L` along a single step `c.step i` of a
`NormalizedChain`. -/
theorem geom_chain_step_deg {k : Type} [Field k] [IsAlgClosed k]
    {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    {πS : S ⟶ Sp k} {f : S ⟶ S} (hf : f ≫ πS = πS) (c : NormalizedChain πS f) (L : S.Line) (i : ℕ) :
    (coverDegree (c.step i) : ℤ) * degree ((c.ν i).lineMap L) =
      degree ((c.ν (i + 1)).lineMap (f.lineMap L)) := by
  have hi := (c.curves i).smooth
  have hj := (c.curves (i + 1)).smooth
  have := hi.smooth
  have := hj.smooth
  have : Flat (c.step i) := (c.step i).flat_of_smooth_lqf (c.base (i + 1)) (c.base i)
    (fun x => by rw [hi.rdim, hj.rdim])
  have eq : c.step i ≫ c.base i = c.base (i + 1) := by
    unfold NormalizedChain.base NormalizedChain.ν
    rw [← Category.assoc, c.comm, Category.assoc, hf]
  have h := flat_projection (c.base i) (dim_curve hi) (c.base (i + 1)) (dim_curve hj)
    (c.step i) eq ((c.ν i).lineMap L)
  have hc : (c.step i).lineMap ((c.ν i).lineMap L) = (c.ν (i + 1)).lineMap (f.lineMap L) := by
    change ((c.step i).lineMap.comp (c.ν i).lineMap) L = (c.ν (i + 1)).lineMap (f.lineMap L)
    rw [← Scheme.Hom.comp_lineMap, c.comm, Scheme.Hom.comp_lineMap]
    rfl
  rw [hc] at h
  exact h.symm

private theorem coverDegree_down_zero {k : Type} [Field k]
    {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    {πS : S ⟶ Sp k} {f : S ⟶ S} (c : NormalizedChain πS f) (i : ℕ) :
    coverDegree (c.down i 0) = 1 := by
  change coverDegree (𝟙 (c.E i)) = 1
  unfold coverDegree
  rw [Scheme.Hom.mapFn_id]
  exact Module.finrank_self _

private theorem coverDegree_step_congr {k : Type} [Field k]
    {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    {πS : S ⟶ Sp k} {f : S ⟶ S} (c : NormalizedChain πS f)
    {i j : ℕ} (h : i = j) :
    coverDegree (c.step i) = coverDegree (c.step j) := by
  subst h; rfl

private theorem coverDegree_down_congr {k : Type} [Field k]
    {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    {πS : S ⟶ Sp k} {f : S ⟶ S} (c : NormalizedChain πS f)
    {i j : ℕ} (h : i = j) (l : ℕ) :
    coverDegree (c.down i l) = coverDegree (c.down j l) := by
  subst h; rfl

/-- Multiplicative composition law for `coverDegree` along `NormalizedChain.down`. -/
theorem coverDegree_down_add {k : Type} [Field k]
    {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    {πS : S ⟶ Sp k} {f : S ⟶ S} (c : NormalizedChain πS f)
    (i l₁ l₂ : ℕ) :
    coverDegree (c.down i (l₁ + l₂)) = coverDegree (c.down i l₁) * coverDegree (c.down (i + l₁) l₂) := by
  induction l₂ with
  | zero =>
    rw [Nat.add_zero, coverDegree_down_zero, mul_one]
  | succ l₂ ih =>
    have hcomp1 : coverDegree (c.down i (l₁ + (l₂ + 1))) =
        coverDegree (c.step (i + (l₁ + l₂))) * coverDegree (c.down i (l₁ + l₂)) :=
      coverDegree_comp_finite_dom (c.step (i + (l₁ + l₂))) (c.down i (l₁ + l₂))
    have hcomp2 : coverDegree (c.down (i + l₁) (l₂ + 1)) =
        coverDegree (c.step (i + l₁ + l₂)) * coverDegree (c.down (i + l₁) l₂) :=
      coverDegree_comp_finite_dom (c.step (i + l₁ + l₂)) (c.down (i + l₁) l₂)
    have hstep := coverDegree_step_congr c (show i + (l₁ + l₂) = i + l₁ + l₂ by omega)
    calc coverDegree (c.down i (l₁ + (l₂ + 1)))
        = coverDegree (c.step (i + (l₁ + l₂))) * coverDegree (c.down i (l₁ + l₂)) := hcomp1
      _ = coverDegree (c.step (i + l₁ + l₂)) *
            (coverDegree (c.down i l₁) * coverDegree (c.down (i + l₁) l₂)) := by rw [hstep, ih]
      _ = coverDegree (c.down i l₁) *
            (coverDegree (c.step (i + l₁ + l₂)) * coverDegree (c.down (i + l₁) l₂)) := by ring
      _ = coverDegree (c.down i l₁) * coverDegree (c.down (i + l₁) (l₂ + 1)) := by rw [← hcomp2]

/-- Projection formula for arbitrary line bundles `L` along `c.down i s`:
`coverDegree (c.down i s) * degree ((c.ν i).lineMap L) = degree ((c.ν (i + s)).lineMap ((morphismIterate f s).lineMap L))`. -/
theorem geom_chain_down_deg {k : Type} [Field k] [IsAlgClosed k]
    {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    {πS : S ⟶ Sp k} {f : S ⟶ S} (hf : f ≫ πS = πS) (c : NormalizedChain πS f) (L : S.Line) (i s : ℕ) :
    (coverDegree (c.down i s) : ℤ) * degree ((c.ν i).lineMap L) =
      degree ((c.ν (i + s)).lineMap ((morphismIterate f s).lineMap L)) := by
  induction s generalizing L i with
  | zero =>
    have h0 : (c.ν (i + 0)).lineMap ((morphismIterate f 0).lineMap L) = (c.ν i).lineMap L := by
      have hi0 : c.ν (i + 0) = c.ν i := by congr 1
      rw [hi0, morphismIterate, Scheme.Hom.id_lineMap]
      rfl
    rw [h0, coverDegree_down_zero, Nat.cast_one, one_mul]
  | succ s ih =>
    have hprev := ih L i
    have hsucc_gen : ∀ n : ℕ, morphismIterate f (n + 1) = f ≫ morphismIterate f n := fun n => by
      induction n with
      | zero => simp [morphismIterate]
      | succ n ihn =>
        change morphismIterate f (n + 1) ≫ f = f ≫ (morphismIterate f n ≫ f)
        rw [ihn, Category.assoc]
    have hsucc : morphismIterate f (s + 1) = f ≫ morphismIterate f s := hsucc_gen s
    have hcd : coverDegree (c.down i (s + 1)) = coverDegree (c.step (i + s)) * coverDegree (c.down i s) :=
      coverDegree_comp_finite_dom (c.step (i + s)) (c.down i s)
    have hstep := geom_chain_step_deg hf c ((morphismIterate f s).lineMap L) (i + s)
    have hcl : (f ≫ morphismIterate f s).lineMap L = f.lineMap ((morphismIterate f s).lineMap L) :=
      congrFun (congrArg DFunLike.coe (Scheme.Hom.comp_lineMap f (morphismIterate f s))) L
    have hline : (c.ν (i + (s + 1))).lineMap ((morphismIterate f (s + 1)).lineMap L) =
        (c.ν (i + s + 1)).lineMap (f.lineMap ((morphismIterate f s).lineMap L)) := by
      have hi1 : c.ν (i + (s + 1)) = c.ν (i + s + 1) := by congr 1
      rw [hi1, hsucc, hcl]
    rw [hline, hcd, Nat.cast_mul, mul_assoc, hprev, hstep]

/-- On a 2-dimensional irreducible Noetherian scheme, any proper closed subset contains only
finitely many height-1 points. -/
theorem height_one_in_closed_finite {k : Type} [Field k] {S : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral S] [AlgebraicGeometry.IsNoetherian S]
    (πS : S ⟶ Sp k) [LocallyOfFiniteType πS]
    (dimS : topologicalKrullDim S = 2)
    {Z : Set S} (hZ_cl : IsClosed Z) (hZ_ne : Z ≠ Set.univ) :
    {z : S | Order.height z = 1 ∧ z ∈ Z}.Finite := by
  classical
  obtain ⟨C, hC_fin, hC_cl, hC_irr, hC_eq⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hZ_cl
  let _ := hC_fin.to_subtype
  let g : C → S := fun c => (hC_irr c.1 c.2).genericPoint
  apply (Set.finite_range g).subset
  intro z ⟨hz1, hzZ⟩
  obtain ⟨Y, hYC, hzY⟩ := hC_eq.le hzZ
  let y₀ : S := g ⟨Y, hYC⟩
  have hg_gen : IsGenericPoint y₀ Y := (hC_irr Y hYC).isGenericPoint_genericPoint (hC_cl Y hYC)
  have hy₀_spec : y₀ ⤳ z := hg_gen.specializes hzY
  have hgen_ne : genericPoint S ≠ y₀ := fun heq => by
    have hmem : genericPoint S ∈ Z := hC_eq ▸ Set.mem_sUnion.mpr ⟨Y, hYC, heq ▸ hg_gen.mem⟩
    exact hZ_ne (eq_univ_of_univ_subset fun w _ => (genericPoint_specializes w).mem_closed hZ_cl hmem)
  have hy₀_lt : y₀ < genericPoint S :=
    ⟨genericPoint_specializes y₀, fun h => hgen_ne (h.antisymm (genericPoint_specializes y₀)).eq.symm⟩
  have hy₀_ht : Order.height y₀ ≤ 1 := by
    have hgen_ht : Order.height (genericPoint S) = ((2 : ℕ) : ℕ∞) := by
      have h := dimS
      rw [Scheme.dim_eq_height (x := genericPoint S) (fun w => genericPoint_specializes w)] at h
      exact WithBot.coe_injective h
    have hlt2 : Order.height y₀ < ((2 : ℕ) : ℕ∞) := by
      rw [← hgen_ht]
      exact Order.height_strictMono hy₀_lt (πS.height_lt_top _)
    cases h : Order.height y₀ with
    | top => simp [h] at hlt2
    | coe n =>
      have hn : n < 2 := by
        rw [h] at hlt2
        exact_mod_cast hlt2
      have hn1 : n ≤ 1 := by omega
      exact_mod_cast hn1
  have hzy_eq : z = y₀ := by
    by_contra hne
    have hyz_lt : z < y₀ := ⟨hy₀_spec, fun h => hne (h.antisymm hy₀_spec).eq⟩
    have hlt1 : Order.height z < Order.height y₀ :=
      Order.height_strictMono hyz_lt (πS.height_lt_top _)
    have hlt2 : Order.height z < (1 : ℕ∞) := lt_of_lt_of_le hlt1 hy₀_ht
    have hz0 : Order.height z = 0 := Order.lt_one_iff.mp hlt2
    rw [hz0] at hz1
    exact zero_ne_one hz1
  exact ⟨⟨Y, hYC⟩, hzy_eq.symm⟩

/-- On a smooth projective integral surface over an algebraically closed field, a big line
bundle `M` has strictly positive degree on every late curve `c.ν i` of any `NormalizedChain`. -/
theorem big_curve_degree_pos {k : Type} [Field k] [IsAlgClosed k]
    {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    (πS : S ⟶ Sp k) [IsProjective πS] [Smooth πS] (dimS : topologicalKrullDim S = 2)
    (f : S ⟶ S) (c : NormalizedChain πS f) {M : S.Line} (hM : Big M) :
    ∃ N₀ : ℕ, ∀ i ≥ N₀, 0 < degree ((c.ν i).lineMap M) := by
  classical
  have := IsProjective.isProper πS
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType πS
  obtain ⟨n, hn_pos, s, hs_reg, ⟨x₀, hx₀_unit⟩, haff⟩ := hM
  let Z_s : Set S := ((S.unitOpen s : S.Opens) : Set S)ᶜ
  have hZ_cl : IsClosed Z_s := (S.unitOpen s).isOpen.isClosed_compl
  have hZ_ne : Z_s ≠ Set.univ := by
    intro h
    have hx₀_mem : x₀ ∈ Z_s := by rw [h]; trivial
    exact hx₀_mem (hs_reg.mem_unitOpen.mpr hx₀_unit)
  have hZ_fin : {z : S | Order.height z = 1 ∧ z ∈ Z_s}.Finite :=
    height_one_in_closed_finite πS dimS hZ_cl hZ_ne
  have : Finite {z : S // Order.height z = 1 ∧ z ∈ Z_s} := hZ_fin.to_subtype
  let emb : {i : ℕ // c.x i ∈ Z_s} → {z : S // Order.height z = 1 ∧ z ∈ Z_s} :=
    fun i => ⟨c.x i.1, c.prime i.1, i.2⟩
  have hemb_inj : Function.Injective emb := fun i j hij =>
    Subtype.ext (c.distinct (congrArg Subtype.val hij))
  have hfin_sub : Finite {i : ℕ // c.x i ∈ Z_s} := Finite.of_injective emb hemb_inj
  have hidx_fin : {i : ℕ | c.x i ∈ Z_s}.Finite := by
    have heq : {i : ℕ | c.x i ∈ Z_s} = Subtype.val '' (Set.univ : Set {i : ℕ // c.x i ∈ Z_s}) := by
      ext i; simp
    rw [heq]
    exact Set.finite_univ.image (Subtype.val : {i : ℕ // c.x i ∈ Z_s} → ℕ)
  obtain ⟨N₀, hN₀⟩ := hidx_fin.bddAbove
  refine ⟨N₀ + 1, fun i hi => ?_⟩
  have hxi_not : c.x i ∉ Z_s := fun hmem => by have := hN₀ hmem; omega
  have hxi_unit : IsUnit (s (c.x i)) := hs_reg.mem_unitOpen.mp (by
    simpa [Z_s] using hxi_not)
  let t := (c.ν i).rawMap s
  have ht_reg : ((c.ν i).lineMap (M ^ n)).Reg t := hs_reg.pull (c.ν i)
  have ht_unit_gen : IsUnit (t (genericPoint (c.E i))) := by
    apply ((c.ν i).isUnit_rawMap s _).mpr
    rw [(c.curves i).generic]
    exact hxi_unit
  have ht_ne : t ≠ 0 := fun e => ht_unit_gen.ne_zero (congrFun e _)
  have hdim_i : topologicalKrullDim (c.E i) = 1 := dim_curve (c.curves i).smooth
  have hfz : FiniteZeros t := finiteZeros (c.base i) hdim_i.le ht_reg ht_ne
  have hdeg_pow : degree ((c.ν i).lineMap (M ^ n)) = zeros t :=
    degree_eq_zeros (c.base i) hdim_i ht_reg ht_ne
  have hdeg_eq : (n : ℤ) * degree ((c.ν i).lineMap M) = zeros t := by
    rw [← hdeg_pow, map_pow, Numeric.power_degree (c.base i) hdim_i]
  have hdeg_pos : 0 < degree ((c.ν i).lineMap (M ^ n)) := by
    by_contra h0
    have hdeg0 : degree ((c.ν i).lineMap (M ^ n)) = 0 := by
      have hnn : 0 ≤ degree ((c.ν i).lineMap (M ^ n)) := by
        rw [hdeg_pow]; exact Nat.cast_nonneg _
      omega
    have hzeros0 : zeros t = 0 := by
      have h' : ((zeros t : ℕ) : ℤ) = 0 := hdeg_pow.symm.trans hdeg0
      exact_mod_cast h'
    have hall_unit : ∀ y : c.E i, IsUnit (t y) := fun y => by
      by_contra hnu
      have hpos_z : 0 < zeros t := hfz.pos y hnu
      rw [hzeros0] at hpos_z
      exact lt_irrefl 0 hpos_z
    have haffC : IsAffine (c.E i) := by
      have hpre : IsAffineOpen (c.ν i ⁻¹ᵁ (S.unitOpen s)) := haff.preimage (c.ν i)
      have hpre_top : c.ν i ⁻¹ᵁ (S.unitOpen s) = ⊤ :=
        top_unique fun y _ => hs_reg.mem_unitOpen.mpr (((c.ν i).isUnit_rawMap s y).mp (hall_unit y))
      have htop_aff : IsAffineOpen (⊤ : (c.E i).Opens) := hpre_top ▸ hpre
      have heq : Set.range (𝟙 (c.E i)) = Set.range (⊤ : (c.E i).Opens).ι := by
        rw [Scheme.Opens.range_ι]
        ext x; simp
      let h_iso := IsOpenImmersion.isoOfRangeEq (𝟙 (c.E i)) (⊤ : (c.E i).Opens).ι heq
      have : IsIso h_iso.inv := inferInstance
      exact (IsAffine.iff_of_isIso h_iso.inv).mp htop_aff
    have : IsAffineHom (c.base i) := inferInstance
    have hfin_base : IsFinite (c.base i) :=
      IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
    have hR_fin : (c.base i).appTop.hom.Finite := Scheme.Hom.finite_appTop (c.base i)
    let eK : k ≃+* Γ(Sp k, ⊤) := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
    have hK_field : IsField Γ(Sp k, ⊤) :=
      { exists_pair_ne := ⟨eK 0, eK 1, fun h => zero_ne_one (eK.injective h)⟩
        mul_comm := mul_comm
        mul_inv_cancel := fun {a} ha => ⟨eK (eK.symm a)⁻¹, by
          have hne : eK.symm a ≠ 0 := fun h0 => ha (by rw [← eK.apply_symm_apply a, h0, map_zero])
          have hmul : eK ((eK.symm a) * (eK.symm a)⁻¹) = eK 1 := by rw [mul_inv_cancel₀ hne]
          rw [map_mul, map_one, ← eK.apply_symm_apply a] at hmul
          simpa [mul_comm] using hmul⟩ }
    let _ : Field Γ(Sp k, ⊤) := hK_field.toField
    let Φ : k →+* Γ(c.E i, ⊤) := (c.base i).appTop.hom.comp eK.toRingHom
    let _ : Algebra k (Γ(c.E i, ⊤)) := Φ.toAlgebra
    have hinj_k : Function.Injective (algebraMap k (Γ(c.E i, ⊤))) :=
      (c.base i).appTop.hom.injective.comp eK.injective
    have heK_fin : eK.toRingHom.Finite := by
      let _ : Algebra k Γ(Sp k, ⊤) := eK.toRingHom.toAlgebra
      exact Module.Finite.of_surjective (Algebra.linearMap k Γ(Sp k, ⊤))
        (fun y => ⟨eK.symm y, eK.apply_symm_apply y⟩)
    have hR_fin_k : Φ.Finite := RingHom.Finite.comp hR_fin heK_fin
    have : Module.Finite k (Γ(c.E i, ⊤)) := hR_fin_k
    have hR_int : Algebra.IsIntegral k (Γ(c.E i, ⊤)) := Algebra.IsIntegral.of_finite k (Γ(c.E i, ⊤))
    have hR_field : IsField (Γ(c.E i, ⊤)) :=
      ((Algebra.IsIntegral.isField_iff_isField (R := k) (S := Γ(c.E i, ⊤)) hinj_k).mp (Field.toIsField k))
    let _ : Field (Γ(c.E i, ⊤)) := hR_field.toField
    have hsub_E : Subsingleton (c.E i) := by
      refine ⟨fun y z => (c.E i).isoSpec.hom.injective ?_⟩
      have hpy : ((c.E i).isoSpec.hom y).asIdeal = ⊥ :=
        @Ideal.eq_bot_of_prime _ _ _ ((c.E i).isoSpec.hom y).isPrime
      have hpz : ((c.E i).isoSpec.hom z).asIdeal = ⊥ :=
        @Ideal.eq_bot_of_prime _ _ _ ((c.E i).isoSpec.hom z).isPrime
      exact PrimeSpectrum.ext (hpy.trans hpz.symm)
    have hgen_ht : Order.height (genericPoint (c.E i)) = 1 := by
      have h := hdim_i
      rw [Scheme.dim_eq_height (x := genericPoint (c.E i)) (fun y => genericPoint_specializes y)] at h
      exact WithBot.coe_injective h
    have hgen_min : IsMin (genericPoint (c.E i)) := fun y _ =>
      (Subsingleton.elim y (genericPoint (c.E i))) ▸ le_rfl
    rw [Order.height_eq_zero.mpr hgen_min] at hgen_ht
    exact zero_ne_one hgen_ht
  have hpos_mul : 0 < (n : ℤ) * degree ((c.ν i).lineMap M) := by
    rw [map_pow, Numeric.power_degree (c.base i) hdim_i] at hdeg_pos
    exact hdeg_pos
  have hn_zpos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn_pos
  exact pos_of_mul_pos_right hpos_mul hn_zpos.le

/-- **Multiplicity–degree inequality (`lem:expand` Part 2, `main.tex` line 2767)**:
If `M = ((f^s)^* H)^q₀ / H^p₀` is big (`0 < q₀`, `q₀ < p₀`), then for all sufficiently large `i`,
`p₀ * c.deg H (i + s) < q₀ * coverDegree (c.down i s) * c.deg H i`. -/
theorem multiplicity_degree_inequality {k : Type} [Field k] [IsAlgClosed k]
    {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    (πS : S ⟶ Sp k) [IsProjective πS] [Smooth πS] (dimS : topologicalKrullDim S = 2)
    (f : S ⟶ S) (hf : f ≫ πS = πS) (c : NormalizedChain πS f)
    {H : S.Line} {s p₀ q₀ : ℕ}
    (hbig : Big (((morphismIterate f s).lineMap H) ^ q₀ / H ^ p₀)) :
    ∃ N₀ : ℕ, ∀ i ≥ N₀,
      (p₀ : ℤ) * c.deg H (i + s) <
        (q₀ : ℤ) * (coverDegree (c.down i s) : ℤ) * c.deg H i := by
  obtain ⟨N₀, hN₀⟩ := big_curve_degree_pos πS dimS f c hbig
  refine ⟨N₀, fun i hi => ?_⟩
  have hpos : 0 < degree (((c.ν (i + s)).lineMap) (((morphismIterate f s).lineMap H) ^ q₀ / H ^ p₀)) :=
    hN₀ (i + s) (le_trans hi (Nat.le_add_right i s))
  have hdiv : degree (((c.ν (i + s)).lineMap) (((morphismIterate f s).lineMap H) ^ q₀ / H ^ p₀)) =
      (q₀ : ℤ) * degree (((c.ν (i + s)).lineMap) ((morphismIterate f s).lineMap H)) -
        (p₀ : ℤ) * c.deg H (i + s) := by
    have hdim_s : topologicalKrullDim (c.E (i + s)) = 1 := dim_curve (c.curves (i + s)).smooth
    rw [map_div, map_pow, map_pow, degree_div (c.base (i + s)) hdim_s,
      Numeric.power_degree (c.base (i + s)) hdim_s,
      Numeric.power_degree (c.base (i + s)) hdim_s]
    rfl
  rw [hdiv, ← geom_chain_down_deg hf c H i s, ← mul_assoc] at hpos
  change 0 < (q₀ : ℤ) * (coverDegree (c.down i s) : ℤ) * c.deg H i - (p₀ : ℤ) * c.deg H (i + s) at hpos
  linarith

/-- **Unconditional exponential divergence of cumulative multiplicities (`lem:expand` Part 2)**:
There exists `N₀ : ℕ` such that for every `r ≥ N₀`, the cumulative multiplicity
`coverDegree (c.down r (s * n))` diverges to `+∞` as `n → ∞`. -/
theorem down_multiplicity_exp_growth
    {k : Type} [Field k] [IsAlgClosed k]
    {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    (πS : S ⟶ Sp k) [IsProjective πS] [Smooth πS] (dimS : topologicalKrullDim S = 2)
    (f : S ⟶ S) (hf : f ≫ πS = πS) (c : NormalizedChain πS f)
    {H : S.Line} (hH : H.IsAmple)
    {s p₀ q₀ : ℕ} (hq₀ : 0 < q₀) (hpq : q₀ < p₀)
    (hbig : Big (((morphismIterate f s).lineMap H) ^ q₀ / H ^ p₀)) :
    ∃ N₀ : ℕ, ∀ r ≥ N₀,
      Tendsto (fun n : ℕ => (coverDegree (c.down r (s * n)) : ℝ)) atTop atTop := by
  obtain ⟨N₀, hN₀⟩ := multiplicity_degree_inequality πS dimS f hf c hbig
  have hdeg_pos : ∀ i : ℕ, 0 < c.deg H i := fun i =>
    ample_degree_pos (c.curves i).smooth (hH.pull_affine (c.ν i))
  refine ⟨N₀, fun r hr => ?_⟩
  let θ : ℝ := (p₀ : ℝ) / (q₀ : ℝ)
  have hθ : 1 < θ := by
    dsimp only [θ]
    rw [one_lt_div (Nat.cast_pos.mpr hq₀)]
    exact_mod_cast hpq
  have hθ_pos : 0 < θ := lt_trans zero_lt_one hθ
  have hind : ∀ n : ℕ,
      θ ^ n * (c.deg H (r + s * n) : ℝ) ≤
        (coverDegree (c.down r (s * n)) : ℝ) * (c.deg H r : ℝ) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.mul_zero, coverDegree_down_zero, Nat.cast_one, one_mul, pow_zero, one_mul]
      simp
    | succ n ih =>
      have hr_ge : N₀ ≤ r + s * n := le_trans hr (Nat.le_add_right r (s * n))
      have hstep := hN₀ (r + s * n) hr_ge
      have hidx : r + s * n + s = r + s * (n + 1) := by ring
      have hstep' : (p₀ : ℤ) * c.deg H (r + s * (n + 1)) <
          (q₀ : ℤ) * (coverDegree (c.down (r + s * n) s) : ℤ) * c.deg H (r + s * n) := by
        simpa only [← hidx] using hstep
      have hstep_r : θ * (c.deg H (r + s * (n + 1)) : ℝ) <
          (coverDegree (c.down (r + s * n) s) : ℝ) * (c.deg H (r + s * n) : ℝ) := by
        dsimp only [θ]
        have hq_r : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀
        have hstep_real : (p₀ : ℝ) * (c.deg H (r + s * (n + 1)) : ℝ) <
            (q₀ : ℝ) * (coverDegree (c.down (r + s * n) s) : ℝ) * (c.deg H (r + s * n) : ℝ) := by
          exact_mod_cast hstep'
        rw [div_mul_eq_mul_div, div_lt_iff₀ hq_r]
        nlinarith
      have hcd_add : coverDegree (c.down r (s * (n + 1))) =
          coverDegree (c.down (r + s * n) s) * coverDegree (c.down r (s * n)) := by
        have hs1 : s * (n + 1) = s * n + s := by ring
        rw [hs1, coverDegree_down_add c r (s * n) s, mul_comm]
      rw [hcd_add, Nat.cast_mul, pow_succ', mul_assoc]
      have h1 : θ * (θ ^ n * (c.deg H (r + s * (n + 1)) : ℝ)) <
          (coverDegree (c.down (r + s * n) s) : ℝ) *
            (θ ^ n * (c.deg H (r + s * n) : ℝ)) := by
        have hθn : 0 < θ ^ n := pow_pos hθ_pos n
        nlinarith
      have hcd_pos := coverDegree_pos_finite_dom (c.down (r + s * n) s)
      have h2 : (coverDegree (c.down (r + s * n) s) : ℝ) *
            (θ ^ n * (c.deg H (r + s * n) : ℝ)) ≤
          (coverDegree (c.down (r + s * n) s) : ℝ) *
            ((coverDegree (c.down r (s * n)) : ℝ) * (c.deg H r : ℝ)) :=
        mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)
      linarith
  have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ (c.deg H (r + s * n) : ℝ) := fun n => by
    exact_mod_cast hdeg_pos (r + s * n)
  have hD0_pos : (0 : ℝ) < (c.deg H r : ℝ) := by exact_mod_cast hdeg_pos r
  have hpow_le : ∀ n : ℕ, θ ^ n / (c.deg H r : ℝ) ≤ (coverDegree (c.down r (s * n)) : ℝ) := fun n => by
    rw [div_le_iff₀ hD0_pos]
    have h1 : θ ^ n ≤ θ ^ n * (c.deg H (r + s * n) : ℝ) :=
      le_mul_of_one_le_right (pow_nonneg hθ_pos.le n) (hge1 n)
    exact le_trans h1 (hind n)
  have hlow : Tendsto (fun n : ℕ => θ ^ n / (c.deg H r : ℝ)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hθ).atTop_div_const hD0_pos
  have hsucc : Tendsto (fun n : ℕ => (coverDegree (c.down r (s * (n + 1))) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => hpow_le (n + 1)) (hlow.comp (tendsto_add_atTop_nat 1))
  exact (tendsto_add_atTop_iff_nat 1).mp hsucc

/-- **Unconditional multiplicity divergence `m_{0, i} → ∞`** along the base curve `c.E 0`. -/
theorem multiplicities_tendsto_atTop
    {k : Type} [Field k] [IsAlgClosed k]
    {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    (πS : S ⟶ Sp k) [IsProjective πS] [Smooth πS] (dimS : topologicalKrullDim S = 2)
    (f : S ⟶ S) (hf : f ≫ πS = πS) (c : NormalizedChain πS f)
    {H : S.Line} (hH : H.IsAmple)
    {s p₀ q₀ : ℕ} (hq₀ : 0 < q₀) (hpq : q₀ < p₀)
    (hbig : Big (((morphismIterate f s).lineMap H) ^ q₀ / H ^ p₀))
    (M : ℝ) :
    ∃ i : ℕ, M < (coverDegree (c.down 0 i) : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := down_multiplicity_exp_growth πS dimS f hf c hH hq₀ hpq hbig
  obtain ⟨n, hn⟩ := ((hN₀ N₀ le_rfl).eventually (eventually_gt_atTop M)).exists
  have hcd0 : 0 < coverDegree (c.down 0 N₀) := coverDegree_pos_finite_dom (c.down 0 N₀)
  have hadd : coverDegree (c.down 0 (N₀ + s * n)) =
      coverDegree (c.down N₀ (s * n)) * coverDegree (c.down 0 N₀) := by
    have h := coverDegree_down_add c 0 N₀ (s * n)
    have h' := coverDegree_down_congr c (Nat.zero_add N₀) (s * n)
    rw [h, h', mul_comm]
  refine ⟨N₀ + s * n, ?_⟩
  rw [hadd, Nat.cast_mul]
  have h1 : (1 : ℝ) ≤ (coverDegree (c.down 0 N₀) : ℝ) := by exact_mod_cast hcd0
  have h2 : (coverDegree (c.down N₀ (s * n)) : ℝ) ≤
      (coverDegree (c.down N₀ (s * n)) : ℝ) * (coverDegree (c.down 0 N₀) : ℝ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) h1
  linarith

/-- Single-step multiplicity divergence `coverDegree (c.down i s) → ∞` whenever the degree
ratio `c.deg H (i + s) / c.deg H i` diverges to `+∞`. -/
theorem step_multiplicity_tendsto_atTop_of_degree_gap
    {k : Type} [Field k] [IsAlgClosed k]
    {S : Scheme.{0}} [AlgebraicGeometry.IsIntegral S]
    (πS : S ⟶ Sp k) [IsProjective πS] [Smooth πS] (dimS : topologicalKrullDim S = 2)
    (f : S ⟶ S) (hf : f ≫ πS = πS) (c : NormalizedChain πS f)
    {H : S.Line} (hH : H.IsAmple) {s p₀ q₀ : ℕ} (hq₀ : 0 < q₀) (hpq : q₀ < p₀)
    (hbig : Big (((morphismIterate f s).lineMap H) ^ q₀ / H ^ p₀))
    (hgap : Tendsto (fun i : ℕ => (c.deg H (i + s) : ℝ) / (c.deg H i : ℝ)) atTop atTop)
    (M : ℝ) :
    ∃ N₁ : ℕ, ∀ i ≥ N₁, M < (coverDegree (c.down i s) : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := multiplicity_degree_inequality πS dimS f hf c hbig
  have hdeg_pos : ∀ i : ℕ, 0 < c.deg H i := fun i =>
    ample_degree_pos (c.curves i).smooth (hH.pull_affine (c.ν i))
  let θ : ℝ := (p₀ : ℝ) / (q₀ : ℝ)
  have hθ : 1 < θ := by
    dsimp only [θ]
    rw [one_lt_div (Nat.cast_pos.mpr hq₀)]
    exact_mod_cast hpq
  obtain ⟨N₂, hN₂⟩ := (hgap.eventually (eventually_gt_atTop (max M 1))).exists_forall_of_atTop
  refine ⟨max N₀ N₂, fun i hi => ?_⟩
  have hi0 : N₀ ≤ i := le_trans (le_max_left N₀ N₂) hi
  have hi2 : N₂ ≤ i := le_trans (le_max_right N₀ N₂) hi
  have hstep := hN₀ i hi0
  have hrat : max M 1 < (c.deg H (i + s) : ℝ) / (c.deg H i : ℝ) := hN₂ i hi2
  have hpos_next : (0 : ℝ) < (c.deg H (i + s) : ℝ) := by exact_mod_cast hdeg_pos (i + s)
  have hpos_i : (0 : ℝ) < (c.deg H i : ℝ) := by exact_mod_cast hdeg_pos i
  have hmul := (lt_div_iff₀ hpos_i).mp hrat
  have hlt_next : M * (c.deg H i : ℝ) < (c.deg H (i + s) : ℝ) := by
    have h1 : M * (c.deg H i : ℝ) ≤ max M 1 * (c.deg H i : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left M 1) hpos_i.le
    linarith
  have hθ_mul : θ * (c.deg H (i + s) : ℝ) <
      (coverDegree (c.down i s) : ℝ) * (c.deg H i : ℝ) := by
    dsimp only [θ]
    have hq_r : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀
    have hstep_real : (p₀ : ℝ) * (c.deg H (i + s) : ℝ) <
        (q₀ : ℝ) * (coverDegree (c.down i s) : ℝ) * (c.deg H i : ℝ) := by
      exact_mod_cast hstep
    rw [div_mul_eq_mul_div, div_lt_iff₀ hq_r]
    nlinarith
  have hM_lt_θ : M * (c.deg H i : ℝ) < θ * (c.deg H (i + s) : ℝ) := by
    have h1 : (c.deg H (i + s) : ℝ) ≤ θ * (c.deg H (i + s) : ℝ) :=
      le_mul_of_one_le_left hpos_next.le hθ.le
    linarith
  exact lt_of_mul_lt_mul_right (lt_trans hM_lt_θ hθ_mul) hpos_i.le

end Part1MultiplicityGrowth

end DML.ExpandingHeightChain
