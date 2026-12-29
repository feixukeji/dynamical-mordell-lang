import CurveMapCanonical
import FibrationDegreeProduct
import FibrationLiftRank
import FibrationLocalDegree
import FibrationActualDegree
import PolarizedFibrationDegrees
import SmoothCycle
import RamifiedReturn
import StalkReturn
import WittBackward
import NormalizedChain
import HorizontalDegree
import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.FiniteType

/-!
# Fibrations to curves: `lem:baseprojection` and `prop:fibration` (§14.1)

Formalizes §14.1 (`main.tex` lines 2804–2932):
1. `CurveFibration` and `CurveBaseTrace`: horizontal curve projections `h_i = ν_i ≫ p : E_i ⟶ B`
   on a `NormalizedChain π f` over an arbitrary smooth projective curve `B` with endomorphism
   `g : B ⟶ B` of degree `q = coverDegree g`, establishing:
   - `horizontal_all`: `h_0` nonconstant implies every `h_i` is finite and dominant (`t_i > 0`);
   - `step_relation` and `degree_relation`: `m_i * t_0 = q^i * t_i`;
   - `tendsto_of_q_eq_one`: if `q = 1` and `m_i → ∞`, then `t_i → ∞`;
   - `base_genus_le_one`: if `q > 1`, then `degree (canonical ρ) ≤ 0`.
2. Analytic and local-field components of `lem:baseprojection` for `q > 1`:
   - `cycle_backward_lifts`: Hensel analytic inverses along a smooth periodic cycle;
   - `compatible_hom_limit`: lifting a compatible inverse system `B →+* R ⧸ I^(r+1)` along
     an `I`-adically complete ring `R`;
   - `infinite_branch_has_predecessors`: an infinite integral backward orbit over an `m`-adically
     complete Noetherian local ring with finite quotients yields a limit point with arbitrarily
     deep integral predecessors;
   - `nested_bounded_finrank_stabilizes`: nested finite extensions of bounded degree stabilize;
   - `baseProjection_q_gt_one_dml`: local cycle DML conclusion for `q > 1`.
3. `prop:fibration` (ruling out curve fibrations when `λ = δ > 1`):
   - `excess_bound_of_relative_growth` and `excess_bound_of_additive_drift`: real height-excess
     bounds (used both in `prop:fibration` for `q = 1` and in `lem:cartier` for `k = 1`);
   - `fibration_degree_dichotomy`: `δ = q * d` and `δ = max q d` with `1 < δ` implies `q = 1 ∨ d = 1`;
   - `fibrationLift_isIso_of_coverDegree_one`, `f_smoothAt_of_fibrationLift_iso`,
     `fibration_q_gt_one_d_eq_one_smooth_cycle`, and `fibration_q_gt_one_d_eq_one_exclusion`:
     the `q > 1, d = 1` case via étale lifting along the cycle (`OrbitModel.non_smooth_on_cycle`);
   - `fibration_q_eq_one_exclusion`: the `q = 1, d > 1` case via relative height growth,
     the excess lemma, constant base degree of forward images, and unbounded curve degrees
     (`lem:boundedfamily`).
-/

noncomputable section

namespace DML.FibrationHeight

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter Function Topology IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification DML.Stalk DML.OrbitModel

private theorem genericPoint_map_of_isDominant {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] : f (genericPoint X) = genericPoint Y := by
  have h : IsGenericPoint (f (genericPoint X)) (Set.univ : Set Y) := by
    simpa only [Set.image_univ, f.denseRange.closure_eq] using
      (genericPoint_spec X).image f.continuous
  exact ((genericPoint_spec Y).eq h).symm

private theorem smodEq_ideal_iff {R : Type} [CommRing R] (I : Ideal R) (x y : R) :
    x ≡ y [SMOD I • (⊤ : Submodule R R)] ↔ x - y ∈ I := by
  rw [SModEq.def, Submodule.Quotient.eq]
  constructor
  · intro h
    exact Submodule.smul_induction_on (R := R) (A := R) (I := I) (N := (⊤ : Submodule R R))
      (p := fun z => z ∈ I) h
      (fun r hr n _ => by rw [smul_eq_mul]; exact I.mul_mem_right n hr)
      (fun _ _ hx hy => I.add_mem hx hy)
  · intro h
    have h1 : (x - y) • (1 : R) ∈ I • (⊤ : Submodule R R) :=
      Submodule.smul_mem_smul (R := R) (A := R) (I := I) (N := (⊤ : Submodule R R))
        h (Submodule.mem_top : (1 : R) ∈ (⊤ : Submodule R R))
    simpa only [smul_eq_mul, mul_one] using h1

private theorem morphismIterate_apply {Y : Scheme.{0}} (G : Y ⟶ Y) (r : ℕ) (x : Y) :
    morphismIterate G r x = (⇑G)^[r] x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [morphismIterate, Scheme.Hom.comp_apply, ih, Function.iterate_succ_apply']

private theorem step_coverDegree_congr {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K)
    (f : X ⟶ X) (c : NormalizedChain π f) {a b : ℕ} (h : a = b) :
    let _ := (inferInstance : IsDominant (c.step a))
    let _ := (inferInstance : IsDominant (c.step b))
    coverDegree (c.step a) = coverDegree (c.step b) := by
  subst h
  rfl

/-! ### Part 1: Smooth curve fibrations and `CurveBaseTrace` -/

section CurveFibration

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) (f : X ⟶ X)

/-- A dominant morphism `p : X ⟶ B` to a smooth projective integral curve `B` semiconjugating
`f : X ⟶ X` to a finite dominant endomorphism `g : B ⟶ B`. -/
structure CurveFibration (π : X ⟶ Sp K) (f : X ⟶ X) where
  B : Scheme.{0}
  [integralB : AlgebraicGeometry.IsIntegral B]
  ρ : B ⟶ Sp K
  [projρ : IsProjective ρ]
  wρ : SmoothN ρ 1
  p : X ⟶ B
  g : B ⟶ B
  [finiteG : IsFinite g]
  [dominantG : IsDominant g]
  hp : p ≫ ρ = π
  hg : g ≫ ρ = ρ
  hcomm : f ≫ p = p ≫ g

attribute [instance] CurveFibration.integralB CurveFibration.projρ
  CurveFibration.finiteG CurveFibration.dominantG

/-- Degree `q = coverDegree g` of the base endomorphism. -/
def CurveFibration.q {π : X ⟶ Sp K} {f : X ⟶ X} (F : CurveFibration π f) : ℕ :=
  coverDegree F.g

/-- A horizontal base projection of a `NormalizedChain π f` along a `CurveFibration π f`. -/
structure CurveBaseTrace {π : X ⟶ Sp K} {f : X ⟶ X}
    (c : NormalizedChain π f) (F : CurveFibration π f) where
  h : ∀ i, c.E i ⟶ F.B
  overB : ∀ i, h i ≫ F.ρ = c.base i
  stepB : ∀ i, c.step i ≫ h i = h (i + 1) ≫ F.g
  nc₀ : ∃ a b : c.E 0, h 0 a ≠ h 0 b

namespace CurveBaseTrace

private theorem coverDegree_pos {A B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B]
    (φ : A ⟶ B) [IsFinite φ] [IsDominant φ] : 0 < coverDegree φ := by
  let _ := φ.mapFn.toAlgebra
  have hg : IsFinite (Sp.map φ.mapFn) :=
    MorphismProperty.of_isPullback (DML.Ramification.generic_square φ) (inferInstance : IsFinite φ)
  have : Module.Finite B.Fn A.Fn := (IsFinite.SpecMap_iff _).mp hg
  exact Module.finrank_pos

private theorem coverDegree_comp {A B C : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B]
    [AlgebraicGeometry.IsIntegral C]
    (φ : A ⟶ B) (ψ : B ⟶ C) [IsFinite φ] [IsDominant φ] [IsFinite ψ] [IsDominant ψ] :
    coverDegree (φ ≫ ψ) = coverDegree φ * coverDegree ψ := by
  have h1 : IsFinite (Sp.map φ.mapFn) :=
    MorphismProperty.of_isPullback (DML.Ramification.generic_square φ) (inferInstance : IsFinite φ)
  have h2 : IsFinite (Sp.map ψ.mapFn) :=
    MorphismProperty.of_isPullback (DML.Ramification.generic_square ψ) (inferInstance : IsFinite ψ)
  let _ := φ.mapFn.toAlgebra
  let _ := ψ.mapFn.toAlgebra
  have : Module.Finite B.Fn A.Fn := (IsFinite.SpecMap_iff _).mp h1
  have : Module.Finite C.Fn B.Fn := (IsFinite.SpecMap_iff _).mp h2
  let _ := (φ ≫ ψ).mapFn.toAlgebra
  have hcomp : (φ ≫ ψ).mapFn = φ.mapFn.comp ψ.mapFn := Scheme.Hom.mapFn_comp φ ψ
  have : IsScalarTower C.Fn B.Fn A.Fn := IsScalarTower.of_algebraMap_eq fun x =>
    congrArg (fun g : C.Fn →+* A.Fn => g x) hcomp
  change Module.finrank C.Fn A.Fn = Module.finrank B.Fn A.Fn * Module.finrank C.Fn B.Fn
  exact (Module.finrank_mul_finrank C.Fn B.Fn A.Fn).symm.trans (Nat.mul_comm _ _)

private theorem coverDegree_congr {A B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B]
    {φ ψ : A ⟶ B} [IsDominant φ] [IsDominant ψ] (h : φ = ψ) :
    coverDegree φ = coverDegree ψ := by
  subst h
  rfl

variable {π : X ⟶ Sp K} {f : X ⟶ X} {c : NormalizedChain π f} {F : CurveFibration π f}

omit [IsAlgClosed K] [CharZero K] [AlgebraicGeometry.IsIntegral X] in
/-- Compatibility of `h_i` with arbitrary forward iterates `c.down i l` and `g^l`. -/
theorem down (T : CurveBaseTrace c F) (i l : ℕ) :
    c.down i l ≫ T.h i = T.h (i + l) ≫ morphismIterate F.g l := by
  induction l with
  | zero =>
    simp only [NormalizedChain.down, morphismIterate, Category.id_comp, Category.comp_id,
      Nat.add_zero]
  | succ l ih =>
    have e : morphismIterate F.g (l + 1) = F.g ≫ morphismIterate F.g l := by
      rw [Nat.add_comm, ← iterate_add_hom]
      simp [morphismIterate]
    rw [NormalizedChain.down, Category.assoc, ih, ← Category.assoc, T.stepB, e, Category.assoc]
    rfl

omit [IsAlgClosed K] [CharZero K] [AlgebraicGeometry.IsIntegral X] in
/-- Every `h_i` is finite and dominant (`lem:baseprojection`, horizontal curves). -/
theorem horizontal_all (T : CurveBaseTrace c F) (i : ℕ) :
    IsFinite (T.h i) ∧ IsDominant (T.h i) := by
  have hwi := (c.curves i).smooth
  have := hwi.smooth
  have hwρ := F.wρ
  have := hwρ.smooth
  have hnc_of_dom : ∀ k : ℕ, (IsFinite (T.h k) ∧ IsDominant (T.h k)) →
      ∃ a b : c.E (k + 1), T.h (k + 1) a ≠ T.h (k + 1) b := by
    intro k hk
    have : IsFinite (T.h k) := hk.1
    have : IsDominant (T.h k) := hk.2
    have hgen_k : T.h k (genericPoint (c.E k)) = genericPoint F.B :=
      genericPoint_map_of_isDominant (T.h k)
    by_contra hconst_k1
    push Not at hconst_k1
    have hconst_comp : ∀ a b : c.E (k + 1),
        (T.h (k + 1) ≫ F.g) a = (T.h (k + 1) ≫ F.g) b := fun a b => by
      simp only [Scheme.Hom.comp_apply, hconst_k1 a b]
    rw [← T.stepB k] at hconst_comp
    obtain ⟨a₀, b₀, hab₀⟩ : ∃ a₀ b₀ : c.E k, T.h k a₀ ≠ T.h k b₀ := by
      by_contra hck
      push Not at hck
      have : IsProjective F.ρ := inferInstance
      have : IsProper F.ρ := IsProjective.isProper F.ρ
      have : IsProper (c.base k) := by
        unfold NormalizedChain.base NormalizedChain.ν
        have : IsProjective ((c.curves k).map ≫ π) := inferInstance
        exact IsProjective.isProper ((c.curves k).map ≫ π)
      have : IsProper (T.h k ≫ F.ρ) := by rw [T.overB k]; infer_instance
      have : IsProper (T.h k) := IsProper.of_comp (T.h k) F.ρ
      have : CompactSpace F.B := QuasiCompact.compactSpace_of_compactSpace F.ρ
      have : CompactSpace (c.E k) := QuasiCompact.compactSpace_of_compactSpace (c.base k)
      obtain ⟨xk, _, hxk⟩ := isClosed_univ.exists_closed_singleton
        (Set.univ_nonempty : (Set.univ : Set (c.E k)).Nonempty)
      have hcl_yk : IsClosed {T.h k xk} := by
        simpa only [image_singleton] using (T.h k).isClosedMap {xk} hxk
      have hcl_gk : IsClosed {T.h k (genericPoint (c.E k))} :=
        (hck (genericPoint (c.E k)) xk).symm ▸ hcl_yk
      rw [hgen_k] at hcl_gk
      have hall : ∀ y : F.B, y = genericPoint F.B := fun y =>
        (genericPoint_specializes y).mem_closed hcl_gk (Set.mem_singleton _)
      obtain ⟨p0, q0, hpq0⟩ := T.nc₀
      exact hpq0 ((hall (T.h 0 p0)).trans (hall (T.h 0 q0)).symm)
    obtain ⟨a₁, ha₁⟩ := (inferInstance : AlgebraicGeometry.Surjective (c.step k)).surj a₀
    obtain ⟨b₁, hb₁⟩ := (inferInstance : AlgebraicGeometry.Surjective (c.step k)).surj b₀
    have heq_ab : T.h k a₀ = T.h k b₀ := by
      rw [← ha₁, ← hb₁, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
      exact hconst_comp a₁ b₁
    exact hab₀ heq_ab
  have hdom_all : ∀ k : ℕ, IsFinite (T.h k) ∧ IsDominant (T.h k) := by
    intro k
    induction k with
    | zero => exact curve_map_nonconstant F.ρ F.wρ (c.base 0) (c.curves 0).smooth (T.h 0) (T.overB 0) T.nc₀
    | succ k ih =>
      have := (c.curves (k + 1)).smooth.smooth
      exact curve_map_nonconstant F.ρ F.wρ (c.base (k + 1)) (c.curves (k + 1)).smooth
        (T.h (k + 1)) (T.overB (k + 1)) (hnc_of_dom k ih)
  exact hdom_all i

/-- Base degree `t_i = coverDegree (h_i)` of the projected curve `h_i : E_i ⟶ B`. -/
def t (T : CurveBaseTrace c F) (i : ℕ) : ℕ :=
  have _ := (T.horizontal_all i).2
  coverDegree (T.h i)

/-- Total cover degree `m_i = coverDegree (c.down 0 i)` from `E_i` to `E_0`. -/
def m (_T : CurveBaseTrace c F) (i : ℕ) : ℕ :=
  have _ := (c.finite_down 0 i).2
  coverDegree (c.down 0 i)

omit [IsAlgClosed K] [CharZero K] [AlgebraicGeometry.IsIntegral X] in
/-- Positivity of base degrees `t_i > 0` (`lem:baseprojection`). -/
theorem t_pos (T : CurveBaseTrace c F) (i : ℕ) : 0 < T.t i := by
  have : IsFinite (T.h i) := (T.horizontal_all i).1
  have : IsDominant (T.h i) := (T.horizontal_all i).2
  exact coverDegree_pos (T.h i)

omit [IsAlgClosed K] [CharZero K] [AlgebraicGeometry.IsIntegral X] in
/-- Positivity of total cover degrees `m_i > 0`. -/
theorem m_pos (T : CurveBaseTrace c F) (i : ℕ) : 0 < T.m i := by
  have : IsFinite (c.down 0 i) := (c.finite_down 0 i).1
  have : IsDominant (c.down 0 i) := (c.finite_down 0 i).2
  exact coverDegree_pos (c.down 0 i)

omit [IsAlgClosed K] [CharZero K] [AlgebraicGeometry.IsIntegral X] in
/-- Multiplicativity of `m_i` along the step degrees `e_i = coverDegree (c.step i)`. -/
theorem m_succ (T : CurveBaseTrace c F) (i : ℕ) :
    T.m (i + 1) = T.m i * coverDegree (c.step i) := by
  have : IsFinite (c.down 0 (i + 1)) := (c.finite_down 0 (i + 1)).1
  have : IsDominant (c.down 0 (i + 1)) := (c.finite_down 0 (i + 1)).2
  have : IsFinite (c.down 0 i) := (c.finite_down 0 i).1
  have : IsDominant (c.down 0 i) := (c.finite_down 0 i).2
  have : IsFinite (c.step (0 + i)) := inferInstance
  have : IsDominant (c.step (0 + i)) := inferInstance
  have : IsFinite (c.step i) := inferInstance
  have : IsDominant (c.step i) := inferInstance
  have h1 : coverDegree (c.down 0 (i + 1)) =
      coverDegree (c.step (0 + i)) * coverDegree (c.down 0 i) :=
    coverDegree_comp (c.step (0 + i)) (c.down 0 i)
  change coverDegree (c.down 0 (i + 1)) = coverDegree (c.down 0 i) * coverDegree (c.step i)
  rw [h1, step_coverDegree_congr π f c (Nat.zero_add i), Nat.mul_comm]

omit [IsAlgClosed K] [CharZero K] [AlgebraicGeometry.IsIntegral X] in
/-- One-step degree relation `e_i * t_i = q * t_{i+1}` (`lem:baseprojection`). -/
theorem step_relation (T : CurveBaseTrace c F) (i : ℕ) :
    coverDegree (c.step i) * T.t i = F.q * T.t (i + 1) := by
  have : IsFinite (T.h i) := (T.horizontal_all i).1
  have : IsDominant (T.h i) := (T.horizontal_all i).2
  have : IsFinite (T.h (i + 1)) := (T.horizontal_all (i + 1)).1
  have : IsDominant (T.h (i + 1)) := (T.horizontal_all (i + 1)).2
  have hL : coverDegree (c.step i ≫ T.h i) = coverDegree (c.step i) * T.t i :=
    coverDegree_comp (c.step i) (T.h i)
  have hR : coverDegree (T.h (i + 1) ≫ F.g) = T.t (i + 1) * F.q :=
    coverDegree_comp (T.h (i + 1)) F.g
  have hEq : coverDegree (c.step i ≫ T.h i) = coverDegree (T.h (i + 1) ≫ F.g) :=
    coverDegree_congr (T.stepB i)
  change coverDegree (c.step i) * T.t i = coverDegree F.g * T.t (i + 1)
  rw [← hL, hEq, hR, Nat.mul_comm]
  rfl

omit [IsAlgClosed K] [CharZero K] [AlgebraicGeometry.IsIntegral X] in
/-- Product degree relation `m_i * t_0 = q^i * t_i` (`lem:baseprojection`). -/
theorem degree_relation (T : CurveBaseTrace c F) (i : ℕ) :
    T.m i * T.t 0 = F.q ^ i * T.t i := by
  induction i with
  | zero =>
    have h1 : T.m 0 = 1 := by
      have : IsFinite (c.down 0 0) := (c.finite_down 0 0).1
      have : IsDominant (c.down 0 0) := (c.finite_down 0 0).2
      unfold m
      have hdown0 : c.down 0 0 = 𝟙 (c.E 0) := by
        simp [NormalizedChain.down]
      have hdeg0 : coverDegree (c.down 0 0) = coverDegree (𝟙 (c.E 0)) :=
        coverDegree_congr hdown0
      rw [hdeg0]
      let id0 : c.E 0 ⟶ c.E 0 := 𝟙 (c.E 0)
      have : IsFinite id0 := inferInstance
      have : Flat id0 := inferInstance
      have : LocallyOfFinitePresentation id0 := inferInstance
      change coverDegree id0 = 1
      rw [← rank_eq_degree id0 (genericPoint (c.E 0))]
      exact congrFun id0.finrank_eq_one_of_isIso (genericPoint (c.E 0))
    rw [h1, pow_zero, one_mul]
  | succ i ih =>
    have hstep := T.step_relation i
    have hms := T.m_succ i
    calc T.m (i + 1) * T.t 0
        = T.m i * coverDegree (c.step i) * T.t 0 := by rw [hms]
      _ = coverDegree (c.step i) * (T.m i * T.t 0) := by ring
      _ = coverDegree (c.step i) * (F.q ^ i * T.t i) := by rw [ih]
      _ = F.q ^ i * (coverDegree (c.step i) * T.t i) := by ring
      _ = F.q ^ i * (F.q * T.t (i + 1)) := by rw [hstep]
      _ = F.q ^ (i + 1) * T.t (i + 1) := by rw [pow_succ]; ring

omit [IsAlgClosed K] [CharZero K] [AlgebraicGeometry.IsIntegral X] in
/-- Case `q = 1` of `lem:baseprojection`: if `coverDegree g = 1` and `m_i → ∞`, then `t_i → ∞`. -/
theorem tendsto_of_q_eq_one (T : CurveBaseTrace c F) (hq : F.q = 1)
    (hm : Tendsto T.m atTop atTop) :
    Tendsto T.t atTop atTop := by
  have ht0 : 0 < T.t 0 := T.t_pos 0
  have heq : ∀ i, T.t i = T.m i * T.t 0 := fun i => by
    have h := T.degree_relation i
    rw [hq, one_pow, one_mul] at h
    exact h.symm
  rw [tendsto_atTop] at hm ⊢
  intro b
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hm b)
  rw [eventually_atTop]
  refine ⟨N, fun i hi => ?_⟩
  rw [heq i]
  exact le_trans (hN i hi) (Nat.le_mul_of_pos_right (T.m i) ht0)

end CurveBaseTrace

omit [AlgebraicGeometry.IsIntegral X] in
/-- If `q = coverDegree g > 1`, then the base curve `B` has genus `≤ 1`, i.e.,
`degree (canonical ρ) ≤ 0` (Riemann–Hurwitz via `curve_canonical_inequality`). -/
theorem CurveFibration.base_genus_le_one {π : X ⟶ Sp K} {f : X ⟶ X}
    (F : CurveFibration π f) (hq : 1 < F.q) :
    degree (canonical F.ρ) ≤ 0 := by
  have hρ := F.wρ
  have := hρ.smooth
  have : Flat F.g := F.g.flat_of_smooth_lqf F.ρ F.ρ (fun z => by rw [hρ.rdim, hρ.rdim])
  have hineq := curve_canonical_inequality F.ρ hρ F.ρ hρ F.g F.hg
  rw [show coverDegree F.g = F.q from rfl] at hineq
  nlinarith

end CurveFibration

/-! ### Part 2: Analytic inverses along smooth cycles, adic graph closure,
bounded-degree field stabilization, and infinite integral backward branches -/

section LocalFieldAndCycle

/-- Any monotone bounded `ℕ`-valued sequence is eventually constant. -/
theorem nat_monotone_bounded_eventually_const (d : ℕ → ℕ) (hmono : Monotone d) (M : ℕ)
    (hbound : ∀ n, d n ≤ M) :
    ∃ N : ℕ, ∀ n ≥ N, d n = d N := by
  classical
  have hex : ∃ N : ℕ, ∀ n : ℕ, d n ≤ d N := by
    by_contra h
    push Not at h
    have hlt : ∀ k : ℕ, ∃ n : ℕ, d k < d n := h
    let step : ℕ → ℕ := fun k => Classical.choose (hlt k)
    have hstep : ∀ k, d k < d (step k) := fun k => Classical.choose_spec (hlt k)
    let iter : ℕ → ℕ := fun n => step^[n] 0
    have hiter : ∀ n : ℕ, n ≤ d (iter n) := by
      intro n
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        rw [show iter (n + 1) = step (iter n) from Function.iterate_succ_apply' step n 0]
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hstep (iter n)))
    have hM := hiter (M + 1)
    have hb := hbound (iter (M + 1))
    omega
  obtain ⟨N, hN⟩ := hex
  refine ⟨N, fun n hn => le_antisymm ?_ (hmono hn)⟩
  exact hN n

/-- Any increasing chain of finite-dimensional intermediate fields over `K` of bounded `finrank`
stabilizes (`lem:baseprojection`, lines 2868–2869). -/
theorem nested_bounded_finrank_stabilizes {K L : Type} [Field K] [Field L] [Algebra K L]
    (F : ℕ → IntermediateField K L) (hmono : Monotone F)
    [∀ n, FiniteDimensional K (F n)] {M : ℕ}
    (hbound : ∀ n, Module.finrank K (F n) ≤ M) :
    ∃ N : ℕ, ∀ n ≥ N, F n = F N := by
  have hle_sub : ∀ a b, a ≤ b → (F a).toSubalgebra.toSubmodule ≤ (F b).toSubalgebra.toSubmodule :=
    fun a b hab x hx => hmono hab hx
  obtain ⟨N, hN⟩ := nat_monotone_bounded_eventually_const (fun n => Module.finrank K (F n))
    (fun a b hab => Submodule.finrank_mono (hle_sub a b hab))
    M hbound
  refine ⟨N, fun n hn => ?_⟩
  have hle : (F N).toSubalgebra.toSubmodule ≤ (F n).toSubalgebra.toSubmodule := hle_sub N n hn
  have heq : Module.finrank K (F N) = Module.finrank K (F n) := (hN n hn).symm
  ext x
  have hsub_eq := Submodule.eq_of_le_of_finrank_eq hle heq
  change x ∈ (F n) ↔ x ∈ (F N)
  exact (Set.ext_iff.mp (congrArg SetLike.coe hsub_eq) x).symm

/-- Hensel analytic inverses along a smooth periodic cycle (`lem:baseprojection`, lines 2848–2852):
if `G : Y ⟶ Y` is smooth along the periodic cycle `u_res, G u_res, ..., G^{a-1} u_res` (`a > 0`),
then `morphismIterate G a` has arbitrarily deep integral backward lifts at `u`. -/
theorem cycle_backward_lifts {A k : Type} [CommRing A] [HenselianLocalRing A]
    [Field k] (π : A →+* k) [IsLocalHom π] (hπ : Surjective π)
    {Y : Scheme.{0}} (G : Y ⟶ Y) {a : ℕ} (ha : 0 < a)
    (u : Sp A ⟶ Y) (u_res : Sp k ⟶ Y)
    (hres : Sp.map π ≫ u = u_res)
    (hper : u_res ≫ morphismIterate G a = u_res)
    (hsm : ∀ r < a, G.SmoothAt ((u_res ≫ morphismIterate G r) (closedPoint k))) :
    HasPredecessors (morphismIterate G a) u := by
  have hper_iter : ∀ m : ℕ, u_res ≫ morphismIterate G (m * a) = u_res := by
    intro m
    induction m with
    | zero => simp [morphismIterate]
    | succ m ih =>
      rw [Nat.succ_mul, ← iterate_add_hom]
      change (u_res ≫ morphismIterate G (m * a)) ≫ morphismIterate G a = u_res
      rw [ih, hper]
  apply smooth_predecessors π hπ (morphismIterate G a) u
  · apply smooth_iterate
    intro i hi
    let ck : Sp k := closedPoint k
    let cA : Sp A := closedPoint A
    have h0 : (Sp.map π ≫ u) ck = u_res ck :=
      congrArg (fun g : Sp k ⟶ Y => g ck) hres
    have hcp : Sp.map π ck = cA := by
      change PrimeSpectrum.comap (CommRingCat.ofHom π).hom (closedPoint k) = closedPoint A
      apply PrimeSpectrum.ext
      ext x
      change π x ∈ maximalIdeal k ↔ x ∈ maximalIdeal A
      simp [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    have hu : u cA = (Sp.map π ≫ u) ck := by
      rw [← hcp, Scheme.Hom.comp_apply]
    have hpt : (⇑G)^[i] (u cA) = (u_res ≫ morphismIterate G i) ck := by
      rw [hu, ← morphismIterate_apply G i ((Sp.map π ≫ u) ck), h0, Scheme.Hom.comp_apply]
    change G.SmoothAt ((⇑G)^[i] (u cA))
    rw [hpt]
    have hmod : (u_res ≫ morphismIterate G i) ck =
        (u_res ≫ morphismIterate G (i % a)) ck := by
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
        morphismIterate_apply, morphismIterate_apply]
      have hdiv : i = i % a + a * (i / a) := by
        have := (Nat.div_add_mod i a).symm
        omega
      conv_lhs => rw [hdiv, Function.iterate_add_apply]
      have hper_pt : (⇑G)^[a * (i / a)] (u_res ck) = u_res ck := by
        rw [← morphismIterate_apply, ← Scheme.Hom.comp_apply, Nat.mul_comm a (i / a)]
        exact congrArg (fun g : Sp k ⟶ Y => g ck) (hper_iter (i / a))
      rw [hper_pt]
    change G.SmoothAt ((u_res ≫ morphismIterate G i) ck)
    rw [hmod]
    exact hsm (i % a) (Nat.mod_lt i ha)
  · rw [hres, hper]

/-- Lifting a compatible inverse system of ring homomorphisms `B →+* R ⧸ I^(r+1)` along an
`I`-adically complete ring `R`. -/
theorem compatible_hom_limit {B R : Type} [CommRing B] [CommRing R]
    (I : Ideal R) [IsAdicComplete I R]
    (h : ∀ r : ℕ, B →+* R ⧸ I ^ (r + 1))
    (hcompat : ∀ r : ℕ,
      (Ideal.Quotient.factorPow I (show r + 1 ≤ r + 2 by omega)).comp (h (r + 1)) = h r) :
    ∃ hInf : B →+* R, ∀ r : ℕ, (Ideal.Quotient.mk (I ^ (r + 1))).comp hInf = h r := by
  have hsurj : ∀ r : ℕ, Function.Surjective (Ideal.Quotient.mk (I ^ (r + 1))) := fun r =>
    Ideal.Quotient.mk_surjective
  choose s hs using fun b => fun r => hsurj r (h r b)
  have hstep : ∀ (b : B) (m n : ℕ), m ≤ n →
      Ideal.Quotient.mk (I ^ (m + 1)) (s b n) = h m b := by
    intro b m n hmn
    have hdown : ∀ (j : ℕ) (hj : m ≤ j),
        Ideal.Quotient.factorPow I (show m + 1 ≤ j + 1 by omega) (h j b) = h m b := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base =>
        obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (h m b)
        rw [← hx]
        rfl
      | succ j hj ih =>
        have hcj := congrArg (fun f : B →+* R ⧸ I ^ (j + 1) => f b) (hcompat j)
        simp only [RingHom.comp_apply] at hcj
        have hfac : Ideal.Quotient.factorPow I (show m + 1 ≤ j + 2 by omega) =
            (Ideal.Quotient.factorPow I (show m + 1 ≤ j + 1 by omega)).comp
              (Ideal.Quotient.factorPow I (show j + 1 ≤ j + 2 by omega)) := by
          apply RingHom.ext
          intro q
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
          rfl
        have hfac_app := congrArg (fun f : R ⧸ I ^ (j + 2) →+* R ⧸ I ^ (m + 1) => f (h (j + 1) b)) hfac
        rw [hfac_app]
        simp only [RingHom.comp_apply]
        rw [hcj]
        exact ih
    have hfac : Ideal.Quotient.factorPow I (show m + 1 ≤ n + 1 by omega)
        (Ideal.Quotient.mk (I ^ (n + 1)) (s b n)) =
        Ideal.Quotient.mk (I ^ (m + 1)) (s b n) := rfl
    rw [← hfac, hs b n, hdown n hmn]
  have hprec : ∀ b : B, ∃ L : R, ∀ n : ℕ, s b n ≡ L [SMOD I ^ n • (⊤ : Submodule R R)] := by
    intro b
    refine IsPrecomplete.prec (inferInstance : IsPrecomplete I R) (f := s b) ?_
    intro m n hmn
    rw [smodEq_ideal_iff]
    have h1 : Ideal.Quotient.mk (I ^ (m + 1)) (s b m) = Ideal.Quotient.mk (I ^ (m + 1)) (s b n) :=
      (hs b m).trans (hstep b m n hmn).symm
    have h2 : s b m - s b n ∈ I ^ (m + 1) := Ideal.Quotient.eq.mp h1
    exact Ideal.pow_le_pow_right (Nat.le_succ m) h2
  choose L hL using hprec
  have hL_quot : ∀ b r, Ideal.Quotient.mk (I ^ (r + 1)) (L b) = h r b := by
    intro b r
    have h1 : s b (r + 1) - L b ∈ I ^ (r + 1) :=
      (smodEq_ideal_iff (I ^ (r + 1)) _ _).mp (hL b (r + 1))
    have h2 : Ideal.Quotient.mk (I ^ (r + 1)) (s b (r + 1)) = Ideal.Quotient.mk (I ^ (r + 1)) (L b) :=
      Ideal.Quotient.eq.mpr h1
    exact h2.symm.trans (hstep b r (r + 1) (Nat.le_succ r))
  have hR_uniq : ∀ {x y : R}, (∀ r, x - y ∈ I ^ (r + 1)) → x = y := by
    intro x y hdiff
    refine sub_eq_zero.mp (IsHausdorff.haus' (I := I) (M := R) (x - y) fun r => ?_)
    rw [smodEq_ideal_iff]
    cases r with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ r =>
      simpa only [sub_zero] using hdiff r
  let hInf : B →+* R :=
    { toFun := L
      map_one' := hR_uniq fun r => by
        have h1 : Ideal.Quotient.mk (I ^ (r + 1)) (L 1) = 1 := by
          rw [hL_quot 1 r, map_one]
        exact Ideal.Quotient.eq.mp h1
      map_mul' := fun x y => hR_uniq fun r => by
        have hq : Ideal.Quotient.mk (I ^ (r + 1)) (L (x * y)) =
            Ideal.Quotient.mk (I ^ (r + 1)) (L x * L y) := by
          rw [hL_quot (x * y) r, map_mul, map_mul, hL_quot x r, hL_quot y r]
        exact Ideal.Quotient.eq.mp hq
      map_zero' := hR_uniq fun r => by
        have hq : Ideal.Quotient.mk (I ^ (r + 1)) (L 0) = Ideal.Quotient.mk (I ^ (r + 1)) (0 : R) := by
          rw [hL_quot 0 r, map_zero, map_zero]
        exact Ideal.Quotient.eq.mp hq
      map_add' := fun x y => hR_uniq fun r => by
        have hq : Ideal.Quotient.mk (I ^ (r + 1)) (L (x + y)) =
            Ideal.Quotient.mk (I ^ (r + 1)) (L x + L y) := by
          rw [hL_quot (x + y) r, map_add, map_add, hL_quot x r, hL_quot y r]
        exact Ideal.Quotient.eq.mp hq }
  exact ⟨hInf, fun r => RingHom.ext fun b => hL_quot b r⟩

/-- Extraction of a compatible infinite-fiber sequence from a sequence in finite types. -/
private theorem exists_compatible_infinite_fiber {α : ℕ → Type} [∀ r, Finite (α r)]
    (π : ∀ r, α (r + 1) → α r) (f : ∀ r, ℕ → α r)
    (hstep : ∀ r k, π r (f (r + 1) k) = f r k)
    (hne0 : ∃ a : α 0, Set.Infinite {k : ℕ | f 0 k = a}) :
    ∃ a : ∀ r, α r,
      (∀ r, π r (a (r + 1)) = a r) ∧
      (∀ r, Set.Infinite {k : ℕ | f r k = a r}) := by
  classical
  have lift : ∀ {r : ℕ} (a : α r), Set.Infinite {k : ℕ | f r k = a} →
      ∃ b : α (r + 1), π r b = a ∧ Set.Infinite {k : ℕ | f (r + 1) k = b} := by
    intro r a ha
    let fib : Set (α (r + 1)) := {b | π r b = a}
    have hfin_fib : fib.Finite := Set.toFinite _
    have hsub : {k : ℕ | f r k = a} ⊆ ⋃ b ∈ fib, {k : ℕ | f (r + 1) k = b} := by
      intro k hk
      refine Set.mem_biUnion ?_ rfl
      change π r (f (r + 1) k) = a
      rw [hstep r k]
      exact hk
    have hnot_all : ¬ ∀ b ∈ fib, ({k : ℕ | f (r + 1) k = b}).Finite := by
      intro hall
      exact ha ((hfin_fib.biUnion hall).subset hsub)
    push Not at hnot_all
    obtain ⟨b, hb_fib, hb_inf⟩ := hnot_all
    exact ⟨b, hb_fib, hb_inf⟩
  let next : ∀ r (x : {a : α r // Set.Infinite {k : ℕ | f r k = a}}),
      {b : α (r + 1) // π r b = x.1 ∧ Set.Infinite {k : ℕ | f (r + 1) k = b}} :=
    fun r ⟨a, ha⟩ =>
      let h := lift a ha
      ⟨Classical.choose h, Classical.choose_spec h⟩
  let build : ∀ r, {a : α r // Set.Infinite {k : ℕ | f r k = a}} :=
    Nat.rec
      ⟨Classical.choose hne0, Classical.choose_spec hne0⟩
      (fun r prev => ⟨(next r prev).1, (next r prev).2.2⟩)
  refine ⟨fun r => (build r).1, fun r => ?_, fun r => (build r).2⟩
  exact (next r (build r)).2.1

private theorem exists_mem_all_of_anti {α : Type} [Finite α] (E : ℕ → Set α)
    (hne : ∀ j, (E j).Nonempty) (hanti : ∀ j₁ j₂, j₁ ≤ j₂ → E j₂ ⊆ E j₁) :
    ({x : α | ∀ j, x ∈ E j}).Nonempty := by
  by_contra hempty
  have hfin_all : ∀ x : α, ∃ j : ℕ, x ∉ E j := fun x => by
    by_contra h
    push Not at h
    have hmem : x ∈ {y : α | ∀ j, y ∈ E j} := h
    rw [Set.not_nonempty_iff_eq_empty.mp hempty] at hmem
    exact hmem
  choose jx hjx_not using hfin_all
  let : Fintype α := Fintype.ofFinite α
  let J : ℕ := (Finset.univ.image jx).sup id
  obtain ⟨x₁, hx₁⟩ := hne J
  exact hjx_not x₁ (hanti (jx x₁) J
    (Finset.le_sup (f := id) (Finset.mem_image_of_mem jx (Finset.mem_univ x₁))) hx₁)

private def quotProjTo {R : Type} [CommRing R] (I : Ideal R) (r j : ℕ) (_ : r ≤ j) :
    (R ⧸ I ^ (j + 1)) →+* (R ⧸ I ^ (r + 1)) :=
  Ideal.Quotient.factorPow I (show r + 1 ≤ j + 1 by omega)

private theorem quotProjTo_mk {R : Type} [CommRing R] (I : Ideal R) (r j : ℕ) (hrj : r ≤ j) (x : R) :
    quotProjTo I r j hrj (Ideal.Quotient.mk (I ^ (j + 1)) x) =
      Ideal.Quotient.mk (I ^ (r + 1)) x := rfl

private theorem quotProjTo_comp {R : Type} [CommRing R] (I : Ideal R)
    (r j l : ℕ) (hrj : r ≤ j) (hjl : j ≤ l) (x : R ⧸ I ^ (l + 1)) :
    quotProjTo I r j hrj (quotProjTo I j l hjl x) =
      quotProjTo I r l (le_trans hrj hjl) x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

private theorem quotProjTo_self {R : Type} [CommRing R] (I : Ideal R)
    (r : ℕ) (x : R ⧸ I ^ (r + 1)) :
    quotProjTo I r r le_rfl x = x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- Infinite integral backward branch over an `m`-adically complete Noetherian local ring `R`
with finite quotients yields a limit point admitting arbitrarily deep integral predecessors
(`lem:baseprojection`, lines 2867–2871). -/
theorem infinite_branch_has_predecessors {B R : Type} [CommRing B] [Algebra.FiniteType ℤ B]
    [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (hfin : ∀ r : ℕ, Finite (R ⧸ maximalIdeal R ^ (r + 1)))
    (g : B →+* B) (φ : ℕ → (B →+* R))
    (hstep : ∀ k, (φ (k + 1)).comp g = φ k) :
    ∃ hInf : B →+* R, ∀ d : ℕ, ∃ v : B →+* R, v.comp (g ^ d) = hInf := by
  classical
  let H : ℕ → Type := fun r => B →+* (R ⧸ maximalIdeal R ^ (r + 1))
  have hfinH : ∀ r, Finite (H r) := fun r => by
    have := hfin r
    obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℤ) (A := B)
    let emb : H r → (s → (R ⧸ maximalIdeal R ^ (r + 1))) := fun ψ x => ψ x.1
    refine Finite.of_injective emb fun ψ₁ ψ₂ heq => ?_
    ext b
    have hb : b ∈ Algebra.adjoin ℤ (s : Set B) := by rw [hs]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hb
    · intro x hx; exact congrFun heq ⟨x, hx⟩
    · intro n; simp
    · intro x y _ _ hx hy; simp [map_add, hx, hy]
    · intro x y _ _ hx hy; simp [map_mul, hx, hy]
  let proj : ∀ r, H (r + 1) → H r := fun r ψ =>
    (Ideal.Quotient.factorPow (maximalIdeal R) (show r + 1 ≤ r + 2 by omega)).comp ψ
  let seq : ∀ r, ℕ → H r := fun r k => (Ideal.Quotient.mk (maximalIdeal R ^ (r + 1))).comp (φ k)
  have hseq_step : ∀ r k, proj r (seq (r + 1) k) = seq r k := fun r k => rfl
  have hne0 : ∃ a : H 0, Set.Infinite {k : ℕ | seq 0 k = a} := by
    by_contra hall
    push Not at hall
    have hfin_univ : (Set.univ : Set (H 0)).Finite := Set.toFinite _
    have hfin_nat : (Set.univ : Set ℕ).Finite :=
      (hfin_univ.biUnion fun a _ => hall a).subset fun k _ =>
        Set.mem_biUnion (Set.mem_univ (seq 0 k)) rfl
    exact Set.infinite_univ hfin_nat
  obtain ⟨h, hcompat, hinf_h⟩ := exists_compatible_infinite_fiber proj seq hseq_step hne0
  obtain ⟨hInf, hhInf⟩ := compatible_hom_limit (maximalIdeal R) h hcompat
  refine ⟨hInf, fun d => ?_⟩
  have hproj_pow : ∀ (r m : ℕ) (ψ : H (r + 1)),
      proj r (ψ.comp (g ^ m)) = (proj r ψ).comp (g ^ m) := fun r m ψ =>
    RingHom.ext fun _ => rfl
  have hstep_pow : ∀ (m k : ℕ), (φ (k + m)).comp (g ^ m) = φ k := by
    intro m
    induction m with
    | zero => intro k; ext b; simp
    | succ m ih =>
      intro k
      have h1 : k + (m + 1) = (k + 1) + m := by omega
      rw [h1]
      ext b
      rw [pow_succ]
      change φ (k + 1 + m) ((g ^ m) (g b)) = φ k b
      have h2 := congrFun (congrArg DFunLike.coe (ih (k + 1))) (g b); simp only [RingHom.comp_apply] at h2; exact h2.trans (congrFun (congrArg DFunLike.coe (hstep k)) b)
  let T : ∀ r, Set (H r) := fun r => {ψ : H r | ∃ k : ℕ, seq r k = h r ∧ seq r (k + d) = ψ}
  have hT_pow : ∀ (r : ℕ) (ψ : H r), ψ ∈ T r → ψ.comp (g ^ d) = h r := by
    rintro r _ ⟨k, hk, rfl⟩
    ext b
    dsimp only [seq]
    rw [RingHom.comp_apply, RingHom.comp_apply]
    have h1 : ((φ (k + d)).comp (g ^ d)) b = φ k b := by rw [hstep_pow d k]
    change Ideal.Quotient.mk (maximalIdeal R ^ (r + 1)) (((φ (k + d)).comp (g ^ d)) b) = h r b
    rw [h1]
    exact congrArg (fun f : H r => f b) hk
  have hprojTo_h : ∀ (r j : ℕ) (hrj : r ≤ j), (quotProjTo (maximalIdeal R) r j hrj).comp (h j) = h r := by
    intro r j hrj
    induction j, hrj using Nat.le_induction with
    | base =>
      exact RingHom.ext fun _ => quotProjTo_self (maximalIdeal R) r _
    | succ j hrj ih =>
      have hc := hcompat j
      ext b
      rw [RingHom.comp_apply, ← quotProjTo_comp (maximalIdeal R) r j (j + 1) hrj (Nat.le_succ j) (h (j + 1) b)]
      change (quotProjTo (maximalIdeal R) r j hrj) (proj j (h (j + 1)) b) = h r b
      rw [hc]
      exact congrArg (fun f : H r => f b) ih
  have hT_projTo : ∀ (r j : ℕ) (hrj : r ≤ j) (φ : H j), φ ∈ T j → (quotProjTo (maximalIdeal R) r j hrj).comp φ ∈ T r := by
    rintro r j hrj _ ⟨k, hk, rfl⟩
    refine ⟨k, ?_, ?_⟩
    · have h1 : (quotProjTo (maximalIdeal R) r j hrj).comp (seq j k) = h r :=
        (congrArg (fun f : H j => (quotProjTo (maximalIdeal R) r j hrj).comp f) hk).trans
          (hprojTo_h r j hrj)
      ext b; exact congrArg (fun f : H r => f b) h1
    · ext b
      dsimp only [seq]
      exact (RingHom.comp_apply _ _ _).trans (RingHom.comp_apply _ _ _).symm
  let T' : ∀ r, Set (H r) := fun r =>
    {ψ : H r | ∀ j, r ≤ j → ∃ φ ∈ T j, ∃ h : r ≤ j, (quotProjTo (maximalIdeal R) r j h).comp φ = ψ}
  have hT'_sub_T : ∀ (r : ℕ) (ψ : H r), ψ ∈ T' r → ψ ∈ T r := fun r ψ hψ => by
    obtain ⟨φ, hφ, _, hEq⟩ := hψ r le_rfl
    have hEq' : φ = ψ := by
      ext b
      have hb : quotProjTo (maximalIdeal R) r r le_rfl (φ b) = ψ b :=
        congrArg (fun f : H r => f b) hEq
      rwa [quotProjTo_self] at hb
    exact hEq' ▸ hφ
  have hT'_ne : ∀ r, (T' r).Nonempty := fun r => by
    let F : ℕ → Set (H r) := fun j =>
      if hj : r ≤ j then {ψ : H r | ∃ φ ∈ T j, (quotProjTo (maximalIdeal R) r j hj).comp φ = ψ} else Set.univ
    have hF_ne : ∀ j, (F j).Nonempty := fun j => by
      by_cases hj : r ≤ j
      · simp only [F, hj, ↓reduceDIte]
        obtain ⟨k, hk⟩ := (hinf_h j).nonempty
        exact ⟨(quotProjTo (maximalIdeal R) r j hj).comp (seq j (k + d)), seq j (k + d), ⟨k, hk, rfl⟩, rfl⟩
      · simp only [F, hj, ↓reduceDIte]
        let hex := (hinf_h r).nonempty
        exact ⟨seq r (Classical.choose hex + d), Set.mem_univ _⟩
    have hF_anti : ∀ j₁ j₂, j₁ ≤ j₂ → F j₂ ⊆ F j₁ := by
      intro j₁ j₂ hj₁₂ ψ hψ
      by_cases hj₁ : r ≤ j₁
      · have hj₂ : r ≤ j₂ := le_trans hj₁ hj₁₂
        simp only [F, hj₁, hj₂, ↓reduceDIte] at hψ ⊢
        obtain ⟨φ, hφ, hEq⟩ := hψ
        exact ⟨(quotProjTo (maximalIdeal R) j₁ j₂ hj₁₂).comp φ, hT_projTo j₁ j₂ hj₁₂ φ hφ, RingHom.ext fun b => (quotProjTo_comp (maximalIdeal R) r j₁ j₂ hj₁ hj₁₂ (φ b)).trans (congrArg (fun f : H r => f b) hEq)⟩
      · simp only [F, hj₁, ↓reduceDIte]
        exact Set.mem_univ ψ
    have hF_all_ne : {ψ : H r | ∀ j, ψ ∈ F j}.Nonempty :=
      exists_mem_all_of_anti F hF_ne hF_anti
    obtain ⟨ψ, hψ⟩ := hF_all_ne
    refine ⟨ψ, fun j hrj => ?_⟩
    have hψj := hψ j
    simp only [F, hrj, ↓reduceDIte] at hψj
    exact ⟨hψj.choose, hψj.choose_spec.1, hrj, hψj.choose_spec.2⟩
  have hT'_surj : ∀ (r : ℕ) (ψ : H r), ψ ∈ T' r → ∃ χ ∈ T' (r + 1), proj r χ = ψ := by
    intro r ψ hψ
    let E : ℕ → Set (H (r + 1)) := fun j =>
      if hj : r + 1 ≤ j then
        {χ : H (r + 1) | proj r χ = ψ ∧ ∃ φ ∈ T j, (quotProjTo (maximalIdeal R) (r + 1) j hj).comp φ = χ}
      else
        {χ : H (r + 1) | proj r χ = ψ ∧ χ ∈ T (r + 1)}
    have hE_ne : ∀ j, (E j).Nonempty := fun j => by
      by_cases hj : r + 1 ≤ j
      · simp only [E, hj, ↓reduceDIte]
        obtain ⟨φ, hφ, _, hEq⟩ := hψ j (le_trans (Nat.le_succ r) hj)
        refine ⟨(quotProjTo (maximalIdeal R) (r + 1) j hj).comp φ, ?_, φ, hφ, rfl⟩
        exact RingHom.ext fun b => (quotProjTo_comp (maximalIdeal R) r (r + 1) j (Nat.le_succ r) hj (φ b)).trans
          (congrArg (fun f : H r => f b) hEq)
      · simp only [E, hj, ↓reduceDIte]
        obtain ⟨φ₁, hφ₁, _, hEq₁⟩ := hψ (r + 1) (Nat.le_succ r)
        exact ⟨φ₁, hEq₁, hφ₁⟩
    have hE_anti : ∀ j₁ j₂, j₁ ≤ j₂ → E j₂ ⊆ E j₁ := by
      intro j₁ j₂ hj₁₂ χ hχ
      by_cases hj₂ : r + 1 ≤ j₂
      · simp only [E, hj₂, ↓reduceDIte] at hχ ⊢
        obtain ⟨hprojχ, φ, hφ, hEq⟩ := hχ
        by_cases hj₁ : r + 1 ≤ j₁
        · simp only [hj₁, ↓reduceDIte]
          refine ⟨hprojχ, (quotProjTo (maximalIdeal R) j₁ j₂ hj₁₂).comp φ,
            hT_projTo j₁ j₂ hj₁₂ φ hφ, ?_⟩
          exact RingHom.ext fun b => (quotProjTo_comp (maximalIdeal R) (r + 1) j₁ j₂ hj₁ hj₁₂ (φ b)).trans
            (congrArg (fun f : H (r + 1) => f b) hEq)
        · simp only [hj₁, ↓reduceDIte]
          exact ⟨hprojχ, hEq ▸ hT_projTo (r + 1) j₂ hj₂ φ hφ⟩
      · have hj₁ : ¬ (r + 1 ≤ j₁) := fun h => hj₂ (le_trans h hj₁₂)
        simp only [E, hj₂, hj₁, ↓reduceDIte] at hχ ⊢
        exact hχ
    have hE_all_ne : {χ : H (r + 1) | ∀ j, χ ∈ E j}.Nonempty :=
      exists_mem_all_of_anti E hE_ne hE_anti
    obtain ⟨χ, hχ⟩ := hE_all_ne
    have hχ_mem := hχ (r + 1)
    simp only [E, le_refl, ↓reduceDIte] at hχ_mem
    refine ⟨χ, ?_, hχ_mem.1⟩
    intro j hr1j
    have hχj := hχ j
    simp only [E, hr1j, ↓reduceDIte] at hχj
    exact ⟨hχj.2.choose, hχj.2.choose_spec.1, hr1j, hχj.2.choose_spec.2⟩
  let build : ∀ r, {ψ : H r // ψ ∈ T' r} :=
    Nat.rec
      (let h0 := hT'_ne 0
       ⟨Classical.choose h0, Classical.choose_spec h0⟩)
      (fun r prev =>
        let h := hT'_surj r prev.1 prev.2
        ⟨Classical.choose h, (Classical.choose_spec h).1⟩)
  have hbuild_step : ∀ r, proj r (build (r + 1)).1 = (build r).1 := fun r =>
    (Classical.choose_spec (hT'_surj r (build r).1 (build r).2)).2
  let v_seq : ∀ r : ℕ, B →+* R ⧸ maximalIdeal R ^ (r + 1) := fun r => (build r).1
  have hv_compat : ∀ r : ℕ,
      (Ideal.Quotient.factorPow (maximalIdeal R) (show r + 1 ≤ r + 2 by omega)).comp
        (v_seq (r + 1)) = v_seq r := fun r => hbuild_step r
  obtain ⟨vInf, hvInf⟩ := compatible_hom_limit (maximalIdeal R) v_seq hv_compat
  refine ⟨vInf, ?_⟩
  ext b
  have hsm : ∀ r : ℕ, vInf ((g ^ d) b) - hInf b ∈ maximalIdeal R ^ r := by
    intro r
    cases r with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ r =>
      have h1 := congrArg (fun f : B →+* R ⧸ maximalIdeal R ^ (r + 1) => f ((g ^ d) b)) (hvInf r)
      have h2 := congrArg (fun f : B →+* R ⧸ maximalIdeal R ^ (r + 1) => f b) (hhInf r)
      have h3 := congrArg (fun f : B →+* R ⧸ maximalIdeal R ^ (r + 1) => f b)
        (hT_pow r (build r).1 (hT'_sub_T r (build r).1 (build r).2))
      simp only [RingHom.comp_apply] at h1 h2 h3
      exact Ideal.Quotient.eq.mp (h1.trans (h3.trans h2.symm))
  have h0 : vInf ((g ^ d) b) - hInf b = 0 :=
    IsHausdorff.haus' (I := maximalIdeal R) (M := R) (vInf ((g ^ d) b) - hInf b) fun r => by
      rw [smodEq_ideal_iff, sub_zero]
      exact hsm r
  exact sub_eq_zero.mp h0

end LocalFieldAndCycle

/-- Case `q > 1` of `lem:baseprojection`: if an orbit on a model `Y` over a complete DVR `S`
has a reduced periodic cycle of length `a > 0` and arbitrarily deep integral predecessors along
the cycle, then `Stalk.cycle_dml` forces every closed target to be visited periodically. -/
theorem baseProjection_q_gt_one_dml
    {S : Type} [CommRing S] [IsLocalRing S] [Finite (ResidueField S)]
    {Y : Scheme.{0}} [IsLocallyNoetherian Y]
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) {d : ℕ}
    (ram : maximalIdeal S ^ d ≤ Ideal.span {(p : S)})
    (sep : ∀ a : S, (∀ v : S →+ ℤ_[p], v a = 0) → a = 0)
    (F : Y ⟶ Y) (u : Sp S ⟶ Y) {a : ℕ} (ha : 0 < a)
    (fix : morphismIterate F a (u (closedPoint S)) = u (closedPoint S))
    (hbranch : HasPredecessors (morphismIterate F a) u)
    (η : PrimeSpectrum S) (hη : η.asIdeal = ⊥)
    (T : Set Y) (ht : IsClosed T) :
    Visits F (u η) T :=
  cycle_dml hp ram sep F u ha fix hbranch η hη T ht

/-! ### Part 3: Height excess engine and `prop:fibration` (§14.1) -/

section HeightExcess

/-- **Excess-growth lemma (`prop:fibration`, lines 2910–2915)**:
Suppose `t_n > 0`, `t_{n+1} ≤ γ t_n`, and `h_{n+1} ≥ α h_n - C t_n` for all `n ≥ N₀`, with
`1 < γ < α` and `0 ≤ C`. Let `M₀ = C / (α - γ)`. If along a cofinal visit subsequence `φ j → ∞`
the ratio `h (φ j) / t (φ j)` converges to `R`, then `h_n ≤ max R M₀ * t_n` for ALL `n ≥ N₀`. -/
theorem excess_bound_of_relative_growth {h t : ℕ → ℝ} {α γ C M₀ R : ℝ} {N₀ : ℕ}
    (hγ : 1 < γ) (hγα : γ < α) (hC : 0 ≤ C) (hM₀ : M₀ = C / (α - γ))
    (ht_pos : ∀ n ≥ N₀, 0 < t n)
    (ht_step : ∀ n ≥ N₀, t (n + 1) ≤ γ * t n)
    (hh_step : ∀ n ≥ N₀, α * h n - C * t n ≤ h (n + 1))
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (hratio : Tendsto (fun j => h (φ j) / t (φ j)) atTop (nhds R)) :
    ∀ n ≥ N₀, h n ≤ max R M₀ * t n := by
  have hαγ : 0 < α - γ := sub_pos.mpr hγα
  have hM₀_nn : 0 ≤ M₀ := by rw [hM₀]; exact div_nonneg hC hαγ.le
  have hM₀_eq : C + γ * M₀ = α * M₀ := by
    rw [hM₀]
    field_simp [hαγ.ne']
    ring
  have hαγ_gt1 : 1 < α / γ := (one_lt_div (by linarith)).mpr hγα
  intro n hn
  by_contra hgt
  push Not at hgt
  have hgt_M₀ : M₀ * t n < h n :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right R M₀) (ht_pos n hn).le) hgt
  have hgt_R : R * t n < h n :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left R M₀) (ht_pos n hn).le) hgt
  let u : ℕ → ℝ := fun m => (h m - M₀ * t m) / t m
  have hun_pos : 0 < u n := div_pos (sub_pos.mpr hgt_M₀) (ht_pos n hn)
  have hu_diff_nonneg : ∀ k : ℕ, 0 ≤ h (n + k) - M₀ * t (n + k) := by
    intro k
    induction k with
    | zero => exact sub_nonneg.mpr hgt_M₀.le
    | succ k ih =>
      have hnk1 : N₀ ≤ n + k := by omega
      have ht0 : 0 < t (n + k) := ht_pos (n + k) hnk1
      have hts : t (n + k + 1) ≤ γ * t (n + k) := ht_step (n + k) hnk1
      have hhs : α * h (n + k) - C * t (n + k) ≤ h (n + k + 1) := hh_step (n + k) hnk1
      have hMt : M₀ * t (n + k + 1) ≤ M₀ * (γ * t (n + k)) :=
        mul_le_mul_of_nonneg_left hts hM₀_nn
      have h2 : (α * h (n + k) - C * t (n + k)) - M₀ * (γ * t (n + k)) =
          α * (h (n + k) - M₀ * t (n + k)) := by
        linear_combination -t (n + k) * hM₀_eq
      have hstep_nn : 0 ≤ α * (h (n + k) - M₀ * t (n + k)) := mul_nonneg (by linarith) ih
      rw [show n + (k + 1) = n + k + 1 by omega]
      linarith
  have hu_step : ∀ k : ℕ, (α / γ) * u (n + k) ≤ u (n + k + 1) := by
    intro k
    have hnk : N₀ ≤ n + k := by omega
    have ht0 : 0 < t (n + k) := ht_pos (n + k) hnk
    have ht1 : 0 < t (n + k + 1) := ht_pos (n + k + 1) (by omega)
    have hts : t (n + k + 1) ≤ γ * t (n + k) := ht_step (n + k) hnk
    have hhs : α * h (n + k) - C * t (n + k) ≤ h (n + k + 1) := hh_step (n + k) hnk
    have hMt : M₀ * t (n + k + 1) ≤ M₀ * (γ * t (n + k)) :=
      mul_le_mul_of_nonneg_left hts hM₀_nn
    have hdiff : α * (h (n + k) - M₀ * t (n + k)) ≤ h (n + k + 1) - M₀ * t (n + k + 1) := by
      have h2 : (α * h (n + k) - C * t (n + k)) - M₀ * (γ * t (n + k)) =
          α * (h (n + k) - M₀ * t (n + k)) := by
        linear_combination -t (n + k) * hM₀_eq
      linarith
    have hdiv : (α / γ) * u (n + k) = α * (h (n + k) - M₀ * t (n + k)) / (γ * t (n + k)) := by
      dsimp only [u]
      field_simp [hγ.ne', ht0.ne']
    rw [hdiv]
    exact le_trans
      (div_le_div_of_nonneg_left
        (mul_nonneg (by linarith) (hu_diff_nonneg k)) ht1 hts)
      (div_le_div_of_nonneg_right hdiff ht1.le)
  have hu_mono : ∀ k : ℕ, u n ≤ u (n + k) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hpos_k : 0 ≤ u (n + k) := le_trans hun_pos.le ih
      have h1 : u (n + k) ≤ (α / γ) * u (n + k) := by nlinarith
      exact le_trans ih (h1.trans (hu_step k))
  have hu_one_lt : u n < u (n + 1) := by
    have h1 : u n < (α / γ) * u n := by nlinarith
    have h2 : (α / γ) * u n ≤ u (n + 1) := by simpa using hu_step 0
    exact lt_of_lt_of_le h1 h2
  have hu_one_pos : 0 < u (n + 1) := lt_trans hun_pos hu_one_lt
  have hu_ge_one : ∀ k : ℕ, 1 ≤ k → u (n + 1) ≤ u (n + k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have hpos_k : 0 ≤ u (n + k) := le_trans hu_one_pos.le ih
      have h1 : u (n + k) ≤ (α / γ) * u (n + k) := by nlinarith
      exact le_trans ih (h1.trans (hu_step k))
  have hu_lim : Tendsto (fun j => u (φ j)) atTop (nhds (R - M₀)) := by
    have hsub := hratio.sub (tendsto_const_nhds (x := M₀))
    refine hsub.congr' ?_
    filter_upwards [hφ.eventually (eventually_ge_atTop N₀)] with j hj
    dsimp only [u]
    rw [sub_div, mul_div_cancel_right₀ M₀ (ht_pos (φ j) hj).ne']
  have hun_gt_lim : R - M₀ < u n := by
    dsimp only [u]
    rw [lt_div_iff₀ (ht_pos n hn)]
    linarith
  have hev_lt : ∀ᶠ j in atTop, u (φ j) < u n :=
    hu_lim.eventually (eventually_lt_nhds hun_gt_lim)
  have hev_gt : ∀ᶠ j in atTop, n < φ j :=
    hφ.eventually (eventually_gt_atTop n)
  obtain ⟨j, hj1, hj2⟩ := (hev_lt.and hev_gt).exists
  have hge : u (n + 1) ≤ u (φ j) := by
    have hdecomp : φ j = n + (φ j - n) := by omega
    rw [hdecomp]
    exact hu_ge_one (φ j - n) (by omega)
  linarith

/-- **Additive-drift excess lemma (`lem:cartier`, case `k = 1`, lines 2985–2988)**:
Suppose `b_n > 0`, `b_{n+1} ≤ γ b_n`, and `h_{n+1} ≥ α h_n - C b_n` for all `n ≥ N₀`, with
`1 < γ < α` and `0 ≤ C`. If along a cofinal subsequence `φ j → ∞` the ratio `h (φ j) / b (φ j)`
converges to `R`, then `h_n ≤ max R M₀ * b_n` for ALL `n ≥ N₀`. -/
theorem excess_bound_of_additive_drift {h b : ℕ → ℝ} {α γ C M₀ R : ℝ} {N₀ : ℕ}
    (hγ : 1 < γ) (hγα : γ < α) (hC : 0 ≤ C) (hM₀ : M₀ = C / (α - γ))
    (hb_pos : ∀ n ≥ N₀, 0 < b n)
    (hb_step : ∀ n ≥ N₀, b (n + 1) ≤ γ * b n)
    (hh_step : ∀ n ≥ N₀, α * h n - C * b n ≤ h (n + 1))
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (hratio : Tendsto (fun j => h (φ j) / b (φ j)) atTop (nhds R)) :
    ∀ n ≥ N₀, h n ≤ max R M₀ * b n :=
  excess_bound_of_relative_growth hγ hγα hC hM₀ hb_pos hb_step hh_step φ hφ hratio

end HeightExcess

/-! ### Part 4: `prop:fibration` (degree dichotomy, `q > 1, d = 1` étale lift, and `q = 1, d > 1` exclusion) -/

section PropFibration

/-- Dynamical degree dichotomy in `prop:fibration` (`main.tex` lines 2885–2887):
if `δ = q * d` and `δ = max q d` with `1 < δ`, then `q = 1` or `d = 1`. -/
theorem fibration_degree_dichotomy {q d δ : ℕ} (hδ : 1 < δ)
    (hprod : δ = q * d) (hmax : δ = max q d) :
    q = 1 ∨ d = 1 := by
  rcases le_total q d with hqd | hdq
  · left
    have hm : max q d = d := max_eq_right hqd
    rw [hm, hprod] at hmax
    have hq0 : q ≠ 0 := by intro h0; rw [h0, zero_mul] at hprod; omega
    nlinarith
  · right
    have hm : max q d = q := max_eq_left hdq
    rw [hm, hprod] at hmax
    have hd0 : d ≠ 0 := by intro h0; rw [h0, mul_zero] at hprod; omega
    nlinarith

/-- When the fibration lift `w = fibrationLift p f g hc` is finite flat dominant of cover degree `1`
between integral schemes, `w` is an isomorphism (`prop:fibration`, lines 2889–2890). -/
theorem fibrationLift_isIso_of_coverDegree_one {K : Type} [Field K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (p : X ⟶ B) (f : X ⟶ X) [IsFinite f] (g : B ⟶ B) [IsFinite g] (hc : f ≫ p = p ≫ g)
    [AlgebraicGeometry.IsIntegral (pullback p g : Scheme)]
    [Flat (fibrationLift p f g hc)] [IsDominant (fibrationLift p f g hc)]
    [LocallyOfFinitePresentation (fibrationLift p f g hc)]
    (hdeg : coverDegree (fibrationLift p f g hc) = 1) :
    IsIso (fibrationLift p f g hc) := by
  let w := fibrationLift p f g hc
  have : IsFinite w := fibrationLift_finite p f g hc
  apply (Scheme.Hom.isIso_iff_finrank_eq w).mpr
  funext y
  rw [rank_eq_degree w y, hdeg]
  rfl

/-- If `fibrationLift p f g hc` is an isomorphism and `g` is smooth at `p x`, then `f` is smooth
at `x` (`prop:fibration`, lines 2889–2892). -/
theorem f_smoothAt_of_fibrationLift_iso {X B : Scheme.{0}}
    (p : X ⟶ B) (f : X ⟶ X) [IsFinite f] (g : B ⟶ B) [IsFinite g] (hc : f ≫ p = p ≫ g)
    [IsIso (fibrationLift p f g hc)] {x : X} (hsm : g.SmoothAt (p x)) :
    f.SmoothAt x := by
  have ha : IsPullback (pullback.fst p g) (pullback.snd p g) p g := .of_hasPullback ..
  have hfst : (pullback.fst p g).SmoothAt (fibrationLift p f g hc x) :=
    AlgebraicGeometry.Scheme.Hom.SmoothAt.baseChange ha.flip
      (f := g) (x' := fibrationLift p f g hc x) (by
        rw [← Scheme.Hom.comp_apply, fibrationLift_snd]
        exact hsm)
  have hcomp : f = fibrationLift p f g hc ≫ pullback.fst p g := (fibrationLift_fst p f g hc).symm
  rw [hcomp]
  exact (Scheme.Hom.smoothAt _ _).comp hfst

/-- Smoothness of `M.F` along the reduced orbit cycle in the `q > 1, d = 1` case of `prop:fibration`. -/
theorem fibration_q_gt_one_d_eq_one_smooth_cycle {t : ArithmeticCandidate} (M : OrbitModel t)
    {A : Type} [CommRing A] [IsLocalRing A]
    (b : Sp A ⟶ M.V.toScheme)
    {p_mod : M.W ⟶ M.W} (g_mod : M.W ⟶ M.W) [IsFinite M.F] [IsFinite g_mod]
    (hc_mod : M.F ≫ p_mod = p_mod ≫ g_mod)
    [IsIso (fibrationLift p_mod M.F g_mod hc_mod)]
    {m a : ℕ}
    (hsm_g : ∀ i < a, g_mod.SmoothAt (p_mod (M.point (m + i) (b (closedPoint A))))) :
    ∀ i < a, M.F.SmoothAt (M.point (m + i) (b (closedPoint A))) :=
  fun i hi => f_smoothAt_of_fibrationLift_iso p_mod M.F g_mod hc_mod (hsm_g i hi)

/-- Contradiction with `OrbitModel.non_smooth_on_cycle` in the `q > 1, d = 1` case of `prop:fibration`. -/
theorem fibration_q_gt_one_d_eq_one_exclusion {t : ArithmeticCandidate} (M : OrbitModel t)
    {A k : Type} [CommRing A] [HenselianLocalRing A] [Field k]
    (π : A →+* k) [IsLocalHom π] (hπ : Surjective π)
    (b : Sp A ⟶ M.V.toScheme)
    {p_mod : M.W ⟶ M.W} (g_mod : M.W ⟶ M.W) [IsFinite M.F] [IsFinite g_mod]
    (hc_mod : M.F ≫ p_mod = p_mod ≫ g_mod)
    [IsIso (fibrationLift p_mod M.F g_mod hc_mod)]
    {m a : ℕ} (he : M.point (m + a) (b (closedPoint A)) = M.point m (b (closedPoint A)))
    (hsm_g : ∀ i < a, g_mod.SmoothAt (p_mod (M.point (m + i) (b (closedPoint A)))))
    (miss : ¬ Stalk.HasPredecessors (morphismIterate M.F a) (b ≫ M.point m)) : False := by
  obtain ⟨i, hi, hns⟩ := M.non_smooth_on_cycle π hπ b rfl he miss
  exact hns (fibration_q_gt_one_d_eq_one_smooth_cycle M b g_mod hc_mod hsm_g i hi)

/-- **Case `q = 1, d > 1` of `prop:fibration` (`main.tex` lines 2894–2922)**:
given an orbit with heights `h_n, t_n` (`n ≥ 0`) such that:
- `t_n > 0`, `t_{n+1} ≤ γ t_n` and `h_{n+1} ≥ α h_n - C t_n` eventually (for `1 < γ < α`, `0 ≤ C`),
- for each forward-image curve `j : ℕ` (visited along a cofinal subsequence `φ_j`), the base
  degree `a_j = π^* A · C^{(j)}` is constant (`a_j = a_0 > 0`, since `deg g = 1`) and the visit
  height ratio `h (φ_j k) / t (φ_j k)` converges to `H_j / a_0`,
then the `H`-degrees `H_j` cannot be unbounded (contradicting `lem:boundedfamily`). -/
theorem fibration_q_eq_one_exclusion {h t : ℕ → ℝ} {α γ C M₀ H₀ a₀ : ℝ} {N₀ : ℕ}
    (hγ1 : 1 < γ) (hγα : γ < α) (hC : 0 ≤ C) (hM₀ : M₀ = C / (α - γ)) (ha₀ : 0 < a₀)
    (ht_pos : ∀ n ≥ N₀, 0 < t n)
    (ht_step : ∀ n ≥ N₀, t (n + 1) ≤ γ * t n)
    (hh_step : ∀ n ≥ N₀, α * h n - C * t n ≤ h (n + 1))
    (φ : ℕ → ℕ → ℕ)
    (hφ_cofinal : ∀ j, Tendsto (φ j) atTop atTop)
    (hφ0_ratio : Tendsto (fun k => h (φ 0 k) / t (φ 0 k)) atTop (nhds (H₀ / a₀)))
    (hunbounded : ∀ B : ℝ, ∃ j, ∃ H_j : ℝ,
      Tendsto (fun k => h (φ j k) / t (φ j k)) atTop (nhds (H_j / a₀)) ∧ B < H_j) :
    False := by
  have hbound : ∀ n ≥ N₀, h n ≤ max (H₀ / a₀) M₀ * t n :=
    excess_bound_of_relative_growth hγ1 hγα hC hM₀ ht_pos ht_step hh_step (φ 0)
      (hφ_cofinal 0) hφ0_ratio
  let B : ℝ := max (H₀ / a₀) M₀ * a₀
  obtain ⟨j, H_j, hlim, hgt⟩ := hunbounded B
  have hev_le : ∀ᶠ k in atTop, h (φ j k) / t (φ j k) ≤ max (H₀ / a₀) M₀ := by
    filter_upwards [(hφ_cofinal j).eventually (eventually_ge_atTop N₀)] with k hk
    have ht0 : 0 < t (φ j k) := ht_pos (φ j k) hk
    exact (div_le_iff₀ ht0).mpr (hbound (φ j k) hk)
  have hlim_le : H_j / a₀ ≤ max (H₀ / a₀) M₀ :=
    le_of_tendsto hlim hev_le
  have hHj_le : H_j ≤ B := (div_le_iff₀ ha₀).mp hlim_le
  linarith

end PropFibration

end DML.FibrationHeight
