import RapidDML
import ExpandingRationalDML
import ExpandingBridgeClose
import EqualDegreeDML
import SkewLinearDML
import PCFSurfaceDML

/-!
# Theorem 1.3 (`\label{th:rat}`): Unified Master Module for Dynamical Mordell–Lang on Rational Surfaces

Unifies all four cases of **Theorem 1.3** (`main.tex`, lines 129–144) and all unconditional
boundary regimes (`dim ≤ 1`, non-dominant, non-dense, PCF / geometrically PCF surfaces, and
regular birational endomorphisms) into one canonical interface:
1. **Case (1) (`λ > δ`)** via `RapidDML` (`DML.RapidDML.rapid_rational_field_dml`),
2. **Case (2) (`λ < δ`)** via `ExpandingRationalDML` + `ExpandingBridgeClose`,
3. **Case (3) (`λ = δ > 1`)** via `EqualDegreeDML`,
4. **Case (4) (`δ = 1, λ = 1`)** via `SkewLinearDML` (`DML.Skew.bounded_or_quadratic_projective_model_dml`),
5. **Unconditional boundary cases** (`dim ≤ 1`, non-dominant, non-dense, PCF / geometric PCF).
-/

noncomputable section

namespace DML.RationalSurface

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter Function Order Topology
open IsLocalRing
open scoped Classical nonZeroDivisors
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open OAI.NumberTheory.Transcendence.Arith.Local
open DML.Ramification DML.Extension DML.HeightGrowth DML.Specialization DML.Skew DML.PCF

/-! ## Part 1: Canonical Dominant Rational Surface Map & Step-by-Step Orbits -/

section CanonicalInterface

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
variable {π : X ⟶ Sp K} [IsProjective π] [Smooth π]

private theorem isProjective_morphismIterate_rat {X : Scheme.{0}} (f : X ⟶ X) [IsProjective f]
    (n : ℕ) : IsProjective (morphismIterate f n) := by
  induction n with
  | zero => change IsProjective (𝟙 X); infer_instance
  | succ n ih =>
    have : IsProjective (morphismIterate f n) := ih
    change IsProjective (morphismIterate f n ≫ f)
    infer_instance

private theorem isDominant_morphismIterate_rat {X : Scheme.{0}} (f : X ⟶ X) [IsDominant f]
    (n : ℕ) : IsDominant (morphismIterate f n) := by
  induction n with
  | zero => change IsDominant (𝟙 X); infer_instance
  | succ n ih =>
    have : IsDominant (morphismIterate f n) := ih
    change IsDominant (morphismIterate f n ≫ f)
    infer_instance

private theorem isStepIterate_ofEndomorphism_rat {X : Scheme.{0}} (f : X ⟶ X) (n : ℕ) (x : X) :
    DML.RapidDML.IsStepIterate ((⊤ : X.Opens).ι ≫ f) n x (morphismIterate f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    refine ⟨trivial, ?_⟩
    have h1 : ((⊤ : X.Opens).ι ≫ f) ⟨x, trivial⟩ = f x := rfl
    have h2 : morphismIterate f (n + 1) x = morphismIterate f n (f x) := by
      rw [iterate_apply, iterate_apply, Function.iterate_succ_apply]
    rw [h1, h2]
    exact ih (f x)

private def endomorphism_graphRes_rat {K : Type} [Field K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsDominant f]
    (hf : f ≫ π = π) (hf_proj : IsProjective f) (n : ℕ) :
    DML.RapidDML.GraphResolution π ((⊤ : X.Opens).ι ≫ f) n where
  X_n := X
  π_n := π
  dim_n := dim
  p_n := 𝟙 X
  q_n := morphismIterate f n
  projective_pn := inferInstance
  projective_qn := isProjective_morphismIterate_rat f n
  birat_pn := Birat.id X
  dominant_qn := isDominant_morphismIterate_rat f n
  p_over := Category.id_comp π
  q_over := iterate_over f π hf n
  iter_compat := ⟨⊤, ⟨genericPoint X, trivial⟩, fun x => isStepIterate_ofEndomorphism_rat f n x.1⟩

def stepPoint {L : Type} [Field L] (π : X ⟶ Sp K) (e : Sp L ⟶ Sp K) (P : Sp L ⟶ X) (hP : P ≫ π = e) :
    Sp L ⟶ (pullback π e : Scheme.{0}) :=
  pullback.lift (f := π) (g := e) P (𝟙 (Sp L)) (by rw [Category.id_comp]; exact hP)

theorem stepPoint_fst_rat {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (e : Sp L ⟶ Sp K) (P : Sp L ⟶ X) (hP : P ≫ π = e) :
    stepPoint π e P hP ≫ pullback.fst π e = P :=
  pullback.lift_fst _ _ _

/-- Base-changed rational self-map `f_L : dom_L ⟶ X_L` induced by `fDom : dom.toScheme ⟶ X`
over `e : Sp L ⟶ Sp K`. -/
def baseChangeMap {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    {π : X ⟶ Sp K} {dom : X.Opens} (fDom : dom.toScheme ⟶ X)
    (fDom_over : fDom ≫ π = dom.ι ≫ π) (e : Sp L ⟶ Sp K) :
    (pullback dom.ι (pullback.fst π e) : Scheme.{0}) ⟶ (pullback π e : Scheme.{0}) :=
  pullback.lift
    (pullback.fst dom.ι (pullback.fst π e) ≫ fDom)
    (pullback.snd dom.ι (pullback.fst π e) ≫ pullback.snd π e)
    (by
      rw [Category.assoc, fDom_over, ← Category.assoc, pullback.condition,
        Category.assoc, Category.assoc, pullback.condition])

/-- True step-by-step orbit predicate over `e : Sp L ⟶ Sp K`: at every step `n`, `P n` factors
through `dom` via `P_dom : Sp L ⟶ dom.toScheme` and `P_dom ≫ fDom = P (n + 1)` (equivalently,
`stepPoint π e (P n) (hP n)` lifts to `dom_L` and maps under `baseChangeMap fDom fDom_over e` to
`stepPoint π e (P (n + 1)) (hP (n + 1))`). -/
def IsBaseChangeOrbit {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    {dom : X.Opens} (fDom : dom.toScheme ⟶ X)
    (_e : Sp L ⟶ Sp K) (P : ℕ → (Sp L ⟶ X)) : Prop :=
  ∀ n : ℕ, ∃ P_dom : Sp L ⟶ dom.toScheme,
    P_dom ≫ dom.ι = P n ∧ P_dom ≫ fDom = P (n + 1)

theorem isBaseChangeOrbit_iff_baseChangeMap {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    {π : X ⟶ Sp K} {dom : X.Opens} (fDom : dom.toScheme ⟶ X)
    (fDom_over : fDom ≫ π = dom.ι ≫ π) (e : Sp L ⟶ Sp K)
    (P : ℕ → (Sp L ⟶ X)) (hP : ∀ n, P n ≫ π = e) :
    IsBaseChangeOrbit fDom e P ↔
      ∀ n : ℕ, ∃ z : Sp L ⟶ (pullback dom.ι (pullback.fst π e) : Scheme.{0}),
        z ≫ pullback.snd dom.ι (pullback.fst π e) = stepPoint π e (P n) (hP n) ∧
        z ≫ baseChangeMap fDom fDom_over e = stepPoint π e (P (n + 1)) (hP (n + 1)) := by
  constructor
  · intro horb n
    obtain ⟨P_dom, h1, h2⟩ := horb n
    let z : Sp L ⟶ (pullback dom.ι (pullback.fst π e) : Scheme.{0}) :=
      pullback.lift P_dom (stepPoint π e (P n) (hP n))
        (by rw [h1]; exact (stepPoint_fst_rat π e (P n) (hP n)).symm)
    refine ⟨z, pullback.lift_snd _ _ _, ?_⟩
    apply pullback.hom_ext
    · simp only [z, baseChangeMap, stepPoint_fst_rat, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc]
      exact h2
    · simp only [z, baseChangeMap, stepPoint, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc]
  · intro hex n
    obtain ⟨z, hz_snd, hz_step⟩ := hex n
    refine ⟨z ≫ pullback.fst dom.ι (pullback.fst π e), ?_, ?_⟩
    · calc (z ≫ pullback.fst dom.ι (pullback.fst π e)) ≫ dom.ι
          = z ≫ (pullback.snd dom.ι (pullback.fst π e) ≫ pullback.fst π e) := by
            rw [Category.assoc, pullback.condition]
        _ = stepPoint π e (P n) (hP n) ≫ pullback.fst π e := by rw [← Category.assoc, hz_snd]
        _ = P n := stepPoint_fst_rat π e (P n) (hP n)
    · calc (z ≫ pullback.fst dom.ι (pullback.fst π e)) ≫ fDom
          = z ≫ (baseChangeMap fDom fDom_over e ≫ pullback.fst π e) := by
            rw [baseChangeMap, Category.assoc, pullback.lift_fst]
        _ = stepPoint π e (P (n + 1)) (hP (n + 1)) ≫ pullback.fst π e := by
            rw [← Category.assoc, hz_step]
        _ = P (n + 1) := stepPoint_fst_rat π e (P (n + 1)) (hP (n + 1))

/-- Canonical dominant rational self-map of a smooth projective integral surface `π : X ⟶ Sp K`
over a char-0 field `K`, independent of the ordering between `lam` and `coverDegree q`, with
`degSeq n` tied directly to the geometric graph intersection degrees `(p_n^* H · q_n^* H)` on
smooth projective resolutions `graphRes n` of the graphs of `f^n` (`main.tex`, lines 119–124). -/
structure DominantRationalSurfaceMap (π : X ⟶ Sp K) [IsProjective π] [Smooth π] where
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
  dim : topologicalKrullDim X = 2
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
  graphRes : ∀ n : ℕ, DML.RapidDML.GraphResolution π fDom n
  degSeq : ℕ → ℤ
  degSeq_eq : ∀ n : ℕ, degSeq n = (graphRes n).intersectionDegree H
  lam : ℝ
  tendsto_lam : Tendsto (fun n : ℕ => (degSeq n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 lam)

attribute [instance] DominantRationalSurfaceMap.integral'
  DominantRationalSurfaceMap.projective' DominantRationalSurfaceMap.smooth'
  DominantRationalSurfaceMap.geomIntegral'
  DominantRationalSurfaceMap.projective_p DominantRationalSurfaceMap.projective_q
  DominantRationalSurfaceMap.dominant_q

structure StepByStepOrbit (R : DominantRationalSurfaceMap π) (x₀ : X) where
  pts : ℕ → X
  start : pts 0 = x₀
  inDom : ∀ n : ℕ, pts n ∈ R.dom
  step : ∀ n : ℕ, R.fDom ⟨pts n, inDom n⟩ = pts (n + 1)

structure RationalSchemeOrbit (R : DominantRationalSurfaceMap π) where
  x₀ : X
  pts : StepByStepOrbit R x₀
  P : ℕ → (Sp K ⟶ X)
  hP : ∀ n, P n ≫ π = 𝟙 (Sp K)
  hP_eq : ∀ n, (P n) (Classical.ofNonempty : Sp K) = pts.pts n
  horb : IsBaseChangeOrbit R.fDom (𝟙 (Sp K)) P

def RationalSchemeDML (R : DominantRationalSurfaceMap π) : Prop :=
  ∀ (orb : RationalSchemeOrbit R) (Y : Set X), IsClosed Y → DML.PeriodicTail (fun n => orb.pts.pts n ∈ Y)

def StepByStepSchemeDML (R : DominantRationalSurfaceMap π) : Prop :=
  ∀ (x₀ : X) (pts : StepByStepOrbit R x₀) (Y : Set X), IsClosed Y → DML.PeriodicTail (fun n => pts.pts n ∈ Y)

/-- `RationalFieldDML R`: for every field extension `L / K`, every base-change orbit
`P : ℕ → (Sp L ⟶ X)` over `e : Sp L ⟶ Sp K` satisfying `IsBaseChangeOrbit π R.fDom e P`
(true step-by-step iteration of `f_L : dom_L ⟶ X_L`), and every closed target `Y ⊆ X_L`,
membership is eventually periodic. -/
def RationalFieldDML (R : DominantRationalSurfaceMap π) : Prop :=
  ∀ (L : Type) [Field L] (e : Sp L ⟶ Sp K)
    (P : ℕ → (Sp L ⟶ X)) (hP : ∀ n, P n ≫ π = e)
    (_horb : IsBaseChangeOrbit R.fDom e P)
    (Y : Set (pullback π e : Scheme.{0})), IsClosed Y →
      DML.PeriodicTail (fun n => stepPoint π e (P n) (hP n) (Classical.ofNonempty : Sp L) ∈ Y)

abbrev EndoDynDegTendsto (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π) (H : X.Line) (lam : ℝ) : Prop :=
  Tendsto (fun n : ℕ =>
      (iterateDegree (geomπ π) ((DML.RapidDML.rapid_geom_dim_eq π).trans dim)
        (DML.RapidDML.rapid_geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
    atTop (𝓝 lam)

omit [CharZero K] in
theorem RationalFieldDML.to_schemeDML {R : DominantRationalSurfaceMap π}
    (h : RationalFieldDML R) : RationalSchemeDML R := by
  intro orb Y hY
  let zK : Sp K := Classical.ofNonempty; let e : Sp K ⟶ Sp K := 𝟙 (Sp K)
  have hP' : ∀ n, orb.P n ≫ π = e := fun n => by dsimp only [e]; rw [orb.hP n]
  obtain ⟨p, hp, hper⟩ := h K e orb.P hP' orb.horb
    ((pullback.fst π e) ⁻¹' Y) (hY.preimage (pullback.fst π e).continuous)
  refine ⟨p, hp, ?_⟩
  have heq : ∀ n, (stepPoint π e (orb.P n) (hP' n) zK ∈ (pullback.fst π e) ⁻¹' Y ↔ orb.pts.pts n ∈ Y) := fun n => by
    have hpt : pullback.fst π e (stepPoint π e (orb.P n) (hP' n) zK) = orb.pts.pts n := by
      have h1 : stepPoint π e (orb.P n) (hP' n) ≫ pullback.fst π e = orb.P n := pullback.lift_fst _ _ _
      rw [← Scheme.Hom.comp_apply, h1, orb.hP_eq n]
    rw [Set.mem_preimage, hpt]
  filter_upwards [hper] with n hn
  exact (heq (n + p)).symm.trans (hn.trans (heq n))

omit [CharZero K] in
/-- Unconditional: every dominant rational surface self-map has generic degree `1 ≤ coverDegree R.q`. -/
theorem one_le_coverDegree (R : DominantRationalSurfaceMap π) : 1 ≤ coverDegree R.q := by
  have _ := IsProjective.isProper π
  let _ := π.spFn.toAlgebra; let _ := R.π'.spFn.toAlgebra; let _ := R.q.mapFn.toAlgebra
  have htX : Algebra.trdeg K X.Fn = 2 := DML.RapidDML.scheme_trdeg π R.dim
  have htX' : Algebra.trdeg K R.X'.Fn = 2 := DML.RapidDML.scheme_trdeg R.π' R.dim'
  have : IsScalarTower K X.Fn R.X'.Fn := IsScalarTower.of_algebraMap_eq fun z => by
    change R.π'.spFn z = R.q.mapFn (π.spFn z); rw [← R.q.spFn_comp, R.q_over]
  have hadd := trdeg_add_eq K X.Fn (A := R.X'.Fn); rw [htX, htX'] at hadd
  have htr0 : Algebra.trdeg X.Fn R.X'.Fn = 0 := by
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (lt_of_le_of_lt (le_add_self.trans_eq hadd) (by simp))
    rw [hn, show (2 : Cardinal) = ((2 : ℕ) : Cardinal) from rfl, ← Nat.cast_add] at hadd
    have hn0 : n = 0 := by norm_cast at hadd; omega
    rw [hn, hn0, Nat.cast_zero]
  have halg : Algebra.IsAlgebraic X.Fn R.X'.Fn := trdeg_eq_zero_iff.mp htr0
  have _ : Algebra.EssFiniteType K R.X'.Fn := R.π'.essFiniteType_spFn
  obtain ⟨σ₀, hσ₀⟩ := (Algebra.essFiniteType_iff (R := X.Fn) (S := R.X'.Fn)).mp
    (Algebra.EssFiniteType.of_comp K X.Fn R.X'.Fn)
  let E : IntermediateField X.Fn R.X'.Fn := IntermediateField.adjoin X.Fn (σ₀ : Set R.X'.Fn)
  have hE_top : E = ⊤ := by
    rw [eq_top_iff]; intro x _
    by_cases hx : x = 0
    · rw [hx]; exact E.zero_mem
    · obtain ⟨t, htE, ht_unit, hxt⟩ := hσ₀ x
      have hle : Algebra.adjoin X.Fn (σ₀ : Set R.X'.Fn) ≤ E.toSubalgebra :=
        Algebra.adjoin_le fun y hy => IntermediateField.subset_adjoin X.Fn (σ₀ : Set R.X'.Fn) hy
      have hxE : x = (x * t) * t⁻¹ := by field_simp [ht_unit.ne_zero]
      rw [hxE]; exact E.mul_mem (hle hxt) (E.inv_mem (hle htE))
  have : FiniteDimensional X.Fn E :=
    IntermediateField.finiteDimensional_adjoin fun y _ => (halg.isAlgebraic (R := X.Fn) y).isIntegral
  have : Module.Finite X.Fn R.X'.Fn :=
    Module.Finite.equiv ((IntermediateField.equivOfEq hE_top).trans IntermediateField.topEquiv).toLinearEquiv
  exact Module.finrank_pos

omit [CharZero K] in
theorem one_le_lam_of_degSeq_pos (R : DominantRationalSurfaceMap π)
    (hdeg : ∀ n : ℕ, 1 ≤ R.degSeq n) : 1 ≤ R.lam :=
  DML.ExpandingRational.one_le_of_tendsto_rpow_inv hdeg R.tendsto_lam

def DominantRationalSurfaceMap.ofEndomorphism (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsDominant f]
    (hf : f ≫ π = π) (hf_proj : IsProjective f) {H : X.Line} (hH : H.IsAmple) {lam : ℝ}
    (hlam : EndoDynDegTendsto π dim f hf H lam) : DominantRationalSurfaceMap π where
  dom := ⊤; dom_nonempty := ⟨genericPoint X, trivial⟩
  fDom := (⊤ : X.Opens).ι ≫ f; fDom_over := by rw [Category.assoc, hf]
  X' := X; π' := π; dim := dim; dim' := dim; p := 𝟙 X; q := f
  projective_q := hf_proj; birat_p := Birat.id X
  p_over := Category.id_comp π; q_over := hf; graph_compat := fun _ _ => rfl
  H := H; ample_H := hH
  graphRes := endomorphism_graphRes_rat π dim f hf hf_proj
  degSeq := fun n => (iterateDegree (geomπ π) ((DML.RapidDML.rapid_geom_dim_eq π).trans dim)
    (DML.RapidDML.rapid_geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℤ)
  degSeq_eq := fun n => (DML.RapidDML.graphIntersection_endomorphism_eq_iterateDegree π dim f hf H n).symm
  lam := lam; tendsto_lam := hlam

private theorem morphismIterate_id_eq {X : Scheme.{0}} (n : ℕ) :
    morphismIterate (𝟙 X) n = 𝟙 X := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change morphismIterate (𝟙 X) n ≫ 𝟙 X = 𝟙 X
    rw [ih, Category.id_comp]

private theorem tendsto_const_rpow_inv_one {D : ℕ} (hD : 0 < D) :
    Tendsto (fun n : ℕ => (D : ℝ) ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (D : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun n : ℕ => Real.exp (Real.log (D : ℝ) / (n : ℝ))) atTop (𝓝 (Real.exp 0)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hlog
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hD), mul_one_div]

/-- Canonical `DominantRationalSurfaceMap` for the identity morphism `f = 𝟙 X`, with constant
graph-intersection degree sequence `degSeq n = (H_geom)^2` and `lam = 1` discharged unconditionally. -/
def DominantRationalSurfaceMap.ofIdentity (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2)
    {H : X.Line} (hH : H.IsAmple) : DominantRationalSurfaceMap π := by
  have := IsProjective.isProper π
  have : AlgebraicGeometry.IsIntegral (geom π) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (geomπ π)
  let dim_geom : topologicalKrullDim (geom π) = 2 := (DML.RapidDML.rapid_geom_dim_eq π).trans dim
  let H_geom : (geom π).Line := (geomProj π).lineMap H
  let f_id : geom π ⟶ geom π := DML.RapidDML.rapid_geomSelfMap π (𝟙 X) (Category.id_comp π)
  let D : ℤ := iterateDegree (geomπ π) dim_geom f_id H_geom 0
  have hD_eq : ∀ n : ℕ, iterateDegree (geomπ π) dim_geom f_id H_geom n = D := by
    intro n
    unfold iterateDegree
    have hm : morphismIterate f_id n = 𝟙 (geom π) := by
      calc morphismIterate f_id n
          = DML.RapidDML.baseChangeHom π π (morphismIterate (𝟙 X) n)
              (iterate_over (𝟙 X) π (Category.id_comp π) n) (geomBase K) :=
            (DML.RapidDML.baseChangeHom_morphismIterate π (𝟙 X) (Category.id_comp π) (geomBase K) n).symm
        _ = DML.RapidDML.baseChangeHom π π (𝟙 X) (Category.id_comp π) (geomBase K) := by
            congr 1; exact morphismIterate_id_eq n
        _ = 𝟙 (geom π) := DML.RapidDML.baseChangeHom_id π (geomBase K)
    rw [hm, Scheme.Hom.id_lineMap]
    dsimp only [D]
    unfold iterateDegree
    have h0 : morphismIterate f_id 0 = 𝟙 (geom π) := rfl
    rw [h0, Scheme.Hom.id_lineMap]
  have hD_pos : 0 < D := by
    have : IsAffineHom (geomProj π) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback ..).flip inferInstance
    dsimp only [D]
    unfold iterateDegree
    have h0 : morphismIterate f_id 0 = 𝟙 (geom π) := rfl
    rw [h0, Scheme.Hom.id_lineMap]
    exact DML.Ramification.ample_intersection_pos (geomπ π) dim_geom (hH.pull_affine (geomProj π))
  have hD_nat : 0 < D.toNat := Int.pos_iff_toNat_pos.mp hD_pos
  have hD_cast : (D.toNat : ℤ) = D := Int.toNat_of_nonneg hD_pos.le
  refine
    { dom := ⊤
      dom_nonempty := ⟨genericPoint X, trivial⟩
      fDom := (⊤ : X.Opens).ι ≫ 𝟙 X
      fDom_over := by rw [Category.assoc, Category.id_comp]
      X' := X
      π' := π
      dim := dim
      dim' := dim
      p := 𝟙 X
      q := 𝟙 X
      projective_q := inferInstance
      birat_p := Birat.id X
      p_over := Category.id_comp π
      q_over := Category.id_comp π
      graph_compat := fun _ _ => rfl
      H := H
      ample_H := hH
      graphRes := endomorphism_graphRes_rat π dim (𝟙 X) (Category.id_comp π) inferInstance
      degSeq := fun _ => D
      degSeq_eq := fun n => by
        change D = DML.RapidDML.graphIntersection π π dim (𝟙 X) (morphismIterate (𝟙 X) n)
          (Category.id_comp π) (iterate_over (𝟙 X) π (Category.id_comp π) n) H
        exact (hD_eq n).symm.trans
          (DML.RapidDML.graphIntersection_endomorphism_eq_iterateDegree
            π dim (𝟙 X) (Category.id_comp π) H n).symm
      lam := 1
      tendsto_lam := ?_ }
  have ht := tendsto_const_rpow_inv_one hD_nat
  refine ht.congr fun n => ?_
  rw [show (D.toNat : ℝ) = (D : ℝ) by exact_mod_cast hD_cast]

omit [CharZero K] in
/-- Unconditional: any rational surface map whose step acts as the identity (`∀ P, P_dom ≫ dom.ι = P →
P_dom ≫ fDom = P`) forces every base-change orbit to be constant (`∀ n, P n = P 0`) and satisfies
`RationalFieldDML`. -/
theorem rationalFieldDML_of_id_fDom {R : DominantRationalSurfaceMap π}
    (hid : ∀ (L : Type) [Field L] (P_dom : Sp L ⟶ R.dom.toScheme) (P : Sp L ⟶ X),
      P_dom ≫ R.dom.ι = P → P_dom ≫ R.fDom = P) :
    (∀ (L : Type) [Field L] (e : Sp L ⟶ Sp K) (P : ℕ → (Sp L ⟶ X)),
      IsBaseChangeOrbit R.fDom e P → ∀ n : ℕ, P n = P 0) ∧
    RationalFieldDML R := by
  have hconst : ∀ (L : Type) [Field L] (e : Sp L ⟶ Sp K) (P : ℕ → (Sp L ⟶ X)),
      IsBaseChangeOrbit R.fDom e P → ∀ n : ℕ, P n = P 0 := by
    intro L _ e P horb n
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨P_dom, h1, h2⟩ := horb n
      exact (h2.symm.trans (hid L P_dom (P n) h1)).trans ih
  refine ⟨hconst, fun L _ e P hP horb Y _hY => ?_⟩
  have hpt : ∀ n : ℕ, stepPoint π e (P n) (hP n) = stepPoint π e (P 0) (hP 0) := fun n => by
    dsimp only [stepPoint]; congr 1; exact hconst L e P horb n
  refine ⟨1, one_pos, Eventually.of_forall fun n => ?_⟩
  dsimp only
  rw [hpt (n + 1), hpt n]

omit [CharZero K] in
/-- Unconditional: for any rational surface map whose step acts as the identity over `L`, any
sequence `P : ℕ → (Sp L ⟶ X)` with `P n ≠ P (n + 1)` at some `n` (in particular any conjugate-point
switching sequence) is NOT a valid base-change orbit (`¬ IsBaseChangeOrbit π R.fDom e P`). -/
theorem not_isBaseChangeOrbit_of_id_ne {R : DominantRationalSurfaceMap π}
    {L : Type} [Field L]
    (hid : ∀ (P_dom : Sp L ⟶ R.dom.toScheme) (P : Sp L ⟶ X),
      P_dom ≫ R.dom.ι = P → P_dom ≫ R.fDom = P)
    {e : Sp L ⟶ Sp K} {P : ℕ → (Sp L ⟶ X)} (n : ℕ) (hne : P n ≠ P (n + 1)) :
    ¬ IsBaseChangeOrbit R.fDom e P := by
  intro horb
  obtain ⟨P_dom, h1, h2⟩ := horb n
  exact hne ((h2.symm.trans (hid P_dom (P n) h1)).symm)

omit [CharZero K] in
/-- **Unconditional closure of the `f = id` conjugate-point counterexample (`rationalFieldDML_id_no_counterexample`)**:
for the canonical identity rational surface map `R = ofIdentity π dim hH`, every base-change orbit
over any field extension `L / K` is constant (`∀ n, P n = P 0`), any non-constant sequence
(including any Galois-conjugate switching sequence) violates `IsBaseChangeOrbit`, and both
`RationalFieldDML R` and `RationalSchemeDML R` hold unconditionally. -/
theorem rationalFieldDML_id_no_counterexample (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2)
    {H : X.Line} (hH : H.IsAmple) :
    let R := DominantRationalSurfaceMap.ofIdentity π dim hH
    (∀ (L : Type) [Field L] (e : Sp L ⟶ Sp K) (P : ℕ → (Sp L ⟶ X)),
      IsBaseChangeOrbit R.fDom e P → ∀ n : ℕ, P n = P 0) ∧
    (∀ (L : Type) [Field L] (e : Sp L ⟶ Sp K) (P : ℕ → (Sp L ⟶ X)),
      (∃ n : ℕ, P n ≠ P (n + 1)) → ¬ IsBaseChangeOrbit R.fDom e P) ∧
    RationalFieldDML R ∧ RationalSchemeDML R := by
  let R := DominantRationalSurfaceMap.ofIdentity π dim hH
  have hid : ∀ (L : Type) [Field L] (P_dom : Sp L ⟶ R.dom.toScheme) (P : Sp L ⟶ X),
      P_dom ≫ R.dom.ι = P → P_dom ≫ R.fDom = P := by
    intro L _ P_dom P hP
    change (P_dom ≫ (⊤ : X.Opens).ι) ≫ 𝟙 X = P
    rw [show (P_dom ≫ (⊤ : X.Opens).ι) = P from hP, Category.comp_id]
  obtain ⟨hconst, hfdml⟩ := rationalFieldDML_of_id_fDom (R := R) hid
  refine ⟨hconst, fun L _ e P ⟨n, hne⟩ horb =>
    not_isBaseChangeOrbit_of_id_ne (hid L) n hne horb, hfdml, hfdml.to_schemeDML⟩

omit [CharZero K] in
theorem RationalFieldDML.to_endomorphism_fieldDML (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsDominant f]
    (hf : f ≫ π = π) (hf_proj : IsProjective f) {H : X.Line} (hH : H.IsAmple) {lam : ℝ}
    (hlam : EndoDynDegTendsto π dim f hf H lam)
    (h : RationalFieldDML (DominantRationalSurfaceMap.ofEndomorphism π dim f hf hf_proj hH hlam)) :
    FieldDML π f hf := by
  intro L _ P₀ z Y hY
  let R := DominantRationalSurfaceMap.ofEndomorphism π dim f hf hf_proj hH hlam
  let e : Sp L ⟶ Sp K := P₀ ≫ π; let zL : Sp L := Classical.ofNonempty
  let P : ℕ → (Sp L ⟶ X) := fun n => P₀ ≫ morphismIterate f n
  have hP : ∀ n, P n ≫ π = e := fun n => by dsimp only [P]; rw [Category.assoc, iterate_over f π hf]
  have horb : IsBaseChangeOrbit R.fDom e P := fun n => by
    let P_dom : Sp L ⟶ (⊤ : X.Opens).toScheme :=
      IsOpenImmersion.lift (⊤ : X.Opens).ι (P n) (by rintro _ ⟨x, rfl⟩; exact ⟨⟨P n x, trivial⟩, rfl⟩)
    have hfac : P_dom ≫ (⊤ : X.Opens).ι = P n :=
      IsOpenImmersion.lift_fac (⊤ : X.Opens).ι (P n) _
    refine ⟨P_dom, hfac, ?_⟩
    change (P_dom ≫ (⊤ : X.Opens).ι) ≫ f = P₀ ≫ (morphismIterate f n ≫ f)
    rw [hfac]
    exact (Category.assoc P₀ (morphismIterate f n) f).symm
  have hres := h L e P hP horb Y hY
  have heq_mem : (fun n => stepPoint π e (P n) (hP n) zL ∈ Y) = (fun n => Extension.iteratePoint π f hf P₀ n z ∈ Y) := by
    funext n
    have hpt1 : stepPoint π e (P n) (hP n) = Extension.iteratePoint π f hf P₀ n := by apply pullback.hom_ext <;> rfl
    rw [hpt1, congrArg (Extension.iteratePoint π f hf P₀ n) (Subsingleton.elim zL z)]
  rwa [heq_mem] at hres

omit [CharZero K] in
theorem RationalFieldDML.to_endomorphism_schemeDML (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsDominant f]
    (hf : f ≫ π = π) (hf_proj : IsProjective f) {H : X.Line} (hH : H.IsAmple) {lam : ℝ}
    (hlam : EndoDynDegTendsto π dim f hf H lam)
    (h : RationalFieldDML (DominantRationalSurfaceMap.ofEndomorphism π dim f hf hf_proj hH hlam)) : SchemeDML f :=
  FieldDML.to_scheme π f hf (RationalFieldDML.to_endomorphism_fieldDML π dim f hf hf_proj hH hlam h)

end CanonicalInterface

/-! ## Part 2: 1-to-1 Conversions Across `RapidDML`, `ExpandingRational`, and `EqualDegree` -/

section CrossModuleConversions

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
variable {π : X ⟶ Sp K} [IsProjective π] [Smooth π]

omit [AlgebraicGeometry.IsIntegral X] in
private theorem isStepIterate_rapid_iff_expanding {dom : X.Opens} (fDom : dom.toScheme ⟶ X)
    (n : ℕ) (x₀ x₁ : X) :
    DML.RapidDML.IsStepIterate fDom n x₀ x₁ ↔ DML.ExpandingRational.IsStepIterate fDom n x₀ x₁ := by
  induction n generalizing x₀ x₁ with
  | zero => rfl
  | succ n ih =>
    constructor
    · rintro ⟨hx₀, hrest⟩; exact ⟨hx₀, (ih _ _).mp hrest⟩
    · rintro ⟨hx₀, hrest⟩; exact ⟨hx₀, (ih _ _).mpr hrest⟩

omit [AlgebraicGeometry.IsIntegral X] in
private theorem isStepIterate_rapid_iff_equalDegree {dom : X.Opens} (fDom : dom.toScheme ⟶ X)
    (n : ℕ) (x₀ x₁ : X) :
    DML.RapidDML.IsStepIterate fDom n x₀ x₁ ↔ DML.EqualDegree.IsStepIterate fDom n x₀ x₁ := by
  induction n generalizing x₀ x₁ with
  | zero => rfl
  | succ n ih =>
    constructor
    · rintro ⟨hx₀, hrest⟩; exact ⟨hx₀, (ih _ _).mp hrest⟩
    · rintro ⟨hx₀, hrest⟩; exact ⟨hx₀, (ih _ _).mpr hrest⟩

private def graphResToExpanding {dom : X.Opens} {fDom : dom.toScheme ⟶ X} {n : ℕ}
    (G : DML.RapidDML.GraphResolution π fDom n) : DML.ExpandingRational.GraphResolution π fDom n where
  X_n := G.X_n; integral_n := G.integral_n; π_n := G.π_n; projective_n := G.projective_n
  smooth_n := G.smooth_n; geomIntegral_n := G.geomIntegral_n; dim_n := G.dim_n
  p_n := G.p_n; q_n := G.q_n; projective_pn := G.projective_pn; projective_qn := G.projective_qn
  birat_pn := G.birat_pn; dominant_qn := G.dominant_qn; p_over := G.p_over; q_over := G.q_over
  iter_compat := let ⟨U, hUne, hU⟩ := G.iter_compat
    ⟨U, hUne, fun x => (isStepIterate_rapid_iff_expanding fDom n (G.p_n x.1) (G.q_n x.1)).mp (hU x)⟩

private def graphResOfExpanding {dom : X.Opens} {fDom : dom.toScheme ⟶ X} {n : ℕ}
    (G : DML.ExpandingRational.GraphResolution π fDom n) : DML.RapidDML.GraphResolution π fDom n where
  X_n := G.X_n; integral_n := G.integral_n; π_n := G.π_n; projective_n := G.projective_n
  smooth_n := G.smooth_n; geomIntegral_n := G.geomIntegral_n; dim_n := G.dim_n
  p_n := G.p_n; q_n := G.q_n; projective_pn := G.projective_pn; projective_qn := G.projective_qn
  birat_pn := G.birat_pn; dominant_qn := G.dominant_qn; p_over := G.p_over; q_over := G.q_over
  iter_compat := let ⟨U, hUne, hU⟩ := G.iter_compat
    ⟨U, hUne, fun x => (isStepIterate_rapid_iff_expanding fDom n (G.p_n x.1) (G.q_n x.1)).mpr (hU x)⟩

private def graphResToEqualDegree {dom : X.Opens} {fDom : dom.toScheme ⟶ X} {n : ℕ}
    (G : DML.RapidDML.GraphResolution π fDom n) : DML.EqualDegree.GraphResolution π fDom n where
  X_n := G.X_n; integral_n := G.integral_n; π_n := G.π_n; projective_n := G.projective_n
  smooth_n := G.smooth_n; geomIntegral_n := G.geomIntegral_n; dim_n := G.dim_n
  p_n := G.p_n; q_n := G.q_n; projective_pn := G.projective_pn; projective_qn := G.projective_qn
  birat_pn := G.birat_pn; dominant_qn := G.dominant_qn; p_over := G.p_over; q_over := G.q_over
  iter_compat := let ⟨U, hUne, hU⟩ := G.iter_compat
    ⟨U, hUne, fun x => (isStepIterate_rapid_iff_equalDegree fDom n (G.p_n x.1) (G.q_n x.1)).mp (hU x)⟩

private def graphResOfEqualDegree {dom : X.Opens} {fDom : dom.toScheme ⟶ X} {n : ℕ}
    (G : DML.EqualDegree.GraphResolution π fDom n) : DML.RapidDML.GraphResolution π fDom n where
  X_n := G.X_n; integral_n := G.integral_n; π_n := G.π_n; projective_n := G.projective_n
  smooth_n := G.smooth_n; geomIntegral_n := G.geomIntegral_n; dim_n := G.dim_n
  p_n := G.p_n; q_n := G.q_n; projective_pn := G.projective_pn; projective_qn := G.projective_qn
  birat_pn := G.birat_pn; dominant_qn := G.dominant_qn; p_over := G.p_over; q_over := G.q_over
  iter_compat := let ⟨U, hUne, hU⟩ := G.iter_compat
    ⟨U, hUne, fun x => (isStepIterate_rapid_iff_equalDegree fDom n (G.p_n x.1) (G.q_n x.1)).mpr (hU x)⟩

def DominantRationalSurfaceMap.toRapid (R : DominantRationalSurfaceMap π)
    (hgt : (coverDegree R.q : ℝ) < R.lam) : DML.RapidDML.DominantRationalSurfaceMap π where
  dom := R.dom; dom_nonempty := R.dom_nonempty; fDom := R.fDom; fDom_over := R.fDom_over
  X' := R.X'; integral' := R.integral'; π' := R.π'; projective' := R.projective'
  smooth' := R.smooth'; geomIntegral' := R.geomIntegral'; dim := R.dim; dim' := R.dim'
  p := R.p; q := R.q; projective_p := R.projective_p; projective_q := R.projective_q
  birat_p := R.birat_p; dominant_q := R.dominant_q; p_over := R.p_over; q_over := R.q_over
  graph_compat := R.graph_compat; H := R.H; ample_H := R.ample_H
  graphRes := R.graphRes; degSeq := R.degSeq; degSeq_eq := R.degSeq_eq
  lam := R.lam; tendsto_lam := R.tendsto_lam; hgt := hgt

def DominantRationalSurfaceMap.ofRapid (R : DML.RapidDML.DominantRationalSurfaceMap π) :
    DominantRationalSurfaceMap π where
  dom := R.dom; dom_nonempty := R.dom_nonempty; fDom := R.fDom; fDom_over := R.fDom_over
  X' := R.X'; integral' := R.integral'; π' := R.π'; projective' := R.projective'
  smooth' := R.smooth'; geomIntegral' := R.geomIntegral'; dim := R.dim; dim' := R.dim'
  p := R.p; q := R.q; projective_p := R.projective_p; projective_q := R.projective_q
  birat_p := R.birat_p; dominant_q := R.dominant_q; p_over := R.p_over; q_over := R.q_over
  graph_compat := R.graph_compat; H := R.H; ample_H := R.ample_H
  graphRes := R.graphRes; degSeq := R.degSeq; degSeq_eq := R.degSeq_eq
  lam := R.lam; tendsto_lam := R.tendsto_lam

def DominantRationalSurfaceMap.toExpanding (R : DominantRationalSurfaceMap π)
    (hlt : R.lam < (coverDegree R.q : ℝ)) : DML.ExpandingRational.DominantRationalSurfaceMap π where
  dom := R.dom; dom_nonempty := R.dom_nonempty; fDom := R.fDom; fDom_over := R.fDom_over
  X' := R.X'; integral' := R.integral'; π' := R.π'; projective' := R.projective'
  smooth' := R.smooth'; geomIntegral' := R.geomIntegral'; dim' := R.dim'
  p := R.p; q := R.q; projective_p := R.projective_p; projective_q := R.projective_q
  birat_p := R.birat_p; dominant_q := R.dominant_q; p_over := R.p_over; q_over := R.q_over
  graph_compat := R.graph_compat; H := R.H; ample_H := R.ample_H
  graphRes := fun n => graphResToExpanding (R.graphRes n)
  degSeq := R.degSeq; degSeq_eq := R.degSeq_eq
  lam := R.lam; tendsto_lam := R.tendsto_lam; hlt := hlt

def DominantRationalSurfaceMap.ofExpanding (R : DML.ExpandingRational.DominantRationalSurfaceMap π)
    (dim : topologicalKrullDim X = 2) : DominantRationalSurfaceMap π where
  dom := R.dom; dom_nonempty := R.dom_nonempty; fDom := R.fDom; fDom_over := R.fDom_over
  X' := R.X'; integral' := R.integral'; π' := R.π'; projective' := R.projective'
  smooth' := R.smooth'; geomIntegral' := R.geomIntegral'; dim := dim; dim' := R.dim'
  p := R.p; q := R.q; projective_p := R.projective_p; projective_q := R.projective_q
  birat_p := R.birat_p; dominant_q := R.dominant_q; p_over := R.p_over; q_over := R.q_over
  graph_compat := R.graph_compat; H := R.H; ample_H := R.ample_H
  graphRes := fun n => graphResOfExpanding (R.graphRes n)
  degSeq := R.degSeq; degSeq_eq := R.degSeq_eq
  lam := R.lam; tendsto_lam := R.tendsto_lam

def DominantRationalSurfaceMap.toEqualDegree (R : DominantRationalSurfaceMap π)
    (heq : R.lam = (coverDegree R.q : ℝ)) (hdeg : 1 < coverDegree R.q) :
    DML.EqualDegree.DominantRationalSurfaceMap π where
  dom := R.dom; dom_nonempty := R.dom_nonempty; fDom := R.fDom; fDom_over := R.fDom_over
  X' := R.X'; integral' := R.integral'; π' := R.π'; projective' := R.projective'
  smooth' := R.smooth'; geomIntegral' := R.geomIntegral'; dim' := R.dim'
  p := R.p; q := R.q; projective_p := R.projective_p; projective_q := R.projective_q
  birat_p := R.birat_p; dominant_q := R.dominant_q; p_over := R.p_over; q_over := R.q_over
  graph_compat := R.graph_compat; H := R.H; ample_H := R.ample_H
  graphRes := fun n => graphResToEqualDegree (R.graphRes n)
  degSeq := R.degSeq; degSeq_eq := R.degSeq_eq
  lam := R.lam; tendsto_lam := R.tendsto_lam; heq := heq; hdeg := hdeg

def DominantRationalSurfaceMap.ofEqualDegree (R : DML.EqualDegree.DominantRationalSurfaceMap π)
    (dim : topologicalKrullDim X = 2) : DominantRationalSurfaceMap π where
  dom := R.dom; dom_nonempty := R.dom_nonempty; fDom := R.fDom; fDom_over := R.fDom_over
  X' := R.X'; integral' := R.integral'; π' := R.π'; projective' := R.projective'
  smooth' := R.smooth'; geomIntegral' := R.geomIntegral'; dim := dim; dim' := R.dim'
  p := R.p; q := R.q; projective_p := R.projective_p; projective_q := R.projective_q
  birat_p := R.birat_p; dominant_q := R.dominant_q; p_over := R.p_over; q_over := R.q_over
  graph_compat := R.graph_compat; H := R.H; ample_H := R.ample_H
  graphRes := fun n => graphResOfEqualDegree (R.graphRes n)
  degSeq := R.degSeq; degSeq_eq := R.degSeq_eq
  lam := R.lam; tendsto_lam := R.tendsto_lam

theorem rationalFieldDML_iff_rapid (R : DominantRationalSurfaceMap π) (hgt : (coverDegree R.q : ℝ) < R.lam) :
    RationalFieldDML R ↔ DML.RapidDML.RationalFieldDML (R.toRapid hgt) :=
  ⟨fun h _ _ e P hP horb Y hY => h _ e P hP horb Y hY,
   fun h _ _ e P hP horb Y hY => h _ e P hP horb Y hY⟩

theorem rationalSchemeDML_iff_rapid (R : DominantRationalSurfaceMap π) (hgt : (coverDegree R.q : ℝ) < R.lam) :
    RationalSchemeDML R ↔ DML.RapidDML.RationalSchemeDML (R.toRapid hgt) :=
  ⟨fun h o Y hY => h ⟨o.x₀, ⟨o.pts.pts, o.pts.start, o.pts.inDom, o.pts.step⟩, o.P, o.hP, o.hP_eq, o.horb⟩ Y hY,
   fun h o Y hY => h ⟨o.x₀, ⟨o.pts.pts, o.pts.start, o.pts.inDom, o.pts.step⟩, o.P, o.hP, o.hP_eq, o.horb⟩ Y hY⟩

theorem rationalFieldDML_iff_expanding (R : DominantRationalSurfaceMap π) (hlt : R.lam < (coverDegree R.q : ℝ)) :
    RationalFieldDML R ↔ DML.ExpandingRational.RationalFieldDML (R.toExpanding hlt) :=
  ⟨fun h _ _ e P hP horb Y hY => h _ e P hP horb Y hY,
   fun h _ _ e P hP horb Y hY => h _ e P hP horb Y hY⟩

theorem stepByStepSchemeDML_iff_expanding (R : DominantRationalSurfaceMap π) (hlt : R.lam < (coverDegree R.q : ℝ)) :
    StepByStepSchemeDML R ↔ DML.ExpandingRational.RationalSchemeDML (R.toExpanding hlt) :=
  ⟨fun h x₀ pts Y hY => h x₀ ⟨pts.pts, pts.start, pts.inDom, pts.step⟩ Y hY,
   fun h x₀ pts Y hY => h x₀ ⟨pts.pts, pts.start, pts.inDom, pts.step⟩ Y hY⟩

theorem rationalFieldDML_iff_equalDegree (R : DominantRationalSurfaceMap π)
    (heq : R.lam = (coverDegree R.q : ℝ)) (hdeg : 1 < coverDegree R.q) :
    RationalFieldDML R ↔ DML.EqualDegree.RationalFieldDML (R.toEqualDegree heq hdeg) :=
  ⟨fun h _ _ e P hP horb Y hY => h _ e P hP horb Y hY,
   fun h _ _ e P hP horb Y hY => h _ e P hP horb Y hY⟩

theorem rationalSchemeDML_iff_equalDegree (R : DominantRationalSurfaceMap π)
    (heq : R.lam = (coverDegree R.q : ℝ)) (hdeg : 1 < coverDegree R.q) :
    RationalSchemeDML R ↔ DML.EqualDegree.RationalSchemeDML (R.toEqualDegree heq hdeg) :=
  ⟨fun h o Y hY => h ⟨o.x₀, ⟨o.pts.pts, o.pts.start, o.pts.inDom, o.pts.step⟩, o.P, o.hP, o.hP_eq, o.horb⟩ Y hY,
   fun h o Y hY => h ⟨o.x₀, ⟨o.pts.pts, o.pts.start, o.pts.inDom, o.pts.step⟩, o.P, o.hP, o.hP_eq, o.horb⟩ Y hY⟩

end CrossModuleConversions

/-! ## Part 3: 4-Way Case Split & Real-Arithmetic Exhaustion (`Theorem13Case`) -/

section CaseSplitAndExhaustion

/-- Bounded-or-quadratic degree growth condition in **Theorem 1.3(4)** (`δ = 1, λ = 1`,
Diller–Favre / `SkewLinearDML` dichotomy, `main.tex` line 142): either `degSeq` is bounded above,
or eventually bounded below by `c * n^2` for some `c > 0` (excluding the linear-growth gap
`d_n ≍ n`). -/
def IsBoundedOrQuadraticGrowth (degSeq : ℕ → ℤ) : Prop :=
  (∃ C : ℤ, ∀ n : ℕ, degSeq n ≤ C) ∨
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ 2 ≤ (degSeq n : ℝ))

/-- Any sequence with linear growth (`c₁ * n ≤ degSeq n ≤ c₂ * n` eventually, `c₁ > 0`) fails
`IsBoundedOrQuadraticGrowth` — explicitly isolating the linear-growth gap excluded from Case (4). -/
theorem linear_growth_not_isBoundedOrQuadraticGrowth {degSeq : ℕ → ℤ}
    (hlin : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ≤ (degSeq n : ℝ) ∧ (degSeq n : ℝ) ≤ c₂ * (n : ℝ)) :
    ¬ IsBoundedOrQuadraticGrowth degSeq := by
  obtain ⟨c₁, c₂, hc₁, hbounds⟩ := hlin
  rintro (⟨C, hC⟩ | ⟨c, hc, hquad⟩)
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hbounds.and (Filter.eventually_ge_atTop 1))
    obtain ⟨M, hM⟩ := exists_nat_gt ((|C| : ℝ) / c₁)
    let n : ℕ := max N M
    have hn1 : N ≤ n := le_max_left _ _
    have hnM : M ≤ n := le_max_right _ _
    have hn_ge1 : 1 ≤ n := (hN n hn1).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hC_lt : (C : ℝ) < c₁ * (n : ℝ) := by
      have h1 : (C : ℝ) ≤ (|C| : ℝ) := le_abs_self _
      have hM' : (|C| : ℝ) / c₁ < (n : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hnM)
      have h2 : (|C| : ℝ) < c₁ * (n : ℝ) := by linarith [(div_lt_iff₀ hc₁).mp hM']
      linarith
    have hle : c₁ * (n : ℝ) ≤ (C : ℝ) := by
      have hb := (hN n hn1).1.1
      have hcn := hC n
      exact hb.trans (by exact_mod_cast hcn)
    linarith
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hbounds.and (hquad.and (Filter.eventually_ge_atTop 1)))
    obtain ⟨M, hM⟩ := exists_nat_gt (c₂ / c)
    let n : ℕ := max N M
    have hnN : N ≤ n := le_max_left _ _
    have hnM : M ≤ n := le_max_right _ _
    have hn_ge1 : 1 ≤ n := (hN n hnN).2.2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlo : c * (n : ℝ) ^ 2 ≤ (degSeq n : ℝ) := (hN n hnN).2.1
    have hhi : (degSeq n : ℝ) ≤ c₂ * (n : ℝ) := (hN n hnN).1.2
    have hn_gt : c₂ / c < (n : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hnM)
    have hc2_lt : c₂ < c * (n : ℝ) := by linarith [(div_lt_iff₀ hc).mp hn_gt]
    nlinarith

/-- Exhaustive 4-way partition of **Theorem 1.3 (`\label{th:rat}`)** by `(degSeq, δ, lam)`,
requiring bounded-or-quadratic degree growth in Case (4) (`δ = 1, λ = 1`). -/
inductive Theorem13Case (degSeq : ℕ → ℤ) (δ : ℕ) (lam : ℝ) : Prop where
  | lam_gt_delta (h : (δ : ℝ) < lam) : Theorem13Case degSeq δ lam
  | lam_lt_delta (h : lam < (δ : ℝ)) : Theorem13Case degSeq δ lam
  | lam_eq_delta_gt_one (heq : lam = (δ : ℝ)) (hdeg : 1 < δ) : Theorem13Case degSeq δ lam
  | birat_bounded_or_quadratic (hδ : δ = 1) (hlam : lam = 1)
      (hgrowth : IsBoundedOrQuadraticGrowth degSeq) : Theorem13Case degSeq δ lam

/-- **Pure real-arithmetic / order exhaustion (`theorem_1_3_case_exhaustion`)**:
every `(degSeq, δ, lam)` with `1 ≤ δ` and `1 ≤ lam` either falls into one of the four cases of
`Theorem13Case degSeq δ lam` (with bounded-or-quadratic growth in Case 4), or sits in the
explicitly excluded birational linear-growth gap `δ = 1 ∧ lam = 1 ∧ ¬ IsBoundedOrQuadraticGrowth degSeq`. -/
theorem theorem_1_3_case_exhaustion {degSeq : ℕ → ℤ} {δ : ℕ} {lam : ℝ}
    (hδ : 1 ≤ δ) (hlam : 1 ≤ lam) :
    Theorem13Case degSeq δ lam ∨
      (δ = 1 ∧ lam = 1 ∧ ¬ IsBoundedOrQuadraticGrowth degSeq) := by
  rcases lt_or_eq_of_le hδ with hgt1 | rfl
  · rcases lt_trichotomy lam (δ : ℝ) with hlt | heq | hgt
    · exact Or.inl (.lam_lt_delta hlt)
    · exact Or.inl (.lam_eq_delta_gt_one heq hgt1)
    · exact Or.inl (.lam_gt_delta hgt)
  · rcases lt_or_eq_of_le hlam with hgt | rfl
    · exact Or.inl (.lam_gt_delta (by exact_mod_cast hgt))
    · by_cases hg : IsBoundedOrQuadraticGrowth degSeq
      · exact Or.inl (.birat_bounded_or_quadratic rfl rfl hg)
      · exact Or.inr ⟨rfl, rfl, hg⟩

theorem theorem_1_3_case_exhaustion_of_map
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) (hdegSeq : ∀ n : ℕ, 1 ≤ R.degSeq n) :
    Theorem13Case R.degSeq (coverDegree R.q) R.lam ∨
      (coverDegree R.q = 1 ∧ R.lam = 1 ∧ ¬ IsBoundedOrQuadraticGrowth R.degSeq) :=
  theorem_1_3_case_exhaustion (one_le_coverDegree R) (one_le_lam_of_degSeq_pos R hdegSeq)

/-- **Endomorphism 3-way trichotomy**: every dominant endomorphism with `1 < δ` falls into Cases (1)–(3). -/
theorem endomorphism_deg_gt_one_case_split {δ : ℕ} {lam : ℝ} (hdeg : 1 < δ) :
    (δ : ℝ) < lam ∨ lam < (δ : ℝ) ∨ (lam = (δ : ℝ) ∧ 1 < δ) := by
  rcases lt_trichotomy lam (δ : ℝ) with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · exact Or.inr (Or.inr ⟨heq, hdeg⟩)
  · exact Or.inl hgt

end CaseSplitAndExhaustion

/-! ## Part 4: Case (4) Smooth Projective Birational Model Realization (`SkewLinearDML`) -/

section BiratCase4Bridge

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
variable {π : X ⟶ Sp K} [IsProjective π] [Smooth π]

/-- Smooth projective birational model realization for **Theorem 1.3(4)** (`δ = 1, λ = 1`). -/
structure BiratProjectiveModelRealization (R : DominantRationalSurfaceMap π) where
  Y : Scheme.{0}
  [integralY : AlgebraicGeometry.IsIntegral Y]
  πY : Y ⟶ Sp K
  [projectiveY : IsProjective πY]
  dimY : topologicalKrullDim Y ≤ 2
  g : Y ⟶ Y
  hg_over : g ≫ πY = πY
  hg_birat : Birat g
  proj : Y ⟶ X
  proj_over : proj ≫ π = πY
  lift_orbit : ∀ (L : Type) [Field L] (e : Sp L ⟶ Sp K)
    (P : ℕ → (Sp L ⟶ X)),
    (∀ n, P n ≫ π = e) → IsBaseChangeOrbit R.fDom e P →
    ∃ Q₀ : Sp L ⟶ Y, Q₀ ≫ πY = e ∧ ∀ n, (Q₀ ≫ morphismIterate g n) ≫ proj = P n

attribute [instance] BiratProjectiveModelRealization.integralY
  BiratProjectiveModelRealization.projectiveY

/-- Every `BiratProjectiveModelRealization R` yields `RationalFieldDML R` unconditionally via
`DML.Skew.bounded_or_quadratic_projective_model_dml`. -/
theorem rationalFieldDML_of_biratProjectiveModel {R : DominantRationalSurfaceMap π}
    (M : BiratProjectiveModelRealization R) : RationalFieldDML R := by
  have hg_dml : FieldDML M.πY M.g M.hg_over :=
    DML.Skew.bounded_or_quadratic_projective_model_dml M.πY M.dimY M.g M.hg_over M.hg_birat
  intro L _ e P hP horb Y hY
  obtain ⟨Q₀, hQ₀_over, hQ₀_lift⟩ := M.lift_orbit L e P hP horb
  have hQe : Q₀ ≫ M.πY = e := hQ₀_over; subst hQe
  let projL : (pullback M.πY (Q₀ ≫ M.πY) : Scheme.{0}) ⟶ (pullback π (Q₀ ≫ M.πY) : Scheme.{0}) :=
    pullback.lift (pullback.fst M.πY (Q₀ ≫ M.πY) ≫ M.proj) (pullback.snd M.πY (Q₀ ≫ M.πY))
      (by rw [Category.assoc, M.proj_over, pullback.condition])
  let zL : Sp L := Classical.ofNonempty
  obtain ⟨p, hp, hper⟩ := hg_dml L Q₀ zL (projL ⁻¹' Y) (hY.preimage projL.continuous)
  refine ⟨p, hp, ?_⟩
  have hproj_fst : projL ≫ pullback.fst π (Q₀ ≫ M.πY) = pullback.fst M.πY (Q₀ ≫ M.πY) ≫ M.proj :=
    pullback.lift_fst _ _ _
  have hproj_snd : projL ≫ pullback.snd π (Q₀ ≫ M.πY) = pullback.snd M.πY (Q₀ ≫ M.πY) :=
    pullback.lift_snd _ _ _
  have hpt : ∀ n : ℕ, stepPoint π (Q₀ ≫ M.πY) (P n) (hP n) =
      Extension.iteratePoint M.πY M.g M.hg_over Q₀ n ≫ projL := fun n => by
    apply pullback.hom_ext
    · rw [stepPoint, Category.assoc, pullback.lift_fst, hproj_fst, ← Category.assoc]
      have hiter : Extension.iteratePoint M.πY M.g M.hg_over Q₀ n ≫ pullback.fst M.πY (Q₀ ≫ M.πY) =
          Q₀ ≫ morphismIterate M.g n := pullback.lift_fst _ _ _
      rw [hiter, hQ₀_lift n]
    · rw [stepPoint, Category.assoc, pullback.lift_snd, hproj_snd]
      exact (pullback.lift_snd _ _ _).symm
  have heq : ∀ n : ℕ, (stepPoint π (Q₀ ≫ M.πY) (P n) (hP n) zL ∈ Y ↔
      Extension.iteratePoint M.πY M.g M.hg_over Q₀ n zL ∈ projL ⁻¹' Y) := fun n => by
    rw [hpt n, Scheme.Hom.comp_apply, Set.mem_preimage]
  filter_upwards [hper] with n hn
  exact (heq (n + p)).trans (hn.trans (heq n).symm)

def BiratCase4BridgeProperty (R : DominantRationalSurfaceMap π) : Prop :=
  Nonempty (BiratProjectiveModelRealization R)

end BiratCase4Bridge

/-! ## Part 5: Unified Bridge Bundle `Theorem13Bridges` & Master Theorem 1.3 Dispatchers -/

section UnifiedTheorem13

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
variable {π : X ⟶ Sp K} [IsProjective π] [Smooth π]

/-- Unified geometric bridge package collecting the bridge properties for all four cases of Theorem 1.3. -/
structure Theorem13Bridges : Prop where
  rapid : ∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (R : DominantRationalSurfaceMap π)
    (hgt : (coverDegree R.q : ℝ) < R.lam), DML.RapidDML.RapidBridgeProperty (R.toRapid hgt)
  expanding : DML.ExpandingRational.ExpandingRationalBridgeProperty
  equalDegree : ∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (R : DominantRationalSurfaceMap π)
    (heq : R.lam = (coverDegree R.q : ℝ)) (hdeg : 1 < coverDegree R.q),
    DML.EqualDegree.EqualDegreeBridgeProperty (R.toEqualDegree heq hdeg)
  biratCase4 : ∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (R : DominantRationalSurfaceMap π)
    (_hδ : coverDegree R.q = 1) (_hlam : R.lam = 1)
    (_hgrowth : IsBoundedOrQuadraticGrowth R.degSeq), BiratCase4BridgeProperty R

/-- Sharpened bridge bundle accepting `ExpandingBridgeClose.SharpExpandingRationalBridgeProperty`. -/
structure SharpTheorem13Bridges : Prop where
  rapid : ∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (R : DominantRationalSurfaceMap π)
    (hgt : (coverDegree R.q : ℝ) < R.lam), DML.RapidDML.RapidBridgeProperty (R.toRapid hgt)
  expandingSharp : DML.ExpandingBridgeClose.SharpExpandingRationalBridgeProperty
  equalDegree : ∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (R : DominantRationalSurfaceMap π)
    (heq : R.lam = (coverDegree R.q : ℝ)) (hdeg : 1 < coverDegree R.q),
    DML.EqualDegree.EqualDegreeBridgeProperty (R.toEqualDegree heq hdeg)
  biratCase4 : ∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (R : DominantRationalSurfaceMap π)
    (_hδ : coverDegree R.q = 1) (_hlam : R.lam = 1)
    (_hgrowth : IsBoundedOrQuadraticGrowth R.degSeq), BiratCase4BridgeProperty R

theorem SharpTheorem13Bridges.toBridges (B : SharpTheorem13Bridges) : Theorem13Bridges where
  rapid := B.rapid
  expanding := DML.ExpandingBridgeClose.expandingBridgeProperty_of_sharp B.expandingSharp
  equalDegree := B.equalDegree
  biratCase4 := B.biratCase4

variable [AlgebraicGeometry.IsIntegral X]

/-- **Theorem 1.3 (`\label{th:rat}`) — Unified Rational Field DML (all 4 cases)**. -/
theorem theorem_1_3_rational_field_dml (B : Theorem13Bridges)
    (R : DominantRationalSurfaceMap π) (hcase : Theorem13Case R.degSeq (coverDegree R.q) R.lam) :
    RationalFieldDML R := by
  rcases hcase with hgt | hlt | ⟨heq, hdeg⟩ | ⟨hδ, hlam, hgrowth⟩
  · exact (rationalFieldDML_iff_rapid R hgt).mpr
      (DML.RapidDML.rapid_rational_field_dml (R.toRapid hgt) (B.rapid π R hgt))
  · exact (rationalFieldDML_iff_expanding R hlt).mpr
      (DML.ExpandingRational.expanding_rational_field_dml B.expanding π R.dim (R.toExpanding hlt))
  · exact (rationalFieldDML_iff_equalDegree R heq hdeg).mpr
      (DML.EqualDegree.equal_degree_rational_field_dml (R.toEqualDegree heq hdeg) (B.equalDegree π R heq hdeg))
  · obtain ⟨M⟩ := B.biratCase4 π R hδ hlam hgrowth; exact rationalFieldDML_of_biratProjectiveModel M

/-- **Theorem 1.3 (`\label{th:rat}`) — Unified Rational Scheme DML (all 4 cases)**. -/
theorem theorem_1_3_rational_scheme_dml (B : Theorem13Bridges)
    (R : DominantRationalSurfaceMap π) (hcase : Theorem13Case R.degSeq (coverDegree R.q) R.lam) :
    RationalSchemeDML R :=
  (theorem_1_3_rational_field_dml B R hcase).to_schemeDML

theorem theorem_1_3_rational_field_dml_of_case_exhaustion (B : Theorem13Bridges)
    (R : DominantRationalSurfaceMap π) (hdegSeq : ∀ n : ℕ, 1 ≤ R.degSeq n)
    (hno_linear : ¬ (coverDegree R.q = 1 ∧ R.lam = 1 ∧ ¬ IsBoundedOrQuadraticGrowth R.degSeq)) :
    RationalFieldDML R := by
  rcases theorem_1_3_case_exhaustion_of_map R hdegSeq with hcase | hlin
  · exact theorem_1_3_rational_field_dml B R hcase
  · exact False.elim (hno_linear hlin)

theorem theorem_1_3_rational_scheme_dml_of_case_exhaustion (B : Theorem13Bridges)
    (R : DominantRationalSurfaceMap π) (hdegSeq : ∀ n : ℕ, 1 ≤ R.degSeq n)
    (hno_linear : ¬ (coverDegree R.q = 1 ∧ R.lam = 1 ∧ ¬ IsBoundedOrQuadraticGrowth R.degSeq)) :
    RationalSchemeDML R :=
  (theorem_1_3_rational_field_dml_of_case_exhaustion B R hdegSeq hno_linear).to_schemeDML

theorem theorem_1_3_rational_field_dml_of_sharpBridge (B : SharpTheorem13Bridges)
    (R : DominantRationalSurfaceMap π) (hcase : Theorem13Case R.degSeq (coverDegree R.q) R.lam) :
    RationalFieldDML R :=
  theorem_1_3_rational_field_dml B.toBridges R hcase

theorem theorem_1_3_rational_scheme_dml_of_sharpBridge (B : SharpTheorem13Bridges)
    (R : DominantRationalSurfaceMap π) (hcase : Theorem13Case R.degSeq (coverDegree R.q) R.lam) :
    RationalSchemeDML R :=
  theorem_1_3_rational_scheme_dml B.toBridges R hcase

/-- **Theorem 1.3 — Endomorphism Specialization (`FieldDML` & `SchemeDML`)** across all 4 cases. -/
theorem theorem_1_3_endomorphism_field_dml (B : Theorem13Bridges) (π : X ⟶ Sp K)
    [IsProjective π] [Smooth π] [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π) (hf_proj : IsProjective f) {H : X.Line}
    (hH : H.IsAmple) {lam : ℝ} (hlam : EndoDynDegTendsto π dim f hf H lam)
    (hcase : Theorem13Case
      (DominantRationalSurfaceMap.ofEndomorphism π dim f hf hf_proj hH hlam).degSeq
      (coverDegree f) lam) : FieldDML π f hf :=
  RationalFieldDML.to_endomorphism_fieldDML π dim f hf hf_proj hH hlam
    (theorem_1_3_rational_field_dml B
      (DominantRationalSurfaceMap.ofEndomorphism π dim f hf hf_proj hH hlam) hcase)

theorem theorem_1_3_endomorphism_scheme_dml (B : Theorem13Bridges) (π : X ⟶ Sp K)
    [IsProjective π] [Smooth π] [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π) (hf_proj : IsProjective f) {H : X.Line}
    (hH : H.IsAmple) {lam : ℝ} (hlam : EndoDynDegTendsto π dim f hf H lam)
    (hcase : Theorem13Case
      (DominantRationalSurfaceMap.ofEndomorphism π dim f hf hf_proj hH hlam).degSeq
      (coverDegree f) lam) : SchemeDML f :=
  FieldDML.to_scheme π f hf (theorem_1_3_endomorphism_field_dml B π dim f hf hf_proj hH hlam hcase)

/-- **Theorem 1.3 — Endomorphism `δ > 1` 3-way dispatcher (`FieldDML` & `SchemeDML`)**. -/
theorem theorem_1_3_endomorphism_deg_gt_one_field_dml (B : Theorem13Bridges) (π : X ⟶ Sp K)
    [IsProjective π] [Smooth π] [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π) (hf_proj : IsProjective f) {H : X.Line}
    (hH : H.IsAmple) {lam : ℝ} (hlam : EndoDynDegTendsto π dim f hf H lam)
    (hdeg : 1 < coverDegree f) : FieldDML π f hf := by
  rcases endomorphism_deg_gt_one_case_split (lam := lam) hdeg with hgt | hlt | ⟨heq, hdeg'⟩
  · exact theorem_1_3_endomorphism_field_dml B π dim f hf hf_proj hH hlam (.lam_gt_delta hgt)
  · exact theorem_1_3_endomorphism_field_dml B π dim f hf hf_proj hH hlam (.lam_lt_delta hlt)
  · exact theorem_1_3_endomorphism_field_dml B π dim f hf hf_proj hH hlam (.lam_eq_delta_gt_one heq hdeg')

theorem theorem_1_3_endomorphism_deg_gt_one_scheme_dml (B : Theorem13Bridges) (π : X ⟶ Sp K)
    [IsProjective π] [Smooth π] [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π) (hf_proj : IsProjective f) {H : X.Line}
    (hH : H.IsAmple) {lam : ℝ} (hlam : EndoDynDegTendsto π dim f hf H lam)
    (hdeg : 1 < coverDegree f) : SchemeDML f :=
  FieldDML.to_scheme π f hf
    (theorem_1_3_endomorphism_deg_gt_one_field_dml B π dim f hf hf_proj hH hlam hdeg)

theorem theorem_1_3_endomorphism_field_dml_of_sharpBridge (B : SharpTheorem13Bridges) (π : X ⟶ Sp K)
    [IsProjective π] [Smooth π] [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π) (hf_proj : IsProjective f) {H : X.Line}
    (hH : H.IsAmple) {lam : ℝ} (hlam : EndoDynDegTendsto π dim f hf H lam)
    (hcase : Theorem13Case
      (DominantRationalSurfaceMap.ofEndomorphism π dim f hf hf_proj hH hlam).degSeq
      (coverDegree f) lam) : FieldDML π f hf :=
  theorem_1_3_endomorphism_field_dml B.toBridges π dim f hf hf_proj hH hlam hcase

theorem theorem_1_3_endomorphism_scheme_dml_of_sharpBridge (B : SharpTheorem13Bridges) (π : X ⟶ Sp K)
    [IsProjective π] [Smooth π] [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π) (hf_proj : IsProjective f) {H : X.Line}
    (hH : H.IsAmple) {lam : ℝ} (hlam : EndoDynDegTendsto π dim f hf H lam)
    (hcase : Theorem13Case
      (DominantRationalSurfaceMap.ofEndomorphism π dim f hf hf_proj hH hlam).degSeq
      (coverDegree f) lam) : SchemeDML f :=
  theorem_1_3_endomorphism_scheme_dml B.toBridges π dim f hf hf_proj hH hlam hcase

omit [AlgebraicGeometry.IsIntegral X] in
theorem theorem_1_3_birat_endomorphism_unconditional_field_dml (π : X ⟶ Sp K) [IsProjective π]
    (hd : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f) :
    FieldDML π f hf :=
  DML.Skew.bounded_or_quadratic_projective_model_dml π hd f hf hb

omit [AlgebraicGeometry.IsIntegral X] in
theorem theorem_1_3_birat_endomorphism_unconditional_scheme_dml (π : X ⟶ Sp K) [IsProjective π]
    (hd : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f) : SchemeDML f :=
  FieldDML.to_scheme π f hf (theorem_1_3_birat_endomorphism_unconditional_field_dml π hd f hf hb)

end UnifiedTheorem13

/-! ## Part 6: Unconditional Boundary Cases (`dim ≤ 1`, Non-Dominant, Non-Dense, PCF) -/

section UnconditionalBoundary

theorem theorem_1_3_unconditional_curve_scheme_dml {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    (hdim : topologicalKrullDim X ≤ 1) (f : X ⟶ X) : SchemeDML f :=
  DML.RapidDML.rapid_unconditional_curve_scheme_dml hdim f

theorem theorem_1_3_unconditional_curve_field_dml {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X ≤ 1)
    (f : X ⟶ X) (hf : f ≫ π = π) : FieldDML π f hf :=
  DML.RapidDML.rapid_unconditional_curve_field_dml π hdim f hf

theorem theorem_1_3_unconditional_nondominant_scheme_dml {X : Scheme.{0}}
    [AlgebraicGeometry.IsNoetherian X] [IrreducibleSpace X]
    (hdim : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hnd : ¬ IsDominant f) : SchemeDML f :=
  DML.RapidDML.rapid_unconditional_nondominant_scheme_dml hdim f hnd

theorem theorem_1_3_unconditional_nondominant_field_dml {K : Type} [Field K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsQuasiProjective π]
    (hdim : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π) (hnd : ¬ IsDominant f) :
    FieldDML π f hf :=
  DML.RapidDML.rapid_unconditional_nondominant_field_dml π hdim f hf hnd

theorem theorem_1_3_unconditional_nondense_visits {X : Scheme.{0}}
    [AlgebraicGeometry.IsNoetherian X] [IrreducibleSpace X] (hdim : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) (x : X) (hnd : DML.hull (⇑f) x ≠ Set.univ) (Y : Set X) (hY : IsClosed Y) :
    DML.Visits (⇑f) x Y :=
  DML.RapidDML.rapid_unconditional_nondense_visits hdim f x hnd Y hY

theorem theorem_1_3_unconditional_pcf_field_dml {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π) (hpcf : IsPCF f) :
    FieldDML π f hf :=
  DML.PCF.pcf_surface_fieldDML π dim f hf hpcf

theorem theorem_1_3_unconditional_pcf_scheme_dml {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π) (hpcf : IsPCF f) :
    SchemeDML f :=
  FieldDML.to_scheme π f hf (theorem_1_3_unconditional_pcf_field_dml π dim f hf hpcf)

theorem theorem_1_3_unconditional_geom_pcf_field_dml {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π) (hpcf : IsGeomPCF π f hf) :
    FieldDML π f hf :=
  DML.PCF.geom_pcf_surface_fieldDML π dim f hf hpcf

theorem theorem_1_3_unconditional_geom_pcf_scheme_dml {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π) (hpcf : IsGeomPCF π f hf) :
    SchemeDML f :=
  FieldDML.to_scheme π f hf (theorem_1_3_unconditional_geom_pcf_field_dml π dim f hf hpcf)

theorem theorem_1_3_unconditional_polarized_pcf_summary {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ))) :
    (IsPCF f ↔ IsGeomPCF π f hf) ∧ (IsPCF f → FieldDML π f hf) ∧
    (IsGeomPCF π f hf → FieldDML π f hf) ∧ (IsPCF f → Confined X f) ∧
    (IsPCF f → SchemeDML f) ∧ (IsGeomPCF π f hf → SchemeDML f) :=
  DML.PCF.pcf_polarized_surface_theorem π dim f hf hH hd hpol

end UnconditionalBoundary

/-! ## Part 7: Complete Master Summary (`theorem_1_3_all_cases_summary`) -/

section MasterSummary

/-- **Theorem 1.3 (`\label{th:rat}`) — Complete Master Summary**:
collects all 4 bridge-bundled cases + all unconditional boundary regimes under `B : Theorem13Bridges`. -/
theorem theorem_1_3_all_cases_summary (B : Theorem13Bridges) :
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (R : DominantRationalSurfaceMap π),
      (∀ n : ℕ, 1 ≤ R.degSeq n) →
      ¬ (coverDegree R.q = 1 ∧ R.lam = 1 ∧ ¬ IsBoundedOrQuadraticGrowth R.degSeq) →
      RationalFieldDML R ∧ RationalSchemeDML R) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
      (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
      (_hf_proj : IsProjective f) {H : X.Line} (_hH : H.IsAmple) {lam : ℝ}
      (_hlam : EndoDynDegTendsto π dim f hf H lam) (_hdeg : 1 < coverDegree f),
      FieldDML π f hf ∧ SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (R : DominantRationalSurfaceMap π),
      coverDegree R.q = 1 → 1 < R.lam → RationalFieldDML R ∧ RationalSchemeDML R) ∧
    (∀ {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] (f : X ⟶ X),
      topologicalKrullDim X ≤ 1 → SchemeDML f) ∧
    (∀ {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K) [IsQuasiProjective π] (f : X ⟶ X)
      (hf : f ≫ π = π), topologicalKrullDim X ≤ 1 → FieldDML π f hf) ∧
    (∀ {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] [IrreducibleSpace X] (f : X ⟶ X),
      topologicalKrullDim X ≤ 2 → ¬ IsDominant f → SchemeDML f) ∧
    (∀ {K : Type} [Field K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsQuasiProjective π] (f : X ⟶ X) (hf : f ≫ π = π),
      topologicalKrullDim X ≤ 2 → ¬ IsDominant f → FieldDML π f hf) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π] (f : X ⟶ X)
      (hf : f ≫ π = π), topologicalKrullDim X = 2 → (IsPCF f ∨ IsGeomPCF π f hf) →
        FieldDML π f hf ∧ SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsProjective π] (f : X ⟶ X) (hf : f ≫ π = π),
      topologicalKrullDim X ≤ 2 → Birat f → FieldDML π f hf ∧ SchemeDML f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ X _ π _ _ R hdegSeq hno_lin
    exact ⟨theorem_1_3_rational_field_dml_of_case_exhaustion B R hdegSeq hno_lin,
      theorem_1_3_rational_scheme_dml_of_case_exhaustion B R hdegSeq hno_lin⟩
  · intro K _ _ X _ π _ _ _ dim f _ hf hf_proj H hH lam hlam hdeg
    exact ⟨theorem_1_3_endomorphism_deg_gt_one_field_dml B π dim f hf hf_proj hH hlam hdeg,
      theorem_1_3_endomorphism_deg_gt_one_scheme_dml B π dim f hf hf_proj hH hlam hdeg⟩
  · intro K _ _ X _ π _ _ R hbirat hlam1
    have hcase : Theorem13Case R.degSeq (coverDegree R.q) R.lam :=
      .lam_gt_delta (by rw [hbirat]; norm_cast)
    exact ⟨theorem_1_3_rational_field_dml B R hcase, theorem_1_3_rational_scheme_dml B R hcase⟩
  · intro X _ f hdim; exact theorem_1_3_unconditional_curve_scheme_dml hdim f
  · intro K _ X π _ f hf hdim; exact theorem_1_3_unconditional_curve_field_dml π hdim f hf
  · intro X _ _ f hdim hnd; exact theorem_1_3_unconditional_nondominant_scheme_dml hdim f hnd
  · intro K _ X _ π _ f hf hdim hnd; exact theorem_1_3_unconditional_nondominant_field_dml π hdim f hf hnd
  · intro K _ _ X π _ _ _ f hf dim hpcf
    rcases hpcf with hpcf | hgeom
    · exact ⟨theorem_1_3_unconditional_pcf_field_dml π dim f hf hpcf,
        theorem_1_3_unconditional_pcf_scheme_dml π dim f hf hpcf⟩
    · exact ⟨theorem_1_3_unconditional_geom_pcf_field_dml π dim f hf hgeom,
        theorem_1_3_unconditional_geom_pcf_scheme_dml π dim f hf hgeom⟩
  · intro K _ _ X _ π _ f hf hd hb
    exact ⟨theorem_1_3_birat_endomorphism_unconditional_field_dml π hd f hf hb,
      theorem_1_3_birat_endomorphism_unconditional_scheme_dml π hd f hf hb⟩

end MasterSummary

end DML.RationalSurface
