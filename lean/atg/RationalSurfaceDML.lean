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

/-- Canonical dominant rational self-map of a smooth projective integral surface `π : X ⟶ Sp K`
over a char-0 field `K`, independent of the ordering between `lam` and `coverDegree q`. -/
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
  H : X'.Line
  ample_H : H.IsAmple
  degSeq : ℕ → ℤ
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

def stepPoint {L : Type} [Field L] (π : X ⟶ Sp K) (e : Sp L ⟶ Sp K) (P : Sp L ⟶ X) (hP : P ≫ π = e) :
    Sp L ⟶ (pullback π e : Scheme.{0}) :=
  pullback.lift (f := π) (g := e) P (𝟙 (Sp L)) (by rw [Category.id_comp]; exact hP)

def RationalSchemeDML (R : DominantRationalSurfaceMap π) : Prop :=
  ∀ (orb : RationalSchemeOrbit R) (Y : Set X), IsClosed Y → DML.PeriodicTail (fun n => orb.pts.pts n ∈ Y)

def StepByStepSchemeDML (R : DominantRationalSurfaceMap π) : Prop :=
  ∀ (x₀ : X) (pts : StepByStepOrbit R x₀) (Y : Set X), IsClosed Y → DML.PeriodicTail (fun n => pts.pts n ∈ Y)

def RationalFieldDML (R : DominantRationalSurfaceMap π) : Prop :=
  ∀ (L : Type) [Field L] (e : Sp L ⟶ Sp K) (x₀ : X) (pts : StepByStepOrbit R x₀)
    (P : ℕ → (Sp L ⟶ X)) (hP : ∀ n, P n ≫ π = e)
    (_hP_eq : ∀ n, (P n) (Classical.ofNonempty : Sp L) = pts.pts n)
    (Y : Set (pullback π e : Scheme.{0})), IsClosed Y →
      DML.PeriodicTail (fun n => stepPoint π e (P n) (hP n) (Classical.ofNonempty : Sp L) ∈ Y)

abbrev EndoDynDegTendsto (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π) (H : X.Line) (lam : ℝ) : Prop :=
  Tendsto (fun n : ℕ =>
      (iterateDegree (geomπ π) ((DML.RapidDML.rapid_geom_dim_eq π).trans dim)
        (DML.RapidDML.rapid_geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
    atTop (𝓝 lam)

omit [CharZero K] [AlgebraicGeometry.IsIntegral X] in
theorem RationalFieldDML.to_schemeDML {R : DominantRationalSurfaceMap π}
    (h : RationalFieldDML R) : RationalSchemeDML R := by
  intro orb Y hY
  let zK : Sp K := Classical.ofNonempty; let e : Sp K ⟶ Sp K := 𝟙 (Sp K)
  have hP' : ∀ n, orb.P n ≫ π = e := fun n => by dsimp only [e]; rw [orb.hP n]
  obtain ⟨p, hp, hper⟩ := h K e orb.x₀ orb.pts orb.P hP' orb.hP_eq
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

omit [CharZero K] [AlgebraicGeometry.IsIntegral X] in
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
  H := H; ample_H := hH; lam := lam; tendsto_lam := hlam
  degSeq := fun n => (iterateDegree (geomπ π) ((DML.RapidDML.rapid_geom_dim_eq π).trans dim)
    (DML.RapidDML.rapid_geomSelfMap π f hf) ((geomProj π).lineMap H) n : ℤ)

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
  let pts : StepByStepOrbit R (P₀ zL) :=
    { pts := fun n => (⇑f)^[n] (P₀ zL), start := rfl, inDom := fun _ => trivial
      step := fun n => by change f ((⊤ : X.Opens).ι ⟨(⇑f)^[n] (P₀ zL), _⟩) = (⇑f)^[n + 1] (P₀ zL); rw [Function.iterate_succ_apply']; rfl }
  let P : ℕ → (Sp L ⟶ X) := fun n => P₀ ≫ morphismIterate f n
  have hP : ∀ n, P n ≫ π = e := fun n => by dsimp only [P]; rw [Category.assoc, iterate_over f π hf]
  have hP_eq : ∀ n, P n zL = pts.pts n := fun n => (Scheme.Hom.comp_apply _ _ _).trans (iterate_apply f n (P₀ zL))
  have hres := h L e (P₀ zL) pts P hP hP_eq Y hY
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

def DominantRationalSurfaceMap.toRapid (R : DominantRationalSurfaceMap π)
    (hgt : (coverDegree R.q : ℝ) < R.lam) : DML.RapidDML.DominantRationalSurfaceMap π where
  dom := R.dom; dom_nonempty := R.dom_nonempty; fDom := R.fDom; fDom_over := R.fDom_over
  X' := R.X'; integral' := R.integral'; π' := R.π'; projective' := R.projective'
  smooth' := R.smooth'; geomIntegral' := R.geomIntegral'; dim := R.dim; dim' := R.dim'
  p := R.p; q := R.q; projective_p := R.projective_p; projective_q := R.projective_q
  birat_p := R.birat_p; dominant_q := R.dominant_q; p_over := R.p_over; q_over := R.q_over
  graph_compat := R.graph_compat; H := R.H; ample_H := R.ample_H
  degSeq := R.degSeq; lam := R.lam; tendsto_lam := R.tendsto_lam; hgt := hgt

def DominantRationalSurfaceMap.ofRapid (R : DML.RapidDML.DominantRationalSurfaceMap π) :
    DominantRationalSurfaceMap π where
  dom := R.dom; dom_nonempty := R.dom_nonempty; fDom := R.fDom; fDom_over := R.fDom_over
  X' := R.X'; integral' := R.integral'; π' := R.π'; projective' := R.projective'
  smooth' := R.smooth'; geomIntegral' := R.geomIntegral'; dim := R.dim; dim' := R.dim'
  p := R.p; q := R.q; projective_p := R.projective_p; projective_q := R.projective_q
  birat_p := R.birat_p; dominant_q := R.dominant_q; p_over := R.p_over; q_over := R.q_over
  graph_compat := R.graph_compat; H := R.H; ample_H := R.ample_H
  degSeq := R.degSeq; lam := R.lam; tendsto_lam := R.tendsto_lam

def DominantRationalSurfaceMap.toExpanding (R : DominantRationalSurfaceMap π)
    (hlt : R.lam < (coverDegree R.q : ℝ)) : DML.ExpandingRational.DominantRationalSurfaceMap π where
  dom := R.dom; dom_nonempty := R.dom_nonempty; fDom := R.fDom; fDom_over := R.fDom_over
  X' := R.X'; integral' := R.integral'; π' := R.π'; projective' := R.projective'
  smooth' := R.smooth'; geomIntegral' := R.geomIntegral'; dim' := R.dim'
  p := R.p; q := R.q; projective_p := R.projective_p; projective_q := R.projective_q
  birat_p := R.birat_p; dominant_q := R.dominant_q; p_over := R.p_over; q_over := R.q_over
  graph_compat := R.graph_compat; H := R.H; ample_H := R.ample_H
  degSeq := R.degSeq; lam := R.lam; tendsto_lam := R.tendsto_lam; hlt := hlt

def DominantRationalSurfaceMap.ofExpanding (R : DML.ExpandingRational.DominantRationalSurfaceMap π)
    (dim : topologicalKrullDim X = 2) : DominantRationalSurfaceMap π where
  dom := R.dom; dom_nonempty := R.dom_nonempty; fDom := R.fDom; fDom_over := R.fDom_over
  X' := R.X'; integral' := R.integral'; π' := R.π'; projective' := R.projective'
  smooth' := R.smooth'; geomIntegral' := R.geomIntegral'; dim := dim; dim' := R.dim'
  p := R.p; q := R.q; projective_p := R.projective_p; projective_q := R.projective_q
  birat_p := R.birat_p; dominant_q := R.dominant_q; p_over := R.p_over; q_over := R.q_over
  graph_compat := R.graph_compat; H := R.H; ample_H := R.ample_H
  degSeq := R.degSeq; lam := R.lam; tendsto_lam := R.tendsto_lam

def DominantRationalSurfaceMap.toEqualDegree (R : DominantRationalSurfaceMap π)
    (heq : R.lam = (coverDegree R.q : ℝ)) (hdeg : 1 < coverDegree R.q) :
    DML.EqualDegree.DominantRationalSurfaceMap π where
  dom := R.dom; dom_nonempty := R.dom_nonempty; fDom := R.fDom; fDom_over := R.fDom_over
  X' := R.X'; integral' := R.integral'; π' := R.π'; projective' := R.projective'
  smooth' := R.smooth'; geomIntegral' := R.geomIntegral'; dim' := R.dim'
  p := R.p; q := R.q; projective_p := R.projective_p; projective_q := R.projective_q
  birat_p := R.birat_p; dominant_q := R.dominant_q; p_over := R.p_over; q_over := R.q_over
  graph_compat := R.graph_compat; H := R.H; ample_H := R.ample_H
  degSeq := R.degSeq; lam := R.lam; tendsto_lam := R.tendsto_lam; heq := heq; hdeg := hdeg

def DominantRationalSurfaceMap.ofEqualDegree (R : DML.EqualDegree.DominantRationalSurfaceMap π)
    (dim : topologicalKrullDim X = 2) : DominantRationalSurfaceMap π where
  dom := R.dom; dom_nonempty := R.dom_nonempty; fDom := R.fDom; fDom_over := R.fDom_over
  X' := R.X'; integral' := R.integral'; π' := R.π'; projective' := R.projective'
  smooth' := R.smooth'; geomIntegral' := R.geomIntegral'; dim := dim; dim' := R.dim'
  p := R.p; q := R.q; projective_p := R.projective_p; projective_q := R.projective_q
  birat_p := R.birat_p; dominant_q := R.dominant_q; p_over := R.p_over; q_over := R.q_over
  graph_compat := R.graph_compat; H := R.H; ample_H := R.ample_H
  degSeq := R.degSeq; lam := R.lam; tendsto_lam := R.tendsto_lam

theorem rationalFieldDML_iff_rapid (R : DominantRationalSurfaceMap π) (hgt : (coverDegree R.q : ℝ) < R.lam) :
    RationalFieldDML R ↔ DML.RapidDML.RationalFieldDML (R.toRapid hgt) :=
  ⟨fun h _ _ e x₀ pts P hP hP_eq Y hY => h _ e x₀ ⟨pts.pts, pts.start, pts.inDom, pts.step⟩ P hP hP_eq Y hY,
   fun h _ _ e x₀ pts P hP hP_eq Y hY => h _ e x₀ ⟨pts.pts, pts.start, pts.inDom, pts.step⟩ P hP hP_eq Y hY⟩

theorem rationalSchemeDML_iff_rapid (R : DominantRationalSurfaceMap π) (hgt : (coverDegree R.q : ℝ) < R.lam) :
    RationalSchemeDML R ↔ DML.RapidDML.RationalSchemeDML (R.toRapid hgt) :=
  ⟨fun h o Y hY => h ⟨o.x₀, ⟨o.pts.pts, o.pts.start, o.pts.inDom, o.pts.step⟩, o.P, o.hP, o.hP_eq⟩ Y hY,
   fun h o Y hY => h ⟨o.x₀, ⟨o.pts.pts, o.pts.start, o.pts.inDom, o.pts.step⟩, o.P, o.hP, o.hP_eq⟩ Y hY⟩

theorem rationalFieldDML_iff_expanding (R : DominantRationalSurfaceMap π) (hlt : R.lam < (coverDegree R.q : ℝ)) :
    RationalFieldDML R ↔ DML.ExpandingRational.RationalFieldDML (R.toExpanding hlt) :=
  ⟨fun h _ _ e x₀ pts P hP hP_eq Y hY => h _ e x₀ ⟨pts.pts, pts.start, pts.inDom, pts.step⟩ P hP hP_eq Y hY,
   fun h _ _ e x₀ pts P hP hP_eq Y hY => h _ e x₀ ⟨pts.pts, pts.start, pts.inDom, pts.step⟩ P hP hP_eq Y hY⟩

theorem stepByStepSchemeDML_iff_expanding (R : DominantRationalSurfaceMap π) (hlt : R.lam < (coverDegree R.q : ℝ)) :
    StepByStepSchemeDML R ↔ DML.ExpandingRational.RationalSchemeDML (R.toExpanding hlt) :=
  ⟨fun h x₀ pts Y hY => h x₀ ⟨pts.pts, pts.start, pts.inDom, pts.step⟩ Y hY,
   fun h x₀ pts Y hY => h x₀ ⟨pts.pts, pts.start, pts.inDom, pts.step⟩ Y hY⟩

theorem rationalFieldDML_iff_equalDegree (R : DominantRationalSurfaceMap π)
    (heq : R.lam = (coverDegree R.q : ℝ)) (hdeg : 1 < coverDegree R.q) :
    RationalFieldDML R ↔ DML.EqualDegree.RationalFieldDML (R.toEqualDegree heq hdeg) :=
  ⟨fun h _ _ e x₀ pts P hP hP_eq Y hY => h _ e x₀ ⟨pts.pts, pts.start, pts.inDom, pts.step⟩ P hP hP_eq Y hY,
   fun h _ _ e x₀ pts P hP hP_eq Y hY => h _ e x₀ ⟨pts.pts, pts.start, pts.inDom, pts.step⟩ P hP hP_eq Y hY⟩

theorem rationalSchemeDML_iff_equalDegree (R : DominantRationalSurfaceMap π)
    (heq : R.lam = (coverDegree R.q : ℝ)) (hdeg : 1 < coverDegree R.q) :
    RationalSchemeDML R ↔ DML.EqualDegree.RationalSchemeDML (R.toEqualDegree heq hdeg) :=
  ⟨fun h o Y hY => h ⟨o.x₀, ⟨o.pts.pts, o.pts.start, o.pts.inDom, o.pts.step⟩, o.P, o.hP, o.hP_eq⟩ Y hY,
   fun h o Y hY => h ⟨o.x₀, ⟨o.pts.pts, o.pts.start, o.pts.inDom, o.pts.step⟩, o.P, o.hP, o.hP_eq⟩ Y hY⟩

end CrossModuleConversions

/-! ## Part 3: 4-Way Case Split & Real-Arithmetic Exhaustion (`Theorem13Case`) -/

section CaseSplitAndExhaustion

/-- Exhaustive 4-way partition of **Theorem 1.3 (`\label{th:rat}`)** by `(δ, lam)`. -/
inductive Theorem13Case (δ : ℕ) (lam : ℝ) : Prop where
  | lam_gt_delta (h : (δ : ℝ) < lam) : Theorem13Case δ lam
  | lam_lt_delta (h : lam < (δ : ℝ)) : Theorem13Case δ lam
  | lam_eq_delta_gt_one (heq : lam = (δ : ℝ)) (hdeg : 1 < δ) : Theorem13Case δ lam
  | birat_bounded_or_quadratic (hδ : δ = 1) (hlam : lam = 1) : Theorem13Case δ lam

/-- **Pure real-arithmetic / order trichotomy (`theorem_1_3_case_exhaustion`)**. -/
theorem theorem_1_3_case_exhaustion {δ : ℕ} {lam : ℝ} (hδ : 1 ≤ δ) (hlam : 1 ≤ lam) :
    Theorem13Case δ lam := by
  rcases lt_or_eq_of_le hδ with hgt1 | rfl
  · rcases lt_trichotomy lam (δ : ℝ) with hlt | heq | hgt
    · exact .lam_lt_delta hlt
    · exact .lam_eq_delta_gt_one heq hgt1
    · exact .lam_gt_delta hgt
  · rcases lt_or_eq_of_le hlam with hgt | rfl
    · exact .lam_gt_delta (by exact_mod_cast hgt)
    · exact .birat_bounded_or_quadratic rfl rfl

theorem theorem_1_3_case_exhaustion_of_map
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} [IsProjective π] [Smooth π]
    (R : DominantRationalSurfaceMap π) (hdegSeq : ∀ n : ℕ, 1 ≤ R.degSeq n) :
    Theorem13Case (coverDegree R.q) R.lam :=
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
  lift_orbit : ∀ (L : Type) [Field L] (e : Sp L ⟶ Sp K) (x₀ : X)
    (pts : StepByStepOrbit R x₀) (P : ℕ → (Sp L ⟶ X)),
    (∀ n, P n ≫ π = e) → (∀ n, P n (Classical.ofNonempty : Sp L) = pts.pts n) →
    ∃ Q₀ : Sp L ⟶ Y, Q₀ ≫ πY = e ∧ ∀ n, (Q₀ ≫ morphismIterate g n) ≫ proj = P n

attribute [instance] BiratProjectiveModelRealization.integralY
  BiratProjectiveModelRealization.projectiveY

omit [AlgebraicGeometry.IsIntegral X] in
/-- Every `BiratProjectiveModelRealization R` yields `RationalFieldDML R` unconditionally via
`DML.Skew.bounded_or_quadratic_projective_model_dml`. -/
theorem rationalFieldDML_of_biratProjectiveModel {R : DominantRationalSurfaceMap π}
    (M : BiratProjectiveModelRealization R) : RationalFieldDML R := by
  have hg_dml : FieldDML M.πY M.g M.hg_over :=
    DML.Skew.bounded_or_quadratic_projective_model_dml M.πY M.dimY M.g M.hg_over M.hg_birat
  intro L _ e x₀ pts P hP hP_eq Y hY
  obtain ⟨Q₀, hQ₀_over, hQ₀_lift⟩ := M.lift_orbit L e x₀ pts P hP hP_eq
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
    (_hδ : coverDegree R.q = 1) (_hlam : R.lam = 1), BiratCase4BridgeProperty R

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
    (_hδ : coverDegree R.q = 1) (_hlam : R.lam = 1), BiratCase4BridgeProperty R

theorem SharpTheorem13Bridges.toBridges (B : SharpTheorem13Bridges) : Theorem13Bridges where
  rapid := B.rapid
  expanding := DML.ExpandingBridgeClose.expandingBridgeProperty_of_sharp B.expandingSharp
  equalDegree := B.equalDegree
  biratCase4 := B.biratCase4

variable [AlgebraicGeometry.IsIntegral X]

/-- **Theorem 1.3 (`\label{th:rat}`) — Unified Rational Field DML (all 4 cases)**. -/
theorem theorem_1_3_rational_field_dml (B : Theorem13Bridges)
    (R : DominantRationalSurfaceMap π) (hcase : Theorem13Case (coverDegree R.q) R.lam) :
    RationalFieldDML R := by
  rcases hcase with hgt | hlt | ⟨heq, hdeg⟩ | ⟨hδ, hlam⟩
  · exact (rationalFieldDML_iff_rapid R hgt).mpr
      (DML.RapidDML.rapid_rational_field_dml (R.toRapid hgt) (B.rapid π R hgt))
  · exact (rationalFieldDML_iff_expanding R hlt).mpr
      (DML.ExpandingRational.expanding_rational_field_dml B.expanding π R.dim (R.toExpanding hlt))
  · exact (rationalFieldDML_iff_equalDegree R heq hdeg).mpr
      (DML.EqualDegree.equal_degree_rational_field_dml (R.toEqualDegree heq hdeg) (B.equalDegree π R heq hdeg))
  · obtain ⟨M⟩ := B.biratCase4 π R hδ hlam; exact rationalFieldDML_of_biratProjectiveModel M

/-- **Theorem 1.3 (`\label{th:rat}`) — Unified Rational Scheme DML (all 4 cases)**. -/
theorem theorem_1_3_rational_scheme_dml (B : Theorem13Bridges)
    (R : DominantRationalSurfaceMap π) (hcase : Theorem13Case (coverDegree R.q) R.lam) :
    RationalSchemeDML R :=
  (theorem_1_3_rational_field_dml B R hcase).to_schemeDML

theorem theorem_1_3_rational_field_dml_of_case_exhaustion (B : Theorem13Bridges)
    (R : DominantRationalSurfaceMap π) (hdegSeq : ∀ n : ℕ, 1 ≤ R.degSeq n) : RationalFieldDML R :=
  theorem_1_3_rational_field_dml B R (theorem_1_3_case_exhaustion_of_map R hdegSeq)

theorem theorem_1_3_rational_scheme_dml_of_case_exhaustion (B : Theorem13Bridges)
    (R : DominantRationalSurfaceMap π) (hdegSeq : ∀ n : ℕ, 1 ≤ R.degSeq n) : RationalSchemeDML R :=
  theorem_1_3_rational_scheme_dml B R (theorem_1_3_case_exhaustion_of_map R hdegSeq)

theorem theorem_1_3_rational_field_dml_of_sharpBridge (B : SharpTheorem13Bridges)
    (R : DominantRationalSurfaceMap π) (hcase : Theorem13Case (coverDegree R.q) R.lam) :
    RationalFieldDML R :=
  theorem_1_3_rational_field_dml B.toBridges R hcase

theorem theorem_1_3_rational_scheme_dml_of_sharpBridge (B : SharpTheorem13Bridges)
    (R : DominantRationalSurfaceMap π) (hcase : Theorem13Case (coverDegree R.q) R.lam) :
    RationalSchemeDML R :=
  theorem_1_3_rational_scheme_dml B.toBridges R hcase

/-- **Theorem 1.3 — Endomorphism Specialization (`FieldDML` & `SchemeDML`)** across all 4 cases. -/
theorem theorem_1_3_endomorphism_field_dml (B : Theorem13Bridges) (π : X ⟶ Sp K)
    [IsProjective π] [Smooth π] [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π) (hf_proj : IsProjective f) {H : X.Line}
    (hH : H.IsAmple) {lam : ℝ} (hlam : EndoDynDegTendsto π dim f hf H lam)
    (hcase : Theorem13Case (coverDegree f) lam) : FieldDML π f hf :=
  RationalFieldDML.to_endomorphism_fieldDML π dim f hf hf_proj hH hlam
    (theorem_1_3_rational_field_dml B
      (DominantRationalSurfaceMap.ofEndomorphism π dim f hf hf_proj hH hlam) hcase)

theorem theorem_1_3_endomorphism_scheme_dml (B : Theorem13Bridges) (π : X ⟶ Sp K)
    [IsProjective π] [Smooth π] [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π) (hf_proj : IsProjective f) {H : X.Line}
    (hH : H.IsAmple) {lam : ℝ} (hlam : EndoDynDegTendsto π dim f hf H lam)
    (hcase : Theorem13Case (coverDegree f) lam) : SchemeDML f :=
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
    (hcase : Theorem13Case (coverDegree f) lam) : FieldDML π f hf :=
  theorem_1_3_endomorphism_field_dml B.toBridges π dim f hf hf_proj hH hlam hcase

theorem theorem_1_3_endomorphism_scheme_dml_of_sharpBridge (B : SharpTheorem13Bridges) (π : X ⟶ Sp K)
    [IsProjective π] [Smooth π] [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π) (hf_proj : IsProjective f) {H : X.Line}
    (hH : H.IsAmple) {lam : ℝ} (hlam : EndoDynDegTendsto π dim f hf H lam)
    (hcase : Theorem13Case (coverDegree f) lam) : SchemeDML f :=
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
      (∀ n : ℕ, 1 ≤ R.degSeq n) → RationalFieldDML R ∧ RationalSchemeDML R) ∧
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
  · intro K _ _ X _ π _ _ R hdegSeq
    exact ⟨theorem_1_3_rational_field_dml_of_case_exhaustion B R hdegSeq,
      theorem_1_3_rational_scheme_dml_of_case_exhaustion B R hdegSeq⟩
  · intro K _ _ X _ π _ _ _ dim f _ hf hf_proj H hH lam hlam hdeg
    exact ⟨theorem_1_3_endomorphism_deg_gt_one_field_dml B π dim f hf hf_proj hH hlam hdeg,
      theorem_1_3_endomorphism_deg_gt_one_scheme_dml B π dim f hf hf_proj hH hlam hdeg⟩
  · intro K _ _ X _ π _ _ R hbirat hlam1
    have hcase : Theorem13Case (coverDegree R.q) R.lam := .lam_gt_delta (by rw [hbirat]; norm_cast)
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
