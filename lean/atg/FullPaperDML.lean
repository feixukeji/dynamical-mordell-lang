import QuasiProjectiveSurfaceDML
import BiratMorphismDML
import RationalSurfaceDML
import SmoothProjectiveSurfaceDML
import RuledSurfaceReduction
import NegativeSectionDML
import PlaneUniformityDML
import PCFSurfaceDML

/-!
# Full Paper Unification (`FullPaperDML`): Dynamical Mordell–Lang for Surfaces

Unifies **Theorems 1.1–1.6** and **Corollary `cor:pcfall`** into a single verified top-level
module under `namespace DML.FullPaper`, and discharges the `main.tex` (lines 4310–4326) bridge
from **Theorem 1.3** (`RationalSurfaceDML`) to **Theorem 1.1** (`QuasiProjectiveSurfaceDML`).
-/

@[expose] public noncomputable section

namespace DML.FullPaper

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter Function TopologicalSpace Topology
open IsLocalRing
open scoped Classical nonZeroDivisors
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open OAI.NumberTheory.Transcendence.LineBundle
open DML DML.OpenSurface DML.Ramification DML.HeightGrowth
open DML.Rapid DML.Skew DML.Surface DML.ProjectivePlane DML.PCF DML.Graph
open DML.RationalSurface DML.QuasiProjectiveSurface DML.Ruled DML.NegativeSection

/-! ## Part 1: Discharging `HigherDegreeNormalSurfaceDML` from Theorem 1.3 (`main.tex` 4316–4326) -/

section Theorem13ToTheorem11

private theorem isDominant_of_isOpenImmersion {U X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [Nonempty U] (f : U ⟶ X) [IsOpenImmersion f] : IsDominant f :=
  ⟨f.isOpenEmbedding.isOpen_range.dense (range_nonempty f)⟩

private theorem mapFn_congr {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral Y] {f g : X ⟶ Y} [IsDominant f] [IsDominant g]
    (h : f = g) (a : Y.Fn) : f.mapFn a = g.mapFn a := by subst h; rfl

/-- A dominant endomorphism `f : X ⟶ X` of a normal integral quasi-projective surface
`π : X ⟶ Sp K` extended to a dominant rational self-map `R` on a smooth projective integral
compactification `j : X ⟶ S` (`j ≫ ρS = π`), recording the morphism-level factorization
`f ≫ j = j_dom ≫ R.fDom` and morphism-level graph compatibility `p_W ≫ R.fDom = wι ≫ R.q`. -/
structure RationalCompactificationExtension
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) (f : X ⟶ X) where
  S : Scheme.{0}
  [integralS : AlgebraicGeometry.IsIntegral S]
  ρS : S ⟶ Sp K
  [projectiveS : IsProjective ρS]
  [smoothS : Smooth ρS]
  [geomIntegralS : GeometricallyIntegral ρS]
  dimS : topologicalKrullDim S = 2
  j : X ⟶ S
  [openImm_j : IsOpenImmersion j]
  hj : j ≫ ρS = π
  R : DML.RationalSurface.DominantRationalSurfaceMap ρS
  j_dom : X ⟶ R.dom.toScheme
  j_dom_fac : j_dom ≫ R.dom.ι = j
  f_comm : f ≫ j = j_dom ≫ R.fDom
  graph_compat_mor : ∀ (W : Scheme.{0}) [AlgebraicGeometry.IsIntegral W] [Nonempty W]
    (wι : W ⟶ R.X') [IsOpenImmersion wι] [IsDominant wι] [IsDominant (wι ≫ R.p)]
    (p_W : W ⟶ R.dom.toScheme),
    p_W ≫ R.dom.ι = wι ≫ R.p → p_W ≫ R.fDom = wι ≫ R.q

attribute [instance] RationalCompactificationExtension.integralS
  RationalCompactificationExtension.projectiveS
  RationalCompactificationExtension.smoothS
  RationalCompactificationExtension.geomIntegralS
  RationalCompactificationExtension.openImm_j

private theorem RationalCompactificationExtension.mem_dom
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} {f : X ⟶ X} (E : RationalCompactificationExtension π f) (x : X) :
    E.j x ∈ E.R.dom := by
  have h1 := Scheme.Hom.comp_apply E.j_dom E.R.dom.ι x
  rw [E.j_dom_fac] at h1
  rw [h1]; exact (E.j_dom x).2

private theorem RationalCompactificationExtension.compat
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {π : X ⟶ Sp K} {f : X ⟶ X} (E : RationalCompactificationExtension π f)
    (x : X) (hx : E.j x ∈ E.R.dom) :
    E.R.fDom ⟨E.j x, hx⟩ = E.j (f x) := by
  have hj_pt : E.j_dom x = ⟨E.j x, hx⟩ :=
    E.R.dom.ι.isEmbedding.injective (by rw [← Scheme.Hom.comp_apply, E.j_dom_fac]; rfl)
  have h1 := Scheme.Hom.comp_apply f E.j x
  have h2 := Scheme.Hom.comp_apply E.j_dom E.R.fDom x
  rw [E.f_comm] at h1
  rw [← h1, h2, hj_pt]

/-- Extending a dominant non-birational endomorphism `f : X ⟶ X` of an integral quasi-projective
surface to a dominant rational self-map `R` on a smooth projective compactification preserves
higher generic degree: `1 < coverDegree R.q`. -/
theorem one_lt_coverDegree_of_extension
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π]
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π) (hb : ¬ Birat f)
    (E : RationalCompactificationExtension π f) :
    1 < coverDegree E.R.q := by
  have := IsProjective.isProper E.ρS
  have := IsQuasiProjective.locallyOfFiniteType π
  have := IsQuasiProjective.isSeparated π
  have : LocallyOfFiniteType (f ≫ π) := by rw [hf]; infer_instance
  have : IsSeparated (f ≫ π) := by rw [hf]; infer_instance
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f π
  have : IsSeparated f := IsSeparated.of_comp f π
  have : IsDominant E.R.p := E.R.birat_p.isDominant
  have h1 : 1 ≤ coverDegree E.R.q := one_le_coverDegree E.R
  have hne1 : coverDegree E.R.q ≠ 1 := by
    intro heq1
    obtain ⟨s₀, hs₀⟩ := E.R.dom_nonempty
    have hgen_S_mem : genericPoint E.S ∈ E.R.dom :=
      (genericPoint_specializes s₀).mem_open E.R.dom.isOpen hs₀
    have : Nonempty E.R.dom.toScheme := ⟨⟨genericPoint E.S, hgen_S_mem⟩⟩
    have : IsDominant E.R.dom.ι := isDominant_of_isOpenImmersion E.R.dom.ι
    have : AlgebraicGeometry.IsIntegral E.R.dom.toScheme :=
      isIntegral_of_isOpenImmersion E.R.dom.ι
    have : IsOpenImmersion E.j_dom := by
      have : IsOpenImmersion (E.j_dom ≫ E.R.dom.ι) := by rw [E.j_dom_fac]; infer_instance
      exact IsOpenImmersion.of_comp E.j_dom E.R.dom.ι
    have : IsDominant E.j_dom := isDominant_of_isOpenImmersion E.j_dom
    have : IsDominant E.j := isDominant_of_isOpenImmersion E.j
    obtain ⟨U, i, hi_open, hi_dom, hif_open, hif_dom⟩ := E.R.birat_p
    have : Nonempty U := hi_dom.denseRange.nonempty
    have : AlgebraicGeometry.IsIntegral U := isIntegral_of_isOpenImmersion i
    have : IsDominant (i ≫ E.R.p) := hif_dom
    let W : U.Opens := ⟨(⇑(i ≫ E.R.p)) ⁻¹' (E.R.dom : Set E.S),
      E.R.dom.isOpen.preimage (i ≫ E.R.p).continuous⟩
    have hgen_p : E.R.p (genericPoint E.R.X') = genericPoint E.S := E.R.p.genericPoint_map
    have hgen_i : i (genericPoint U) = genericPoint E.R.X' := i.genericPoint_map
    have hgen_W : genericPoint U ∈ W := by
      change (i ≫ E.R.p) (genericPoint U) ∈ E.R.dom
      rw [Scheme.Hom.comp_apply, hgen_i, hgen_p]; exact hgen_S_mem
    have : Nonempty W.toScheme := ⟨⟨genericPoint U, hgen_W⟩⟩
    have : AlgebraicGeometry.IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
    have : IsDominant W.ι := isDominant_of_isOpenImmersion W.ι
    let p_W : W.toScheme ⟶ E.R.dom.toScheme :=
      IsOpenImmersion.lift E.R.dom.ι (W.ι ≫ i ≫ E.R.p) (by
        rintro _ ⟨w, rfl⟩; exact ⟨⟨(W.ι ≫ i ≫ E.R.p) w, w.2⟩, rfl⟩)
    have hp_W_fac : p_W ≫ E.R.dom.ι = W.ι ≫ i ≫ E.R.p :=
      IsOpenImmersion.lift_fac E.R.dom.ι (W.ι ≫ i ≫ E.R.p) _
    have : IsOpenImmersion p_W := by
      have : IsOpenImmersion (p_W ≫ E.R.dom.ι) := by rw [hp_W_fac]; infer_instance
      exact IsOpenImmersion.of_comp p_W E.R.dom.ι
    have : IsDominant p_W := isDominant_of_isOpenImmersion p_W
    have hp_W_q : p_W ≫ E.R.fDom = W.ι ≫ i ≫ E.R.q :=
      E.graph_compat_mor W.toScheme (W.ι ≫ i) p_W (by rw [Category.assoc, hp_W_fac])
    have hR_dom : IsDominant E.R.fDom := by
      have hWq : IsDominant (W.ι ≫ i ≫ E.R.q) := inferInstance
      rw [← hp_W_q] at hWq
      exact ⟨hWq.denseRange.mono (Set.range_comp_subset_range _ _)⟩
    have hdom_bij : Function.Bijective E.R.dom.ι.mapFn :=
      Birat.bijective_mapFn (Birat.of_isOpenImmersion E.R.dom.ι)
    let eDom : E.S.Fn ≃+* E.R.dom.toScheme.Fn := RingEquiv.ofBijective E.R.dom.ι.mapFn hdom_bij
    have hp_bij : Function.Bijective E.R.p.mapFn := Birat.bijective_mapFn E.R.birat_p
    let eP : E.S.Fn ≃+* E.R.X'.Fn := RingEquiv.ofBijective E.R.p.mapFn hp_bij
    have hj_bij : Function.Bijective E.j.mapFn :=
      Birat.bijective_mapFn (Birat.of_isOpenImmersion E.j)
    let eJ : E.S.Fn ≃+* X.Fn := RingEquiv.ofBijective E.j.mapFn hj_bij
    have hi_bij : Function.Bijective i.mapFn :=
      Birat.bijective_mapFn (Birat.of_isOpenImmersion i)
    have hW_bij : Function.Bijective W.ι.mapFn :=
      Birat.bijective_mapFn (Birat.of_isOpenImmersion W.ι)
    have hrel1 : ∀ a : E.S.Fn, E.R.q.mapFn a = eP (eDom.symm (E.R.fDom.mapFn a)) := by
      intro a; set a' : E.S.Fn := eDom.symm (E.R.fDom.mapFn a)
      have ha' : E.R.dom.ι.mapFn a' = E.R.fDom.mapFn a := eDom.apply_symm_apply _
      have : IsDominant (i ≫ E.R.q) := inferInstance
      have hW_eq : W.ι.mapFn (i.mapFn (E.R.q.mapFn a)) = W.ι.mapFn (i.mapFn (eP a')) := by
        have h1 : (p_W ≫ E.R.fDom).mapFn a = (W.ι ≫ i ≫ E.R.q).mapFn a :=
          mapFn_congr hp_W_q a
        rw [Scheme.Hom.mapFn_comp, Scheme.Hom.mapFn_comp, Scheme.Hom.mapFn_comp,
          RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply] at h1
        have h2 : (p_W ≫ E.R.dom.ι).mapFn a' = (W.ι ≫ i ≫ E.R.p).mapFn a' :=
          mapFn_congr hp_W_fac a'
        rw [Scheme.Hom.mapFn_comp, Scheme.Hom.mapFn_comp, Scheme.Hom.mapFn_comp,
          RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, ha'] at h2
        exact h1.symm.trans h2
      exact hi_bij.1 (hW_bij.1 hW_eq)
    let _ := E.ρS.spFn.toAlgebra; let _ := E.R.π'.spFn.toAlgebra; let _ := E.R.q.mapFn.toAlgebra
    have hfin : Module.Finite E.S.Fn E.R.X'.Fn := by
      have htS : Algebra.trdeg K E.S.Fn = 2 := DML.RapidDML.scheme_trdeg E.ρS E.dimS
      have htX' : Algebra.trdeg K E.R.X'.Fn = 2 := DML.RapidDML.scheme_trdeg E.R.π' E.R.dim'
      have : IsScalarTower K E.S.Fn E.R.X'.Fn := IsScalarTower.of_algebraMap_eq fun z => by
        change E.R.π'.spFn z = E.R.q.mapFn (E.ρS.spFn z); rw [← E.R.q.spFn_comp, E.R.q_over]
      have hadd := trdeg_add_eq K E.S.Fn (A := E.R.X'.Fn); rw [htS, htX'] at hadd
      have htr0 : Algebra.trdeg E.S.Fn E.R.X'.Fn = 0 := by
        obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (lt_of_le_of_lt (le_add_self.trans_eq hadd) (by simp))
        rw [hn, show (2 : Cardinal) = ((2 : ℕ) : Cardinal) from rfl, ← Nat.cast_add] at hadd
        have hn0 : n = 0 := by norm_cast at hadd; omega
        rw [hn, hn0, Nat.cast_zero]
      have halg : Algebra.IsAlgebraic E.S.Fn E.R.X'.Fn := trdeg_eq_zero_iff.mp htr0
      have _ : Algebra.EssFiniteType K E.R.X'.Fn := E.R.π'.essFiniteType_spFn
      obtain ⟨σ₀, hσ₀⟩ := (Algebra.essFiniteType_iff (R := E.S.Fn) (S := E.R.X'.Fn)).mp
        (Algebra.EssFiniteType.of_comp K E.S.Fn E.R.X'.Fn)
      let F : IntermediateField E.S.Fn E.R.X'.Fn :=
        IntermediateField.adjoin E.S.Fn (σ₀ : Set E.R.X'.Fn)
      have hF_top : F = ⊤ := by
        rw [eq_top_iff]; intro x _
        by_cases hx : x = 0
        · rw [hx]; exact F.zero_mem
        · obtain ⟨t, htF, ht_unit, hxt⟩ := hσ₀ x
          have hle : Algebra.adjoin E.S.Fn (σ₀ : Set E.R.X'.Fn) ≤ F.toSubalgebra :=
            Algebra.adjoin_le fun y hy => IntermediateField.subset_adjoin E.S.Fn _ hy
          rw [show x = (x * t) * t⁻¹ by field_simp [ht_unit.ne_zero]]
          exact F.mul_mem (hle hxt) (F.inv_mem (hle htF))
      have : FiniteDimensional E.S.Fn F :=
        IntermediateField.finiteDimensional_adjoin fun y _ => (halg.isAlgebraic (R := E.S.Fn) y).isIntegral
      exact Module.Finite.equiv
        ((IntermediateField.equivOfEq hF_top).trans IntermediateField.topEquiv).toLinearEquiv
    have hfr1 : Module.finrank E.S.Fn E.R.X'.Fn = 1 := heq1
    have hq_bij : Function.Bijective E.R.q.mapFn :=
      Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hfr1
    have hfDom_surj : Function.Surjective E.R.fDom.mapFn := by
      intro z; obtain ⟨a, ha⟩ := hq_bij.2 (eP (eDom.symm z))
      exact ⟨a, eDom.symm.injective (eP.injective ((hrel1 a).symm.trans ha))⟩
    have hf_bij : Function.Bijective f.mapFn := by
      refine ⟨RingHom.injective f.mapFn, fun y => ?_⟩
      obtain ⟨a, ha⟩ := hfDom_surj (eDom (eJ.symm y)); refine ⟨E.j.mapFn a, ?_⟩
      have h1 : (f ≫ E.j).mapFn a = (E.j_dom ≫ E.R.fDom).mapFn a := mapFn_congr E.f_comm a
      rw [Scheme.Hom.mapFn_comp, Scheme.Hom.mapFn_comp, RingHom.comp_apply, RingHom.comp_apply] at h1
      have h2 : (E.j_dom ≫ E.R.dom.ι).mapFn (eJ.symm y) = E.j.mapFn (eJ.symm y) :=
        mapFn_congr E.j_dom_fac (eJ.symm y)
      rw [Scheme.Hom.mapFn_comp, RingHom.comp_apply] at h2
      have h2' : E.j_dom.mapFn (E.R.dom.ι.mapFn (eJ.symm y)) = y := by
        rw [h2]; exact eJ.apply_symm_apply y
      change f.mapFn (E.j.mapFn a) = y
      rw [h1, ha]; exact h2'
    exact hb (birat_iff_bijective_mapFn.mpr hf_bij)
  omega

/-- Open-immersion orbit & target-closure transfer (`main.tex` lines 4318–4321):
if `f : X ⟶ X` extends to a dominant rational self-map `E.R` on a smooth projective
compactification `E.j : X ⟶ E.S` satisfying `RationalFieldDML E.R`, then `FieldDML π f hf`. -/
theorem fieldDML_of_rationalExtension
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) (f : X ⟶ X) (hf : f ≫ π = π)
    (E : RationalCompactificationExtension π f)
    (hR : DML.RationalSurface.RationalFieldDML E.R) :
    FieldDML π f hf := by
  intro L _ P z Y hY
  let zL : Sp L := Classical.ofNonempty
  let e : Sp L ⟶ Sp K := P ≫ π
  let x₀ : E.S := (P ≫ E.j) zL
  let P_S : ℕ → (Sp L ⟶ E.S) := fun n => (P ≫ morphismIterate f n) ≫ E.j
  let pts : ℕ → E.S := fun n => P_S n zL
  have hpts_in : ∀ n : ℕ, pts n ∈ E.R.dom := fun n => by
    dsimp only [pts, P_S]; rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]; exact E.mem_dom _
  have hstep : ∀ n : ℕ, E.R.fDom ⟨pts n, hpts_in n⟩ = pts (n + 1) := fun n => by
    have h1 : pts n = E.j ((P ≫ morphismIterate f n) zL) := by
      dsimp only [pts, P_S]; rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    have h2 : pts (n + 1) = E.j (f ((P ≫ morphismIterate f n) zL)) := by
      dsimp only [pts, P_S]; rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]; rfl
    have hpt_sub : (⟨pts n, hpts_in n⟩ : E.R.dom.toScheme) =
        ⟨E.j ((P ≫ morphismIterate f n) zL), E.mem_dom _⟩ := Subtype.ext h1
    calc E.R.fDom ⟨pts n, hpts_in n⟩
        = E.R.fDom ⟨E.j ((P ≫ morphismIterate f n) zL), E.mem_dom _⟩ := congrArg E.R.fDom hpt_sub
      _ = E.j (f ((P ≫ morphismIterate f n) zL)) := E.compat _ _
      _ = pts (n + 1) := h2.symm
  let orb : DML.RationalSurface.StepByStepOrbit E.R x₀ :=
    { pts := pts
      start := by change ((P ≫ 𝟙 X) ≫ E.j) zL = (P ≫ E.j) zL; rw [Category.comp_id]
      inDom := hpts_in
      step := hstep }
  have hPS : ∀ n : ℕ, P_S n ≫ E.ρS = e := fun n => by
    dsimp only [P_S, e]; rw [Category.assoc, E.hj, Category.assoc, iterate_over f π hf n]
  have hPS_eq : ∀ n : ℕ, P_S n zL = orb.pts n := fun _ => rfl
  have hsq := isPullback_baseChange_lift π E.ρS E.j E.hj e
  let j₀ : (pullback π e : Scheme.{0}) ⟶ (pullback E.ρS e : Scheme.{0}) :=
    pullback.lift (pullback.fst π e ≫ E.j) (pullback.snd π e)
      (by rw [Category.assoc, E.hj, pullback.condition])
  have hj₀_open : IsOpenImmersion j₀ := MorphismProperty.of_isPullback hsq inferInstance
  let YS : Set (pullback E.ρS e : Scheme.{0}) := closure ((⇑j₀) '' Y)
  have hYS_cl : IsClosed YS := isClosed_closure
  have hYS_pre : (⇑j₀) ⁻¹' YS = Y := by
    have h1 := j₀.isOpenEmbedding.isEmbedding.isInducing.closure_eq_preimage_closure_image (s := Y)
    rw [hY.closure_eq] at h1; exact h1.symm
  obtain ⟨p, hp, hper⟩ := hR L e x₀ orb P_S hPS hPS_eq YS hYS_cl
  refine ⟨p, hp, ?_⟩
  have hj0_fst : j₀ ≫ pullback.fst E.ρS e = pullback.fst π e ≫ E.j := pullback.lift_fst _ _ _
  have hj0_snd : j₀ ≫ pullback.snd E.ρS e = pullback.snd π e := pullback.lift_snd _ _ _
  have hpt_eq : ∀ n : ℕ,
      DML.RationalSurface.stepPoint E.ρS e (P_S n) (hPS n) =
        Extension.iteratePoint π f hf P n ≫ j₀ := fun n => by
    apply pullback.hom_ext
    · rw [DML.RationalSurface.stepPoint, Category.assoc, pullback.lift_fst, hj0_fst, ← Category.assoc]
      have hiter : Extension.iteratePoint π f hf P n ≫ pullback.fst π e =
          P ≫ morphismIterate f n := pullback.lift_fst _ _ _
      rw [hiter]
    · rw [DML.RationalSurface.stepPoint, Category.assoc, pullback.lift_snd, hj0_snd]
      exact (pullback.lift_snd _ _ _).symm
  have hiff : ∀ n : ℕ,
      (DML.RationalSurface.stepPoint E.ρS e (P_S n) (hPS n) zL ∈ YS ↔
        Extension.iteratePoint π f hf P n z ∈ Y) := fun n => by
    rw [hpt_eq n, Scheme.Hom.comp_apply, ← Set.mem_preimage, hYS_pre]
    exact Iff.of_eq (congrArg (fun w : Sp L => Extension.iteratePoint π f hf P n w ∈ Y)
      (Subsingleton.elim zL z))
  filter_upwards [hper] with n hn
  exact (hiff (n + p)).symm.trans (hn.trans (hiff n))

/-- Regular compactification restriction via `fieldDML_of_open_immersion_restriction`. -/
theorem fieldDML_of_regular_compactification_extension
    {K : Type} [Field K] {U S : Scheme.{0}}
    (πU : U ⟶ Sp K) (πS : S ⟶ Sp K)
    (j : U ⟶ S) [IsOpenImmersion j] (hj : j ≫ πS = πU)
    (fU : U ⟶ U) (fS : S ⟶ S) (hfU : fU ≫ πU = πU) (hfS : fS ≫ πS = πS)
    (hcomm : fU ≫ j = j ≫ fS) (hDML : FieldDML πS fS hfS) :
    FieldDML πU fU hfU :=
  fieldDML_of_open_immersion_restriction πU πS j hj fU fS hfU hfS hcomm hDML

/-- Discharging the `λ ≥ δ` branch of Theorem 1.1 from Theorem 1.3(1) & 1.3(3) (`main.tex` 4318–4321). -/
theorem fieldDML_of_rationalExtension_lam_ge_delta
    (B : Theorem13Bridges)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π]
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π) (hb : ¬ Birat f)
    (E : RationalCompactificationExtension π f)
    (hge : (coverDegree E.R.q : ℝ) ≤ E.R.lam) :
    FieldDML π f hf := by
  have hdeg : 1 < coverDegree E.R.q := one_lt_coverDegree_of_extension π f hf hb E
  have hR : DML.RationalSurface.RationalFieldDML E.R := by
    rcases lt_or_eq_of_le hge with hgt | heq
    · exact theorem_1_3_rational_field_dml B E.R (.lam_gt_delta hgt)
    · exact theorem_1_3_rational_field_dml B E.R (.lam_eq_delta_gt_one heq.symm hdeg)
  exact fieldDML_of_rationalExtension π f hf E hR

/-- Direct `λ < δ` discharge when Theorem 1.3(2) applies to `E.R` itself. -/
theorem fieldDML_of_rationalExtension_lam_lt_delta_of_expanding
    (B : Theorem13Bridges)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) (f : X ⟶ X) (hf : f ≫ π = π)
    (E : RationalCompactificationExtension π f)
    (hlt : E.R.lam < (coverDegree E.R.q : ℝ)) :
    FieldDML π f hf :=
  fieldDML_of_rationalExtension π f hf E (theorem_1_3_rational_field_dml B E.R (.lam_lt_delta hlt))

/-- Geometric compactification input (`main.tex` line 4317): every dominant non-birational
endomorphism `f : X ⟶ X` of a normal integral quasi-projective surface (`dim = 2`) over a
finitely generated characteristic-zero field extends to a dominant rational self-map on a smooth
projective compactification `j : X ⟶ S`. -/
def NormalCompactificationExtensionProperty : Prop :=
  ∀ {K : Type} [Field K] [CharZero K], (⊤ : IntermediateField ℚ K).FG →
    ∀ {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsQuasiProjective π],
      topologicalKrullDim X = 2 → (∀ x : X, IsIntegrallyClosed (X.Os x)) →
      ∀ (f : X ⟶ X) [IsDominant f], f ≫ π = π → ¬ Birat f →
        Nonempty (RationalCompactificationExtension π f)

/-- Open-surface expanding collision bridge (`main.tex` lines 4321–4323): in the `λ < δ` branch,
repeating the local proof of Theorem 1.3(2) with `lem:collision` yields `RationalFieldDML E.R`. -/
def OpenSurfaceExpandingCollisionBridge : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π],
    topologicalKrullDim X = 2 → (∀ x : X, IsIntegrallyClosed (X.Os x)) →
    ∀ (f : X ⟶ X) [IsDominant f], f ≫ π = π → ¬ Birat f →
    ∀ (E : RationalCompactificationExtension π f),
      E.R.lam < (coverDegree E.R.q : ℝ) → DML.RationalSurface.RationalFieldDML E.R

/-- Discharging `HigherDegreeNormalSurfaceDML` directly from `Theorem13Bridges` (`main.tex` 4316–4326). -/
theorem higherDegreeNormalSurfaceDML_of_theorem13
    (B : Theorem13Bridges)
    (hExt : NormalCompactificationExtensionProperty)
    (hColl : OpenSurfaceExpandingCollisionBridge) :
    HigherDegreeNormalSurfaceDML := by
  intro K _ _ hfg X _ π _ hdim hnorm f _ hf hb
  obtain ⟨E⟩ := hExt hfg π hdim hnorm f hf hb
  rcases lt_or_ge E.R.lam (coverDegree E.R.q : ℝ) with hlt | hge
  · exact fieldDML_of_rationalExtension π f hf E (hColl π hdim hnorm f hf hb E hlt)
  · exact fieldDML_of_rationalExtension_lam_ge_delta B π f hf hb E hge

/-- Minimal Theorem 1.1 bridge constructor from `SmoothPicardCompactificationProperty` and
`Theorem13Bridges` (+ compactification extension and `lem:collision` open-surface variant). -/
theorem theorem11Bridges_of_smoothPicard_and_theorem13
    (hpic : SmoothPicardCompactificationProperty)
    (B : Theorem13Bridges)
    (hExt : NormalCompactificationExtensionProperty)
    (hColl : OpenSurfaceExpandingCollisionBridge) :
    QuasiProjectiveSurfaceBridges where
  smoothPicard := hpic
  higherDegNormal := higherDegreeNormalSurfaceDML_of_theorem13 B hExt hColl

end Theorem13ToTheorem11

/-! ## Part 2: Unified Bridge Bundle (`FullPaperBridges`, `SharpFullPaperBridges`) -/

section UnifiedBridges

/-- Sharp unified bridge bundle across Theorems 1.1–1.5 (with `SharpTheorem13Bridges` and
§10–§11 `RuledSurfaceReduction` + `NegativeSectionDML` inputs). -/
structure SharpFullPaperBridges : Prop where
  smoothPicard : SmoothPicardCompactificationProperty
  thm13Sharp : SharpTheorem13Bridges
  normalCompactification : NormalCompactificationExtensionProperty
  openCollision : OpenSurfaceExpandingCollisionBridge
  castelnuovo : CastelnuovoContractibility
  enriquesManin : EnriquesManinClassification
  curveAutFiniteOrder : CurveAutFiniteOrder
  p1BundleNoNegativeIsProduct : P1BundleNoNegativeIsProduct
  ellipticCoverLift : EllipticCoverEndomorphismLift
  negativeCanonicalIsP1 : NegativeCanonicalIsP1
  negativeSectionAffineComplement : NegativeSectionAffineComplementDML
  ampleGapNoChainField : AmpleGapNoChainFieldDML
  eigenValuation : EigenValuationExistence
  affinePlane : AffinePlaneDML

/-- Canonical unified bridge bundle across Theorems 1.1–1.5 (with `Theorem13Bridges`). -/
structure FullPaperBridges : Prop where
  smoothPicard : SmoothPicardCompactificationProperty
  thm13 : Theorem13Bridges
  normalCompactification : NormalCompactificationExtensionProperty
  openCollision : OpenSurfaceExpandingCollisionBridge
  castelnuovo : CastelnuovoContractibility
  enriquesManin : EnriquesManinClassification
  curveAutFiniteOrder : CurveAutFiniteOrder
  p1BundleNoNegativeIsProduct : P1BundleNoNegativeIsProduct
  ellipticCoverLift : EllipticCoverEndomorphismLift
  negativeCanonicalIsP1 : NegativeCanonicalIsP1
  negativeSectionAffineComplement : NegativeSectionAffineComplementDML
  ampleGapNoChainField : AmpleGapNoChainFieldDML
  eigenValuation : EigenValuationExistence
  affinePlane : AffinePlaneDML

theorem SharpFullPaperBridges.toFullPaperBridges (B : SharpFullPaperBridges) :
    FullPaperBridges where
  smoothPicard := B.smoothPicard; thm13 := B.thm13Sharp.toBridges
  normalCompactification := B.normalCompactification; openCollision := B.openCollision
  castelnuovo := B.castelnuovo; enriquesManin := B.enriquesManin
  curveAutFiniteOrder := B.curveAutFiniteOrder
  p1BundleNoNegativeIsProduct := B.p1BundleNoNegativeIsProduct
  ellipticCoverLift := B.ellipticCoverLift; negativeCanonicalIsP1 := B.negativeCanonicalIsP1
  negativeSectionAffineComplement := B.negativeSectionAffineComplement
  ampleGapNoChainField := B.ampleGapNoChainField
  eigenValuation := B.eigenValuation; affinePlane := B.affinePlane

theorem FullPaperBridges.toMinimalSurfaceExpanding (B : FullPaperBridges) :
    MinimalSurfaceExpandingDML :=
  minimalSurfaceExpandingDML_of_inputs
    B.curveAutFiniteOrder B.p1BundleNoNegativeIsProduct B.ellipticCoverLift
    B.negativeCanonicalIsP1 B.negativeSectionAffineComplement B.ampleGapNoChainField
    B.eigenValuation B.affinePlane

theorem FullPaperBridges.toQuasiProjectiveBridges (B : FullPaperBridges) :
    QuasiProjectiveSurfaceBridges :=
  theorem11Bridges_of_smoothPicard_and_theorem13
    B.smoothPicard B.thm13 B.normalCompactification B.openCollision

end UnifiedBridges

/-! ## Part 3: Master Paper Theorems 1.1–1.6 and Corollary `cor:pcfall` -/

section MasterPaperTheorems

/-- **Theorem 1.1 (`th:qp`) — Quasi-Projective Surfaces** (`HigherDegreeNormalSurfaceDML`
discharged from Theorem 1.3). -/
theorem paper_theorem_1_1 (B : FullPaperBridges) :
    (DML.SurfaceTheorem ∧ DML.AllQuasiProjectiveDML) ∧
    (∀ (K : Type) [Field K] [CharZero K], DML.QuasiProjectiveDML K) :=
  ⟨⟨thm1_1_surfaceTheorem_of_bridges B.toQuasiProjectiveBridges,
    thm1_1_allQuasiProjectiveDML_of_bridges B.toQuasiProjectiveBridges⟩,
   fun K _ _ => thm1_1_quasiProjectiveDML_of_bridges B.toQuasiProjectiveBridges K⟩

/-- **Theorem 1.1 (`th:qp`) — Sharp-bridge form**. -/
theorem paper_theorem_1_1_of_sharpBridges (B : SharpFullPaperBridges) :
    (DML.SurfaceTheorem ∧ DML.AllQuasiProjectiveDML) ∧
    (∀ (K : Type) [Field K] [CharZero K], DML.QuasiProjectiveDML K) :=
  paper_theorem_1_1 B.toFullPaperBridges

/-- **Theorem 1.2 (`th:birmor`) — Birational Self-Morphisms of Quasi-Projective Surfaces**. -/
theorem paper_theorem_1_2 (hpic : SmoothPicardCompactificationProperty)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X = 2)
    (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f) :
    FieldDML π f hf ∧ DML.SchemeDML f :=
  ⟨birat_morphism_field_dml_of_smoothPicard hpic π hdim f hf hb,
   birat_morphism_scheme_dml_of_smoothPicard hpic π hdim f hf hb⟩

/-- **Theorem 1.3 (`th:rat`) — Dominant Rational Self-Maps of Smooth Projective Surfaces**. -/
theorem paper_theorem_1_3 (B : Theorem13Bridges)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (R : DML.RationalSurface.DominantRationalSurfaceMap π)
    (hcase : Theorem13Case (coverDegree R.q) R.lam) :
    DML.RationalSurface.RationalFieldDML R ∧ DML.RationalSurface.RationalSchemeDML R :=
  ⟨theorem_1_3_rational_field_dml B R hcase, theorem_1_3_rational_scheme_dml B R hcase⟩

/-- **Theorem 1.3 (`th:rat`) — Sharp-bridge form**. -/
theorem paper_theorem_1_3_of_sharpBridges (B : SharpTheorem13Bridges)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (R : DML.RationalSurface.DominantRationalSurfaceMap π)
    (hcase : Theorem13Case (coverDegree R.q) R.lam) :
    DML.RationalSurface.RationalFieldDML R ∧ DML.RationalSurface.RationalSchemeDML R :=
  paper_theorem_1_3 B.toBridges π R hcase

/-- **Theorem 1.3 (`th:rat`) — Complete All-Cases Summary**. -/
theorem paper_theorem_1_3_all_cases (B : Theorem13Bridges) :
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
      (R : DML.RationalSurface.DominantRationalSurfaceMap π),
      (∀ n : ℕ, 1 ≤ R.degSeq n) →
      DML.RationalSurface.RationalFieldDML R ∧ DML.RationalSurface.RationalSchemeDML R) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π],
      ∀ (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π),
      IsProjective f → ∀ {H : X.Line}, H.IsAmple → ∀ {lam : ℝ},
      EndoDynDegTendsto π dim f hf H lam → 1 < coverDegree f →
      FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
      (R : DML.RationalSurface.DominantRationalSurfaceMap π),
      coverDegree R.q = 1 → 1 < R.lam →
      DML.RationalSurface.RationalFieldDML R ∧ DML.RationalSurface.RationalSchemeDML R) ∧
    (∀ {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] (f : X ⟶ X),
      topologicalKrullDim X ≤ 1 → DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K) [IsQuasiProjective π] (f : X ⟶ X)
      (hf : f ≫ π = π), topologicalKrullDim X ≤ 1 → FieldDML π f hf) ∧
    (∀ {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] [IrreducibleSpace X] (f : X ⟶ X),
      topologicalKrullDim X ≤ 2 → ¬ IsDominant f → DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsQuasiProjective π] (f : X ⟶ X) (hf : f ≫ π = π),
      topologicalKrullDim X ≤ 2 → ¬ IsDominant f → FieldDML π f hf) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π] (f : X ⟶ X)
      (hf : f ≫ π = π), topologicalKrullDim X = 2 → (IsPCF f ∨ IsGeomPCF π f hf) →
        FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsProjective π] (f : X ⟶ X) (hf : f ≫ π = π),
      topologicalKrullDim X ≤ 2 → Birat f → FieldDML π f hf ∧ DML.SchemeDML f) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := theorem_1_3_all_cases_summary B
  refine ⟨h1, ?_, h3, h4, h5, h6, h7, h8, h9⟩
  intro K _ _ X _ π _ _ _ dim f _ hf hf_proj H hH lam hlam hdeg
  exact h2 π dim f hf hf_proj hH hlam hdeg

/-- **Theorem 1.4 (`th:surface`) — Smooth Projective Surfaces (wired with §10–§11)**. -/
theorem paper_theorem_1_4
    (hCast : CastelnuovoContractibility) (hEM : EnriquesManinClassification)
    (hAutFin : CurveAutFiniteOrder) (hP1Prod : P1BundleNoNegativeIsProduct)
    (hEllLift : EllipticCoverEndomorphismLift) (hNegP1 : NegativeCanonicalIsP1)
    (hAff : NegativeSectionAffineComplementDML) (hGapField : AmpleGapNoChainFieldDML)
    (hEigen : EigenValuationExistence) (hAffPlane : AffinePlaneDML)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π) :
    FieldDML π f hf ∧ DML.SchemeDML f :=
  smooth_projective_surface_dml_of_inputs hCast hEM hAutFin hP1Prod hEllLift hNegP1 hAff
    hGapField hEigen hAffPlane π dim f hf

/-- **Theorem 1.4 (`th:surface`) — Surjective endomorphism form**. -/
theorem paper_theorem_1_4_surjective
    (hCast : CastelnuovoContractibility) (hEM : EnriquesManinClassification)
    (hAutFin : CurveAutFiniteOrder) (hP1Prod : P1BundleNoNegativeIsProduct)
    (hEllLift : EllipticCoverEndomorphismLift) (hNegP1 : NegativeCanonicalIsP1)
    (hAff : NegativeSectionAffineComplementDML) (hGapField : AmpleGapNoChainFieldDML)
    (hEigen : EigenValuationExistence) (hAffPlane : AffinePlaneDML)
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (hsurj : AlgebraicGeometry.Surjective f) :
    FieldDML π f hf ∧ DML.SchemeDML f :=
  smooth_projective_surface_surjective_dml_of_inputs hCast hEM hAutFin hP1Prod hEllLift hNegP1
    hAff hGapField hEigen hAffPlane π dim f hf hsurj

/-- **Corollary `cor:pcfall` — Unconditional PCF DML for All Smooth Projective Surfaces**. -/
theorem paper_corollary_pcfall {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π) :
    (IsPCF f ∨ IsGeomPCF π f hf) → FieldDML π f hf ∧ DML.SchemeDML f :=
  pcf_all_surfaces_cor π dim f hf

/-- **Corollary `cor:pcfall` — Finite surjective form** (`IsPCF ↔ IsGeomPCF` + `FieldDML` & `SchemeDML`). -/
theorem paper_corollary_pcfall_surjective {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] (hf : f ≫ π = π)
    (hsurj : AlgebraicGeometry.Surjective f) :
    (IsPCF f ↔ IsGeomPCF π f hf) ∧
    (IsPCF f → FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (IsGeomPCF π f hf → FieldDML π f hf ∧ DML.SchemeDML f) :=
  pcf_all_surfaces_surjective_cor π dim f hf hsurj

/-- **Corollary `cor:pcfall` — `ℙ²` form**. -/
theorem paper_corollary_pcfall_plane {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (e : X ≅ space K) (he : e.hom ≫ base K = π)
    (f : X ⟶ X) (hf : f ≫ π = π) (hpcf : IsPCF f) :
    FieldDML π f hf ∧ DML.SchemeDML f :=
  pcf_all_surfaces_minimal_plane_cor π e he f hf hpcf

/-- **Theorem 1.5 (`th:plane`) — Projective Plane DML & Uniformity `(U)`**. -/
theorem paper_theorem_1_5
    (heigen : EigenValuationExistence) (haff : AffinePlaneDML) :
    (∀ {K : Type} [Field K] [CharZero K] (f : space K ⟶ space K) (hf : f ≫ base K = base K),
      FieldDML (base K) f hf ∧ DML.SchemeDML f) ∧
    (∀ {E : Type} [Field E] [CharZero E], (⊤ : IntermediateField ℚ E).FG →
      ∀ (f : space E ⟶ space E) (hf : f ≫ base E = base E) {d : ℕ}, 1 < d →
      (f.lineMap (hyperplane E)).Isomorphic (hyperplane E ^ d) →
      ¬ IsGeomPCF (base E) f hf → NoInvariantLines (geomPlane f hf) →
      ∀ Y : Set (space E), IsClosed Y → Uniform f (rational (base E)) Y) := by
  refine ⟨fun f hf => DML.ProjectivePlane.plane_dml_of_eigen_and_affine heigen haff f hf, ?_⟩
  intro E _ _ fg f hf d hd hp hnp hn Y hY
  exact DML.ProjectivePlane.plane_uniform_dml_of_eigen heigen fg f hf hd hp hnp hn Y hY

/-- **Theorem 1.6 (`th:G`) — Unconditional PCF Polarized Surfaces**. -/
theorem paper_theorem_1_6 {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ))) :
    (IsPCF f ↔ IsGeomPCF π f hf) ∧
    (IsPCF f → FieldDML π f hf) ∧ (IsGeomPCF π f hf → FieldDML π f hf) ∧
    (IsPCF f → Confined X f) ∧
    (IsPCF f → DML.SchemeDML f) ∧ (IsGeomPCF π f hf → DML.SchemeDML f) :=
  pcf_polarized_surface_theorem π dim f hf hH hd hpol

end MasterPaperTheorems

/-! ## Part 4: Complete Unconditional Paper Summary (Zero Bridge Hypotheses) -/

section UnconditionalSummary

/-- **Complete Unconditional Summary across the Entire Paper** (zero bridge assumptions). -/
theorem paper_all_unconditional_summary :
    (∀ {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] (f : X ⟶ X),
      topologicalKrullDim X ≤ 1 → DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (π : X ⟶ Sp K) [IsQuasiProjective π],
      topologicalKrullDim X ≤ 1 → ∀ (f : X ⟶ X) (hf : f ≫ π = π),
      FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsQuasiProjective π],
      topologicalKrullDim X ≤ 2 → ∀ (f : X ⟶ X) (hf : f ≫ π = π),
      ¬ IsDominant f → FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] [IrreducibleSpace X] (f : X ⟶ X),
      topologicalKrullDim X ≤ 2 → ∀ (x : X), DML.hull (⇑f) x ≠ Set.univ →
      ∀ Y : Set X, IsClosed Y → DML.Visits (⇑f) x Y) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (π : X ⟶ Sp K) [IsQuasiProjective π],
      topologicalKrullDim X ≤ 2 → ∀ (f : X ⟶ X) (hf : f ≫ π = π) [IsIso f],
      FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (π : X ⟶ Sp K) [IsProjective π],
      topologicalKrullDim X ≤ 2 → ∀ (f : X ⟶ X) (hf : f ≫ π = π),
      Birat f → FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (π : X ⟶ Sp K) [IsQuasiProjective π],
      topologicalKrullDim X ≤ 2 → ∀ (f : X ⟶ X) (hf : f ≫ π = π),
      Birat f → [LocallyQuasiFinite f] → FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
      (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π),
      coverDegree f ≤ 1 → FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π],
      topologicalKrullDim X = 2 → ∀ (f : X ⟶ X) (hf : f ≫ π = π),
      (IsPCF f ∨ IsGeomPCF π f hf) → FieldDML π f hf ∧ DML.SchemeDML f) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
      (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π],
      topologicalKrullDim X = 2 → ∀ (f : X ⟶ X) (hf : f ≫ π = π)
      {H : X.Line}, H.IsAmple → ∀ {d : ℕ}, 1 < d →
      (f.lineMap H).Isomorphic (H ^ (d : ℤ)) →
      (IsPCF f ↔ IsGeomPCF π f hf) ∧
      (IsPCF f → FieldDML π f hf) ∧ (IsGeomPCF π f hf → FieldDML π f hf) ∧
      (IsPCF f → Confined X f) ∧
      (IsPCF f → DML.SchemeDML f) ∧ (IsGeomPCF π f hf → DML.SchemeDML f)) ∧
    (∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [IrreducibleSpace X]
      (π : X ⟶ Sp K) [IsQuasiProjective π] [Smooth π],
      topologicalKrullDim X ≤ 2 → ∀ (f : X ⟶ X) (hf : f ≫ π = π),
      Confined X f → FieldDML π f hf) ∧
    (∀ {K : Type} [Field K] [CharZero K] (f : space K ⟶ space K) (hf : f ≫ base K = base K),
      (¬ IsDominant f → FieldDML (base K) f hf ∧ DML.SchemeDML f) ∧
      (∀ [IsIso f], FieldDML (base K) f hf ∧ DML.SchemeDML f) ∧
      (IsPCF f → FieldDML (base K) f hf ∧ DML.SchemeDML f) ∧
      (IsGeomPCF (base K) f hf → FieldDML (base K) f hf ∧ DML.SchemeDML f)) ∧
    (∀ (K : Type) [Field K] [CharZero K],
      ((additiveBase K).SectionDML ↔ (additiveBase K).SecondOrderDML) ∧
      (∀ (q : K) (hq : q ≠ 0) (hi : Injective (fun n : ℕ => q ^ n)),
        (multiplicativeBase q hq hi).SectionDML ↔ (multiplicativeBase q hq hi).SecondOrderDML) ∧
      (∀ [DecidableEq K] (W : WeierstrassCurve.Affine K) (P : W.Point)
        (hp : ¬ IsOfFinAddOrder P),
        (Elliptic.ellipticBase hp).SectionDML ↔ (Elliptic.ellipticBase hp).SecondOrderDML)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X _ f hdim; exact theorem_1_3_unconditional_curve_scheme_dml hdim f
  · intro K _ _ X π _ hd f hf; exact thm1_1_unconditional_dim_le_one π hd f hf
  · intro K _ _ X _ π _ hd f hf hnd; exact thm1_1_unconditional_nondominant π hd f hf hnd
  · intro X _ _ f hdim x hnd Y hY; exact theorem_1_3_unconditional_nondense_visits hdim f x hnd Y hY
  · intro K _ _ X π _ hd f hf _; exact thm1_1_unconditional_automorphism π hd f hf
  · intro K _ _ X π _ hd f hf hb; exact thm1_1_unconditional_projective_birat π hd f hf hb
  · intro K _ _ X π _ hd f hf hb _; exact thm1_1_unconditional_quasiFinite_birat π hd f hf hb
  · intro K _ _ X _ π _ _ _ f _ _ hf hdeg; exact thm1_1_unconditional_smooth_projective_degree_le_one π f hf hdeg
  · intro K _ _ X π _ _ _ dim f hf hpcf; exact paper_corollary_pcfall π dim f hf hpcf
  · intro K _ _ X π _ _ _ dim f hf H hH d hd hpol; exact paper_theorem_1_6 π dim f hf hH hd hpol
  · intro K _ _ X _ π _ _ hd f hf hc; exact thm1_1_unconditional_smooth_quasiProjective_confined π hd f hf hc
  · intro K _ _ f hf
    have h := thm1_1_unconditional_plane_cases f hf
    exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · intro K _ _
    obtain ⟨h1, h2, h3⟩ := thm1_1_skew_linear_all_three_bases
    exact ⟨h1 K, h2 K, h3 K⟩

end UnconditionalSummary

end DML.FullPaper
