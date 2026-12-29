import WanderingDML
import AbsoluteDML
import PostcriticalField
import GeometricFinite
import ContractionMargin
import ComponentEtale
import CriticalProjection
import PrimeDescent
import PrimeRamification
import ExtensionEquivalence
import SurfaceStatement
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Theorem 1.6 (`th:G`): DML for PCF polarized surfaces

Let `K` be a field of characteristic zero and `π : X ⟶ Sp K` a smooth projective
surface (either geometrically integral or integral). We prove:

1. Every smooth integral scheme over an algebraically closed field of characteristic zero
   is geometrically integral (`geometricallyIntegral_of_smooth_integral_isAlgClosed`).
2. Every polarized endomorphism `f : X ⟶ X` (`(f.lineMap H).Isomorphic (H ^ d)` with
   `H.IsAmple`, `0 < d`) of a smooth projective surface is automatically dominant and
   finite (`polarized_dominant`, `polarized_finite`).
3. For a finite dominant endomorphism of a smooth projective surface, postcritical
   finiteness over `K` (`IsPCF f`) and over `AlgebraicClosure K` (`IsGeomPCF π f hf`)
   are equivalent (`isPCF_iff_geomPCF`).
4. **Theorem 1.6 (`th:G`)**: Every PCF (over `K` or over `AlgebraicClosure K`) polarized
   endomorphism of a smooth projective surface in characteristic zero satisfies `FieldDML`
   (and hence `SchemeDML`).
5. More generally, every PCF (or postcritically confined / non-dense critical orbit)
   endomorphism of a smooth (quasi-)projective surface satisfies `FieldDML`, without
   assuming polarization or dominance.
-/

noncomputable section

namespace DML.PCF

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order TopologicalSpace
open IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification DML.Extension DML.Numeric
open scoped TensorProduct

/-- Postcritically finite (PCF): every height-one critical prime is preperiodic. -/
def IsPCF {X : Scheme.{0}} (f : X ⟶ X) : Prop :=
  ∀ x ∈ primes f, ∃ m n : ℕ, m < n ∧ (⇑f)^[m] x = (⇑f)^[n] x

/-- Geometrically PCF: every height-one critical prime over `AlgebraicClosure K` is preperiodic. -/
def IsGeomPCF {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K)
    (f : X ⟶ X) (hf : f ≫ π = π) : Prop :=
  IsPCF (Extension.baseMap π f hf (geomBase K))

section GeomIntegral

/-- Every smooth integral scheme over an algebraically closed field of characteristic zero
is geometrically integral. -/
theorem geometricallyIntegral_of_smooth_integral_isAlgClosed {K : Type} [Field K] [IsAlgClosed K]
    [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) : GeometricallyIntegral π :=
  geom_integral_of_closed π

end GeomIntegral

section PolarizedFinite

private theorem exists_subset_of_finset_cover {α : Type*} [TopologicalSpace α] {ι : Type*} (s : Set α)
    (hs : IsIrreducible s) (F : Finset ι) (t : ι → Set α) (ht : ∀ i ∈ F, IsClosed (t i))
    (hcov : s ⊆ ⋃ i ∈ F, t i) : ∃ i ∈ F, s ⊆ t i := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hs.nonempty
    have := hcov hx
    simp at this
  | @insert a F ha ih =>
    by_cases h1 : s ⊆ t a
    · exact ⟨a, Finset.mem_insert_self a F, h1⟩
    · by_cases h2 : s ⊆ ⋃ i ∈ F, t i
      · obtain ⟨i, hi, h2⟩ := ih (fun j hj => ht j (Finset.mem_insert_of_mem hj)) h2
        exact ⟨i, Finset.mem_insert_of_mem hi, h2⟩
      · exfalso
        obtain ⟨x, hx1, hx2⟩ := hs.isPreirreducible (t a)ᶜ (⋃ i ∈ F, t i)ᶜ
          (ht a (Finset.mem_insert_self a F)).isOpen_compl
          (isClosed_biUnion_finset fun i hi => ht i (Finset.mem_insert_of_mem hi)).isOpen_compl
          (Set.not_subset.mp h1) (Set.not_subset.mp h2)
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hcov hx1)
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact hx2.1 hxj
        · exact hx2.2 (mem_iUnion₂.mpr ⟨j, hj', hxj⟩)

private theorem exists_height_one {Y : Scheme.{0}} {k : Type} [Field k]
    (q : Y ⟶ Sp k) [LocallyOfFiniteType q] [AlgebraicGeometry.IsIntegral Y]
    (hdim : topologicalKrullDim Y = 2) :
    ∃ y : Y, Order.height y = 1 := by
  have hgen : Order.height (genericPoint Y) = 2 := by
    apply WithBot.coe_eq_coe.mp
    exact (Scheme.dim_eq_height (x := genericPoint Y)
      (fun z => genericPoint_specializes z)).symm.trans hdim
  obtain ⟨p, hlast, hlen⟩ := Order.exists_series_of_height_eq_coe (genericPoint Y) hgen
  have h2len : p.length = 2 := hlen
  refine ⟨p ⟨1, by omega⟩, ?_⟩
  have h0 : p ⟨0, by omega⟩ < p ⟨1, by omega⟩ := p.step ⟨0, by omega⟩
  have h2 : p ⟨1, by omega⟩ < p ⟨2, by omega⟩ := p.step ⟨1, by omega⟩
  have hp2 : p ⟨2, by omega⟩ = genericPoint Y := by
    have hfin : (⟨2, by omega⟩ : Fin (p.length + 1)) =
        ⟨p.length, Nat.lt_succ_self _⟩ := Fin.ext h2len.symm
    exact (congrArg p hfin).trans hlast
  rw [hp2] at h2
  have hh1 : Order.height (p ⟨1, by omega⟩) < 2 := by
    have hlt := Order.height_strictMono h2 (q.height_lt_top (p ⟨1, by omega⟩))
    rw [hgen] at hlt
    exact hlt
  have hpos : 0 < Order.height (p ⟨1, by omega⟩) := by
    have h0le : Order.height (p ⟨0, by omega⟩) + 1 ≤ Order.height (p ⟨1, by omega⟩) :=
      Order.height_add_one_le h0
    exact lt_of_lt_of_le (by positivity) h0le
  have hne_top : Order.height (p ⟨1, by omega⟩) ≠ ⊤ :=
    (q.height_lt_top (p ⟨1, by omega⟩)).ne
  rcases hval : Order.height (p ⟨1, by omega⟩) with _ | n
  · exact (hne_top hval).elim
  · rw [hval] at hpos hh1
    have hge1 : 1 ≤ n := Nat.succ_le_of_lt (ENat.natCast_lt_natCast.mp hpos)
    have hle1 : n ≤ 1 := Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hh1)
    have hn : n = 1 := by omega
    exact congrArg (fun k : ℕ => (k : ℕ∞)) hn

private theorem height_one_of_not_closed {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    [AlgebraicGeometry.IsNoetherian Y]
    (hdim : topologicalKrullDim Y ≤ 2) {x : Y} (hnc : ¬ IsClosed ({x} : Set Y))
    (hne : x ≠ genericPoint Y) : Order.height x = 1 := by
  obtain ⟨t, ht_range⟩ := point_test hdim x hnc hne
  have : AlgebraicGeometry.IsIntegral t.C := t.integral
  have : IsClosedImmersion t.i := t.closed
  have hgen_t : Order.height (genericPoint t.C) = 1 := by
    apply WithBot.coe_eq_coe.mp
    exact (Scheme.dim_eq_height (x := genericPoint t.C)
      (fun z => genericPoint_specializes z)).symm.trans t.dim
  obtain ⟨w, hw⟩ := ht_range.ge (subset_closure (mem_singleton x))
  have hw_gen : w = genericPoint t.C := by
    apply t.i.isEmbedding.injective
    rw [hw]
    have h1 : IsGenericPoint (t.i (genericPoint t.C)) (closure {x}) := by
      have h2 := (genericPoint_spec t.C).image t.i.continuous
      rw [Set.image_univ, ht_range, closure_closure] at h2
      exact h2
    exact (h1.eq (show IsGenericPoint x (closure {x}) from rfl)).symm
  rw [← hw, hw_gen, t.i.height_of_isClosedImmersion, hgen_t]

/-- A polarized endomorphism of a smooth projective geometrically integral surface is
automatically dominant. -/
theorem polarized_dominant {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 0 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ))) :
    IsDominant f := by
  have hXint : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  let Ω := AlgebraicClosure K
  let Y : Scheme.{0} := geom π
  let q : Y ⟶ Sp Ω := geomπ π
  let j : Y ⟶ X := geomProj π
  let g : Y ⟶ Y := Extension.baseMap π f hf (geomBase K)
  have sq : IsPullback j q π (geomBase K) := .of_hasPullback ..
  have hgq : g ≫ q = q := Extension.over π f hf (geomBase K)
  have hgj : g ≫ j = j ≫ f := (Extension.square π f hf (geomBase K)).w.symm
  have hqproj : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have : IsAffineHom j := MorphismProperty.of_isPullback sq.flip
    (inferInstance : IsAffineHom (geomBase K))
  have hqint : AlgebraicGeometry.IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton q
  have hYdim : topologicalKrullDim Y = 2 := (Extension.dimension π (geomBase K) j q sq).trans dim
  have hHY : (j.lineMap H).IsAmple := hH.pull_affine j
  have hgpol : (g.lineMap (j.lineMap H)).Isomorphic ((j.lineMap H) ^ (d : ℤ)) := by
    have eq : g.lineMap (j.lineMap H) = j.lineMap (f.lineMap H) := by
      change (g.lineMap.comp j.lineMap) H = _
      rw [← Scheme.Hom.comp_lineMap, hgj, Scheme.Hom.comp_lineMap]; rfl
    rw [eq, ← map_zpow]
    exact hpol.pull j
  suffices hgdom : IsDominant g by
    have : AlgebraicGeometry.Surjective (geomBase K) := ⟨Function.surjective_to_subsingleton _⟩
    have : AlgebraicGeometry.Surjective j := MorphismProperty.of_isPullback sq.flip inferInstance
    have hgen_g : g (genericPoint Y) = genericPoint Y := g.genericPoint_map
    have hgen_f : f (j (genericPoint Y)) = genericPoint X := by
      rw [← Scheme.Hom.comp_apply, ← hgj, Scheme.Hom.comp_apply, hgen_g, j.genericPoint_map]
    refine ⟨fun y => ?_⟩
    have huniv : (univ : Set X) ⊆ closure (range f) := by
      rw [← genericPoint_spec X, ← hgen_f]
      exact closure_mono (singleton_subset_iff.mpr ⟨j (genericPoint Y), rfl⟩)
    exact huniv (mem_univ y)
  by_contra hndom
  have hqproper : IsProper q := hqproj.isProper
  have : AlgebraicGeometry.IsNoetherian Y :=
    OAI.NumberTheory.Vojta.isNoetherian_of_finiteType q
  have hgen_ne : g (genericPoint Y) ≠ genericPoint Y := by
    intro heq
    apply hndom
    refine ⟨fun y => ?_⟩
    have huniv : (univ : Set Y) ⊆ closure (range g) := by
      rw [← genericPoint_spec Y]
      exact closure_mono (singleton_subset_iff.mpr ⟨genericPoint Y, heq⟩)
    exact huniv (mem_univ y)
  have hnot_contracted : ∀ (y : Y), Order.height y = 1 →
      ∀ (p : Y), (∀ z : locus y, g (incl y z) = p) → False := by
    intro y hy p hp
    have h0 : weight (g.lineMap (j.lineMap H)) y = 0 :=
      weight_contracted q hy q g (j.lineMap H) (fun z w => (hp z).trans (hp w).symm)
    have h1 : weight (g.lineMap (j.lineMap H)) y = (d : ℤ) * weight (j.lineMap H) y := by
      rw [weight_congr_prime q hy hgpol, weight_zpow_prime q hy]
    have hpos : 0 < weight (j.lineMap H) y := weight_pos y q hy hHY
    have hpos' : 0 < (d : ℤ) * weight (j.lineMap H) y :=
      mul_pos (Int.natCast_pos.mpr hd) hpos
    omega
  let x := g (genericPoint Y)
  by_cases hxc : IsClosed ({x} : Set Y)
  · obtain ⟨y, hy⟩ := exists_height_one q hYdim
    refine hnot_contracted y hy x (fun z => ?_)
    have hs : x ⤳ g (incl y z) := (genericPoint_specializes (incl y z)).map g.continuous
    exact mem_singleton_iff.mp (hxc.closure_eq ▸ specializes_iff_mem_closure.mp hs)
  · let C := locus x
    let ι : C ⟶ Y := incl x
    have hCproj : IsProjective (ι ≫ q) := by
      have := IsProjective.of_isClosedImmersion ι
      exact IsProjective.comp ι q
    have : IsProper (ι ≫ q) := hCproj.isProper
    have hsub : range g ⊆ closure {x} := by
      rintro _ ⟨z, rfl⟩
      exact ((genericPoint_specializes z).map g.continuous).mem_closed isClosed_closure
        (subset_closure rfl)
    obtain ⟨h, hh⟩ := factor_locus g x hsub
    have hhq : h ≫ ι ≫ q = q := by rw [← Category.assoc, hh, hgq]
    have hprop : IsProper h := by
      have : IsProper (h ≫ ι ≫ q) := by rw [hhq]; exact hqproper
      exact IsProper.of_comp h (ι ≫ q)
    have hnot_fin : ¬ IsFinite h := by
      intro hfin
      have hle := IntegralFibers.dim_le h
      have hCdim : topologicalKrullDim C = 1 :=
        locus_dim x (height_one_of_not_closed hYdim.le hxc hgen_ne)
      rw [hYdim, hCdim] at hle
      exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 1) hle
    have hnot_lqf : ¬ LocallyQuasiFinite h :=
      fun hlqf => hnot_fin (IsFinite.of_isProper_of_locallyQuasiFinite h)
    have hex_w : ∃ w : Y, ¬ h.QuasiFiniteAt w := by
      by_contra! hall
      have htop : h.quasiFiniteLocus = ⊤ := top_unique fun w _ => hall w
      exact hnot_lqf (h.quasiFiniteLocus_eq_top_iff.mp htop)
    obtain ⟨w, hw⟩ := hex_w
    let Q : Set Y := {z | h.QuasiFiniteAt z}
    have hQ_open : IsOpen Q := h.isOpen_quasiFiniteAt
    have hS_cl : IsClosed Qᶜ := hQ_open.isClosed_compl
    have hjac : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace q
    obtain ⟨w₀, hw₀_nqf, hw₀_closed⟩ := hS_cl.exists_closed_singleton ⟨w, hw⟩
    let p := h w₀
    have hp_closed_C : IsClosed ({p} : Set C) := by
      rw [← Set.image_singleton]
      exact h.isClosedMap _ hw₀_closed
    have hgen_notin : genericPoint Y ∉ (⇑h) ⁻¹' {p} := by
      intro hmem
      have hdom_h : IsDominant h := by
        have h1 : h (genericPoint Y) = genericPoint C :=
          ι.isEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hh, locus_generic])
        refine ⟨fun c => ?_⟩
        have huniv : (univ : Set C) ⊆ closure (range h) := by
          rw [← genericPoint_spec C, ← h1]
          exact closure_mono (singleton_subset_iff.mpr ⟨genericPoint Y, rfl⟩)
        exact huniv (mem_univ c)
      have hgp : h (genericPoint Y) = genericPoint C := h.genericPoint_map
      have hpgen : p = genericPoint C := (mem_singleton_iff.mp hmem).symm.trans hgp
      have huniv : (univ : Set C) = {p} := by
        rw [hpgen]
        exact (genericPoint_spec C).symm.trans (hpgen ▸ hp_closed_C.closure_eq)
      have hsubC : Subsingleton C := ⟨fun a b =>
        (mem_singleton_iff.mp (huniv ▸ mem_univ a)).trans
          (mem_singleton_iff.mp (huniv ▸ mem_univ b)).symm⟩
      have h0 : topologicalKrullDim C ≤ 0 := by
        rw [Scheme.topologicalKrullDim_eq C, krullDim_eq_iSup_height]
        refine iSup_le fun z => ?_
        rw [Order.height_eq_zero.mpr (fun b _ => (Subsingleton.elim b z).ge)]
        exact WithBot.coe_le_coe.mpr (le_refl (0 : ℕ∞))
      have hCdim : topologicalKrullDim C = 1 :=
        locus_dim x (height_one_of_not_closed hYdim.le hxc hgen_ne)
      rw [hCdim] at h0
      exact (by decide : ¬ (1 : WithBot ℕ∞) ≤ 0) h0
    have hex_y : ∃ y ∈ (⇑h) ⁻¹' {p}, ¬ IsClosed ({y} : Set Y) := by
      by_contra! hall
      have hclosed_pt : ∀ y ∈ (⇑h) ⁻¹' {p}, IsClosed ({y} : Set Y) := fun y hy => by
        have hy' := hall y hy
        exact isClosed_of_closure_subset fun z hz =>
          mem_singleton_iff.mpr ((specializes_iff_mem_closure.mpr hz).mem_closed hy' rfl)
      let ep : Sp (C.residueField p) ⟶ C := C.fromSpecResidueField p
      have hep_ci : IsClosedImmersion ep :=
        isClosed_singleton_iff_isClosedImmersion.mp hp_closed_C
      let Z : Scheme.{0} := pullback h ep
      let π₁ : Z ⟶ Y := pullback.fst h ep
      have hπ₁_inj : Function.Injective π₁ := π₁.injective
      have hπ₁_prop : IsProper π₁ :=
        MorphismProperty.of_isPullback (IsPullback.of_hasPullback h ep).flip inferInstance
      have hπ₁q_prop : IsProper (π₁ ≫ q) := inferInstance
      have hZnoeth : AlgebraicGeometry.IsNoetherian Z :=
        { LocallyOfFiniteType.isLocallyNoetherian (π₁ ≫ q),
          QuasiCompact.compactSpace_of_compactSpace (π₁ ≫ q) with }
      have hrange : range π₁ = (⇑h) ⁻¹' {p} := by
        rw [Scheme.Pullback.range_fst, Scheme.range_fromSpecResidueField]
      obtain ⟨F, hFfin, hFcl, hFirr, hFuniv⟩ :=
        NoetherianSpace.exists_finite_set_isClosed_irreducible (isClosed_univ (X := Z))
      let _ := hFfin.to_subtype
      have hW_sub : ∀ c : F, Subsingleton (c : Set Z) := by
        intro c
        let B : Closeds Z := ⟨c.val, hFcl c.val c.property⟩
        let W := (Scheme.IdealSheafData.vanishingIdeal B).subscheme
        let ι_W : W ⟶ Z := (Scheme.IdealSheafData.vanishingIdeal B).subschemeι
        have hW_range : range ι_W = c.val := by
          rw [Scheme.IdealSheafData.range_subschemeι,
            Scheme.IdealSheafData.coe_support_vanishingIdeal]
          rfl
        have hWint : AlgebraicGeometry.IsIntegral W :=
          integral_support B (hFirr c.val c.property)
        let ψ : W ⟶ Y := ι_W ≫ π₁
        have hψ_inj : Function.Injective ψ := fun a b hab => ι_W.injective (hπ₁_inj hab)
        have hgen_cl : IsClosed ({genericPoint W} : Set W) := by
          have hpre : ψ ⁻¹' ({ψ (genericPoint W)} : Set Y) = ({genericPoint W} : Set W) := by
            ext u
            simp only [mem_preimage, mem_singleton_iff]
            exact ⟨fun hu => hψ_inj hu, fun hu => congrArg ψ hu⟩
          rw [← hpre]
          exact (hclosed_pt (ψ (genericPoint W)) (hrange.symm ▸ ⟨ι_W (genericPoint W), rfl⟩)).preimage
            ψ.continuous
        have huniv_W : (univ : Set W) = {genericPoint W} :=
          (genericPoint_spec W).symm.trans hgen_cl.closure_eq
        have : Subsingleton W := ⟨fun a b =>
          (mem_singleton_iff.mp (huniv_W ▸ mem_univ a)).trans
            (mem_singleton_iff.mp (huniv_W ▸ mem_univ b)).symm⟩
        exact ⟨fun a b => by
          obtain ⟨ua, hua⟩ := hW_range.ge a.property
          obtain ⟨ub, hub⟩ := hW_range.ge b.property
          have : ua = ub := Subsingleton.elim (α := W) ua ub
          exact Subtype.ext (by rw [← hua, ← hub, this])⟩
      have hz_ex : ∀ c : F, ∃ z : Z, ∀ u ∈ (c : Set Z), u = z := fun c => by
        obtain ⟨z, hz⟩ := (hFirr c.val c.property).nonempty
        refine ⟨z, fun u hu => ?_⟩
        have := hW_sub c
        exact congrArg Subtype.val (Subsingleton.elim (α := (c : Set Z)) ⟨u, hu⟩ ⟨z, hz⟩)
      choose z hz_eq using hz_ex
      have hclosed_all : ∀ u : Z, IsClosed ({u} : Set Z) := by
        intro u
        obtain ⟨V, hVF, huV⟩ := Set.mem_sUnion.mp (hFuniv.symm ▸ mem_univ u)
        have hu : u = z ⟨V, hVF⟩ := hz_eq ⟨V, hVF⟩ u huV
        have _ : Fintype F := hFfin.fintype
        have hzc_cl : ∀ c : F, IsClosed ({z c} : Set Z) := fun c => by
          obtain ⟨z₀, hz₀⟩ := (hFirr c.val c.property).nonempty
          have hc_eq : (c : Set Z) = {z c} := by
            ext u
            exact ⟨fun hu => mem_singleton_iff.mpr (hz_eq c u hu),
              fun hu => (mem_singleton_iff.mp hu) ▸ (hz_eq c z₀ hz₀).symm ▸ hz₀⟩
          rw [← hc_eq]; exact hFcl c.val c.property
        obtain ⟨c, _, hc⟩ := exists_subset_of_finset_cover V (hFirr V hVF)
          (Finset.univ : Finset F) (fun c : F => ({z c} : Set Z))
          (fun c _ => hzc_cl c) (by
            intro v hv
            obtain ⟨W, hWF, hvW⟩ := Set.mem_sUnion.mp (hFuniv.symm ▸ mem_univ v)
            exact mem_iUnion₂.mpr ⟨⟨W, hWF⟩, Finset.mem_univ _,
              mem_singleton_iff.mpr (hz_eq ⟨W, hWF⟩ v hvW)⟩)
        have hzV : z ⟨V, hVF⟩ ∈ V := hu ▸ huV
        have hzcV : z c = z ⟨V, hVF⟩ := (mem_singleton_iff.mp (hc hzV)).symm
        have hVu : V = {u} := by
          rw [hu, ← hzcV]
          exact Subset.antisymm hc (singleton_subset_iff.mpr (hzcV ▸ hzV))
        rw [← hVu]
        exact hFcl V hVF
      have hZfin : (univ : Set Z).Finite := by
        refine (Set.finite_iUnion fun c : F => Set.finite_singleton (z c)).subset ?_
        intro u _
        obtain ⟨V, hVF, huV⟩ := Set.mem_sUnion.mp (hFuniv.symm ▸ mem_univ u)
        exact mem_iUnion.mpr ⟨⟨V, hVF⟩, mem_singleton_iff.mpr (hz_eq ⟨V, hVF⟩ u huV)⟩
      have hopen_all : ∀ u : Z, IsOpen ({u} : Set Z) := by
        intro u
        rw [← isClosed_compl_iff]
        have hcompl : ({u} : Set Z)ᶜ = ⋃ v ∈ ({u}ᶜ : Set Z), ({v} : Set Z) := by
          ext v; simp
        rw [hcompl]
        exact (hZfin.subset (subset_univ _)).isClosed_biUnion (fun v _ => hclosed_all v)
      have hopen_w₀ : IsOpen ({h.asFiber w₀} : Set Z) := hopen_all (h.asFiber w₀)
      exact hw₀_nqf (Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr hopen_w₀)
    obtain ⟨y, hy_mem, hy_not_closed⟩ := hex_y
    have hy_height : Order.height y = 1 :=
      height_one_of_not_closed hYdim.le hy_not_closed (fun heq => hgen_notin (heq ▸ hy_mem))
    refine hnot_contracted y hy_height (ι p) (fun z => ?_)
    have hzy : y ⤳ incl y z := specializes_iff_mem_closure.mpr ((locus_range y).le (mem_range_self z))
    have hcl_hp : IsClosed ((⇑h) ⁻¹' ({p} : Set C)) := hp_closed_C.preimage h.continuous
    have hz_mem : incl y z ∈ (⇑h) ⁻¹' ({p} : Set C) :=
      hcl_hp.closure_subset_iff.mpr (singleton_subset_iff.mpr hy_mem)
        (specializes_iff_mem_closure.mp hzy)
    have hhz : h (incl y z) = p := mem_singleton_iff.mp hz_mem
    rw [← hh, Scheme.Hom.comp_apply, hhz]

/-- A polarized endomorphism of a smooth projective geometrically integral surface is
automatically finite. -/
theorem polarized_finite {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 0 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ))) :
    IsFinite f := by
  have := polarized_dominant π dim f hf hH hd hpol
  exact projective_finite π dim.le f hf

end PolarizedFinite

section GeomFibreIdeal

private theorem isReduced_of_ringEquiv {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) [hred : _root_.IsReduced S] : _root_.IsReduced R :=
  ⟨fun x ⟨n, hn⟩ => e.injective (by
    have h1 : e x ^ n = 0 := by rw [← map_pow, hn, map_zero]
    rw [map_zero]
    exact hred.eq_zero (e x) ⟨n, h1⟩)⟩

private theorem exists_transcendence_basis_finset {K A₀ : Type} [Field K] [CharZero K]
    [CommRing A₀] [IsDomain A₀] [Algebra K A₀] [Algebra.FiniteType K A₀]
    (T₀ : Finset A₀) :
    ∃ s₀ : Finset T₀,
      AlgebraicIndependent K (fun i : s₀ => (i.1.1 : A₀)) ∧
      ∀ a ∈ T₀, IsAlgebraic (Algebra.adjoin K (Set.range fun i : s₀ => (i.1.1 : A₀))) a := by
  classical
  let S : Finset (Finset T₀) :=
    Finset.univ.powerset.filter fun s => AlgebraicIndependent K (fun i : s => (i.1 : A₀))
  have hS_ne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun p q hpq => by
      rw [MvPolynomial.eq_C_of_isEmpty p, MvPolynomial.eq_C_of_isEmpty q]
      have h0 : MvPolynomial.aeval (fun i : (∅ : Finset T₀) => (i.1 : A₀)) (MvPolynomial.C (p.coeff 0)) =
          MvPolynomial.aeval (fun i : (∅ : Finset T₀) => (i.1 : A₀)) (MvPolynomial.C (q.coeff 0)) := by
        rwa [← MvPolynomial.eq_C_of_isEmpty p, ← MvPolynomial.eq_C_of_isEmpty q]
      have h1 : algebraMap K A₀ (p.coeff 0) = algebraMap K A₀ (q.coeff 0) := by
        simpa [AlgHom.commutes] using h0
      exact congrArg MvPolynomial.C (RingHom.injective (algebraMap K A₀) h1)⟩⟩
  obtain ⟨s₀, hs₀S, hs₀_max⟩ := S.exists_max_image Finset.card hS_ne
  have hs₀_ind : AlgebraicIndependent K (fun i : s₀ => (i.1.1 : A₀)) :=
    (Finset.mem_filter.mp hs₀S).2
  refine ⟨s₀, hs₀_ind, fun a ha => ?_⟩
  by_cases has : (⟨a, ha⟩ : T₀) ∈ s₀
  · exact ⟨Polynomial.X - Polynomial.C ⟨a, Algebra.subset_adjoin ⟨⟨⟨a, ha⟩, has⟩, rfl⟩⟩,
      Polynomial.X_sub_C_ne_zero _, by simp⟩
  · have hnot : insert ⟨a, ha⟩ s₀ ∉ S := fun hmem => by
      have hle := hs₀_max (insert ⟨a, ha⟩ s₀) hmem
      have hcard : s₀.card < (insert ⟨a, ha⟩ s₀).card := Finset.card_lt_card (Finset.ssubset_insert has)
      omega
    have htr : ¬ Transcendental (Algebra.adjoin K (Set.range fun i : s₀ => (i.1.1 : A₀))) a := by
      intro htr
      have hind_opt : AlgebraicIndependent K
          (fun i : Option s₀ => Option.elim i a (fun j : s₀ => (j.1.1 : A₀))) :=
        (AlgebraicIndependent.option_iff (R := K) (x := fun i : s₀ => (i.1.1 : A₀)) (a := a)).mpr
          ⟨hs₀_ind, htr⟩
      let e : Option s₀ ≃ (insert ⟨a, ha⟩ s₀ : Finset T₀) :=
        { toFun := fun o => match o with
            | none => ⟨⟨a, ha⟩, Finset.mem_insert_self _ _⟩
            | some j => ⟨j.1, Finset.mem_insert_of_mem j.2⟩
          invFun := fun x => if h : x.1 = ⟨a, ha⟩ then none else
            some ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
          left_inv := fun o => by
            cases o with
            | none => simp
            | some j =>
              have hne : j.1 ≠ ⟨a, ha⟩ := fun heq => has (heq ▸ j.2)
              simp [hne]
          right_inv := fun ⟨x, hx⟩ => by
            by_cases h : x = ⟨a, ha⟩
            · subst h; simp
            · simp [h] }
      have hcomp' : AlgebraicIndependent K ((fun i : Option s₀ =>
          Option.elim i a (fun j : s₀ => (j.1.1 : A₀))) ∘ (⇑e.symm)) :=
        AlgebraicIndependent.comp hind_opt (⇑e.symm) e.symm.injective
      have hfun : (fun i : ↥(insert ⟨a, ha⟩ s₀ : Finset T₀) => (i.1 : A₀)) =
          (fun i : Option s₀ => Option.elim i a (fun j : s₀ => (j.1.1 : A₀))) ∘ (⇑e.symm) := by
        funext ⟨x, hx⟩
        by_cases h : x = ⟨a, ha⟩
        · have he : e.symm ⟨x, hx⟩ = none := by simp [e, h]
          rw [Function.comp_apply, he]
          subst h
          rfl
        · have he : e.symm ⟨x, hx⟩ = some ⟨x, (Finset.mem_insert.mp hx).resolve_left h⟩ := by simp [e, h]
          rw [Function.comp_apply, he]
          rfl
      have hcomp : AlgebraicIndependent K (fun i : ↥(insert ⟨a, ha⟩ s₀ : Finset T₀) => (i.1 : A₀)) :=
        hfun.symm ▸ hcomp'
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hcomp⟩)
    exact not_not.mp htr

private theorem module_finite_of_isAlgebraic_adjoin {K A₀ F₀ E : Type}
    [Field K] [CharZero K] [CommRing A₀] [IsDomain A₀] [Algebra K A₀]
    (R₀ : Subalgebra K A₀)
    [Field F₀] [CharZero F₀] [Algebra R₀ F₀] [IsFractionRing R₀ F₀]
    [Field E] [Algebra A₀ E] [IsFractionRing A₀ E] [Algebra K E] [IsScalarTower K A₀ E]
    [Algebra F₀ E] [IsScalarTower R₀ F₀ E]
    [IsScalarTower R₀ A₀ E]
    (T₀ : Finset A₀) (hT₀ : Algebra.adjoin K (T₀ : Set A₀) = ⊤)
    (hT₀_alg : ∀ a ∈ T₀, IsAlgebraic R₀ a) :
    Module.Finite F₀ E := by
  classical
  let L : IntermediateField F₀ E :=
    IntermediateField.adjoin F₀ (T₀.image (algebraMap A₀ E) : Set E)
  have hL_gen : ∀ t ∈ T₀.image (algebraMap A₀ E), IsIntegral F₀ t := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨p, hp0, hpe⟩ := hT₀_alg a ha
    refine isAlgebraic_iff_isIntegral.mp ⟨p.map (algebraMap R₀ F₀), ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective R₀ F₀)).mpr hp0
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq R₀ F₀ E]
      have hcomp : algebraMap R₀ E = (algebraMap A₀ E).comp (algebraMap R₀ A₀) :=
        IsScalarTower.algebraMap_eq R₀ A₀ E
      rw [hcomp, ← Polynomial.hom_eval₂, show Polynomial.eval₂ (algebraMap R₀ A₀) a p = 0 from hpe, map_zero]
  have hL_fin : FiniteDimensional F₀ L :=
    IntermediateField.finiteDimensional_adjoin (fun t ht => hL_gen t ht)
  have hL_top : L = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A₀) x
    dsimp only at hab
    have hbase : ∀ k : K, algebraMap A₀ E (algebraMap K A₀ k) ∈ L := fun k => by
      have hk : algebraMap A₀ E (algebraMap K A₀ k) =
          algebraMap F₀ E (algebraMap R₀ F₀ (algebraMap K R₀ k)) := by
        rw [← IsScalarTower.algebraMap_apply R₀ F₀ E, ← IsScalarTower.algebraMap_apply K R₀ E,
          IsScalarTower.algebraMap_apply K A₀ E]
      rw [hk]
      exact L.algebraMap_mem (algebraMap R₀ F₀ (algebraMap K R₀ k))
    have haL : algebraMap A₀ E a ∈ L := by
      have ha : a ∈ Algebra.adjoin K (T₀ : Set A₀) := hT₀.symm ▸ Algebra.mem_top
      refine Algebra.adjoin_induction
        (p := fun u _ => algebraMap A₀ E u ∈ L)
        (fun t ht => IntermediateField.subset_adjoin F₀ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ht)))
        hbase
        (fun _ _ _ _ hu hv => by rw [map_add]; exact L.add_mem hu hv)
        (fun _ _ _ _ hu hv => by rw [map_mul]; exact L.mul_mem hu hv)
        ha
    have hbL : (algebraMap A₀ E b.1)⁻¹ ∈ L := by
      have hba : algebraMap A₀ E b.1 ∈ L := by
        have hb : b.1 ∈ Algebra.adjoin K (T₀ : Set A₀) := hT₀.symm ▸ Algebra.mem_top
        refine Algebra.adjoin_induction
          (p := fun u _ => algebraMap A₀ E u ∈ L)
          (fun t ht => IntermediateField.subset_adjoin F₀ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ht)))
          hbase
          (fun _ _ _ _ hu hv => by rw [map_add]; exact L.add_mem hu hv)
          (fun _ _ _ _ hu hv => by rw [map_mul]; exact L.mul_mem hu hv)
          hb
      exact L.inv_mem hba
    have hprod : algebraMap A₀ E a * (algebraMap A₀ E b.1)⁻¹ ∈ L := L.mul_mem haL hbL
    rw [← hab, mul_inv_cancel_right₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2)] at hprod
    exact hprod
  exact Module.Finite.equiv
    ((IntermediateField.equivOfEq hL_top).trans IntermediateField.topEquiv).toLinearEquiv

private theorem isReduced_tensor_of_reduced_artinian {F₀ B E : Type} [Field F₀] [CharZero F₀]
    [CommRing B] [IsArtinianRing B] [IsReduced B] [Algebra F₀ B]
    [Algebra.FormallyUnramified F₀ B] [Algebra.EssFiniteType F₀ B]
    [Field E] [CharZero E] [Algebra F₀ E] [Module.Finite F₀ E]
    [Algebra.FormallyUnramified F₀ E] :
    _root_.IsReduced (B ⊗[F₀] E) := by
  classical
  have hquot : ∀ m : MaximalSpectrum B, _root_.IsReduced ((B ⧸ m.asIdeal) ⊗[F₀] E) := by
    intro m
    have hfu_q : Algebra.FormallyUnramified F₀ (B ⧸ m.asIdeal) :=
      Algebra.FormallyUnramified.quotient m.asIdeal
    have hess_q : Algebra.EssFiniteType F₀ (B ⧸ m.asIdeal) :=
      Algebra.EssFiniteType.of_surjective (Ideal.Quotient.mkₐ F₀ m.asIdeal)
        Ideal.Quotient.mk_surjective
    have hfu_t : Algebra.FormallyUnramified (B ⧸ m.asIdeal) ((B ⧸ m.asIdeal) ⊗[F₀] E) :=
      Algebra.FormallyUnramified.base_change (B := B ⧸ m.asIdeal)
    have hess_t : Algebra.EssFiniteType (B ⧸ m.asIdeal) ((B ⧸ m.asIdeal) ⊗[F₀] E) :=
      Algebra.EssFiniteType.baseChange F₀ E (B ⧸ m.asIdeal)
    let : Field (B ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
    exact Algebra.FormallyUnramified.isReduced_of_field (B ⧸ m.asIdeal) ((B ⧸ m.asIdeal) ⊗[F₀] E)
  have hmax_fin : Finite (MaximalSpectrum B) :=
    Finite.of_injective (fun m : MaximalSpectrum B => (⟨m.asIdeal, m.isMaximal.isPrime⟩ : PrimeSpectrum B))
      (fun a b h => by cases a; cases b; congr; exact congrArg PrimeSpectrum.asIdeal h)
  let : Fintype (MaximalSpectrum B) := Fintype.ofFinite (MaximalSpectrum B)
  have hnil_bot : nilradical B = ⊥ := by
    rw [eq_bot_iff]
    intro b ⟨n, hn⟩
    exact IsReduced.eq_zero _ ⟨n, hn⟩
  have hnil_eq : nilradical B = ⨅ m : MaximalSpectrum B, m.asIdeal := by
    rw [nilradical_eq_sInf]
    ext b
    simp only [Ideal.mem_iInf]
    constructor
    · intro hb m
      exact Ideal.mem_sInf.mp hb (Set.mem_ofPred.mpr
        ((IsArtinianRing.isPrime_iff_isMaximal m.asIdeal).mpr m.isMaximal))
    · intro hb
      refine Ideal.mem_sInf.mpr fun J hJ => ?_
      exact hb ⟨J, (IsArtinianRing.isPrime_iff_isMaximal J).mp hJ⟩
  let φ : B →+* ∀ m : MaximalSpectrum B, B ⧸ m.asIdeal :=
    RingHom.pi fun m => Ideal.Quotient.mk m.asIdeal
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    have hmem : b ∈ ⨅ m : MaximalSpectrum B, m.asIdeal :=
      Ideal.mem_iInf.mpr fun m => (Ideal.Quotient.eq_zero_iff_mem).mp (congrFun hb m)
    rw [← hnil_eq, hnil_bot] at hmem
    exact hmem
  let f : B ⊗[F₀] E →+* (∀ m : MaximalSpectrum B, B ⧸ m.asIdeal) ⊗[F₀] E :=
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom F₀ B _) (AlgHom.id F₀ E)).toRingHom
  have hf_inj : Function.Injective f :=
    Module.Flat.rTensor_preserves_injective_linearMap _ hφ_inj
  let singleQ (m : MaximalSpectrum B) :
      B ⧸ m.asIdeal →ₗ[F₀] ((n : MaximalSpectrum B) → B ⧸ n.asIdeal) :=
    { toFun := fun b n => if h : n = m then h ▸ b else 0
      map_add' := fun b₁ b₂ => funext fun n => by
        by_cases h : n = m
        · subst h; simp
        · simp [h]
      map_smul' := fun r b => funext fun n => by
        by_cases h : n = m
        · subst h; simp
        · simp [h] }
  let g : (∀ m : MaximalSpectrum B, (B ⧸ m.asIdeal) ⊗[F₀] E) →ₗ[F₀]
      ((m : MaximalSpectrum B) → B ⧸ m.asIdeal) ⊗[F₀] E :=
    { toFun := fun x => ∑ m : MaximalSpectrum B, LinearMap.rTensor E (singleQ m) (x m)
      map_add' := fun x y => by simp [Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] }
  let h : ((m : MaximalSpectrum B) → B ⧸ m.asIdeal) ⊗[F₀] E →ₗ[F₀]
      (∀ m : MaximalSpectrum B, (B ⧸ m.asIdeal) ⊗[F₀] E) :=
    LinearMap.pi fun m => LinearMap.rTensor E (LinearMap.proj (R := F₀) m)
  have hhg : ∀ x, h (g x) = x := by
    intro x
    ext m
    simp only [g, h, LinearMap.pi_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
    rw [Finset.sum_eq_single m]
    · induction x m using TensorProduct.inductionOn with
      | tmul b e =>
        have h1 : LinearMap.proj (R := F₀) m (singleQ m b) = b := by simp [singleQ]
        rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, h1]
      | add u v hu hv => simp [hu, hv]
    · intro n _ hnm
      induction x n using TensorProduct.inductionOn with
      | tmul b e =>
        have h1 : LinearMap.proj (R := F₀) m (singleQ n b) = 0 := by simp [singleQ, hnm.symm]
        rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, h1, TensorProduct.zero_tmul]
      | add u v hu hv => simp [hu, hv]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  let ψ : B ⊗[F₀] E →+* ∀ m : MaximalSpectrum B, (B ⧸ m.asIdeal) ⊗[F₀] E :=
    RingHom.pi fun m => (Algebra.TensorProduct.map
      (Ideal.Quotient.mkₐ F₀ m.asIdeal) (AlgHom.id F₀ E)).toRingHom
  have hfgψ : ∀ x, f x = g (ψ x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul b e =>
      simp only [f, g, ψ, LinearMap.coe_mk, AddHom.coe_mk, RingHom.pi_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul,
        IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply,
        LinearMap.rTensor_tmul]
      rw [← TensorProduct.sum_tmul]
      congr 1
      ext k
      simp only [Finset.sum_apply]
      rw [Finset.sum_eq_single k]
      · simp [singleQ]
      · intro m _ hmk
        dsimp only [singleQ, LinearMap.coe_mk, AddHom.coe_mk]
        exact dite_eq_right hmk.symm
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    | add u v hu hv => simp [map_add, hu, hv]
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply hf_inj
    rw [hfgψ x, hx, map_zero, map_zero]
  have hψ_red : _root_.IsReduced (∀ m : MaximalSpectrum B, (B ⧸ m.asIdeal) ⊗[F₀] E) :=
    ⟨fun y ⟨k, hk⟩ => funext fun m => by
      have hm := congrFun hk m
      rw [Pi.pow_apply, Pi.zero_apply] at hm
      exact (hquot m).eq_zero (y m) ⟨k, hm⟩⟩
  refine ⟨fun x ⟨n, hn⟩ => hψ_inj ?_⟩
  have h1 : ψ x ^ n = 0 := by rw [← map_pow, hn, map_zero]
  exact (hψ_red.eq_zero (ψ x) ⟨n, h1⟩).trans (map_zero ψ).symm

private theorem exists_fin_field_factor {K A₀ Ω : Type} [Field K] [CommRing A₀] [Algebra K A₀]
    [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (x : A₀ ⊗[K] Ω) (n : ℕ) (hn : x ^ n = 0) :
    ∃ L : IntermediateField K Ω, Module.Finite K L ∧
      ∃ y : A₀ ⊗[K] L,
        (Algebra.TensorProduct.map (AlgHom.id K A₀) (IsScalarTower.toAlgHom K L Ω)).toRingHom y = x ∧
        y ^ n = 0 := by
  have hgen : ∀ x : A₀ ⊗[K] Ω, ∃ L : IntermediateField K Ω, Module.Finite K L ∧
      ∃ y : A₀ ⊗[K] L,
        (Algebra.TensorProduct.map (AlgHom.id K A₀) (IsScalarTower.toAlgHom K L Ω)).toRingHom y = x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a ω =>
      let L₀ : IntermediateField K Ω := IntermediateField.adjoin K ({ω} : Set Ω)
      have hL₀_int : IsIntegral K ω := Algebra.IsAlgebraic.isAlgebraic ω |>.isIntegral
      have hL₀_fin : Module.Finite K L₀ := IntermediateField.adjoin.finiteDimensional hL₀_int
      exact ⟨L₀, hL₀_fin, a ⊗ₜ[K] ⟨ω, IntermediateField.mem_adjoin_simple_self K ω⟩, rfl⟩
    | add u v hu hv =>
      obtain ⟨L₁, hL₁, y₁, hy₁⟩ := hu
      obtain ⟨L₂, hL₂, y₂, hy₂⟩ := hv
      let L : IntermediateField K Ω := L₁ ⊔ L₂
      let i₁ : L₁ →ₐ[K] L := IntermediateField.inclusion le_sup_left
      let i₂ : L₂ →ₐ[K] L := IntermediateField.inclusion le_sup_right
      have hL_fin : Module.Finite K L := by
        let μ : L₁ ⊗[K] L₂ →ₗ[K] L :=
          TensorProduct.lift (LinearMap.mk₂ K (fun x y => i₁ x * i₂ y)
            (fun x₁ x₂ y => by rw [map_add, add_mul])
            (fun r x y => by rw [map_smul, Algebra.smul_mul_assoc])
            (fun x y₁ y₂ => by rw [map_add, mul_add])
            (fun r x y => by rw [map_smul, Algebra.mul_smul_comm]))
        let S : Subalgebra K L :=
          { carrier := LinearMap.range μ
            mul_mem' := by
              rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
              induction z₁ using TensorProduct.inductionOn with
              | tmul x₁ y₁ =>
                induction z₂ using TensorProduct.inductionOn with
                | tmul x₂ y₂ =>
                  refine ⟨(x₁ * x₂) ⊗ₜ[K] (y₁ * y₂), ?_⟩
                  simp [μ, map_mul, mul_mul_mul_comm]
                | add a b ha hb =>
                  obtain ⟨za, hza⟩ := ha
                  obtain ⟨zb, hzb⟩ := hb
                  exact ⟨za + zb, by rw [map_add, map_add, hza, hzb, mul_add]⟩
              | add a b ha hb =>
                obtain ⟨za, hza⟩ := ha
                obtain ⟨zb, hzb⟩ := hb
                exact ⟨za + zb, by rw [map_add, map_add, hza, hzb, add_mul]⟩
            one_mem' := ⟨1 ⊗ₜ[K] 1, by simp [μ]⟩
            add_mem' := fun {a b} ⟨za, hza⟩ ⟨zb, hzb⟩ => ⟨za + zb, by rw [map_add, hza, hzb]⟩
            zero_mem' := ⟨0, map_zero μ⟩
            algebraMap_mem' := fun k => ⟨(algebraMap K L₁ k) ⊗ₜ[K] 1, by
              simp [μ, Algebra.algebraMap_eq_smul_one]⟩ }
        have hS_fin : Module.Finite K S := by
          have hμ_fin : Module.Finite K (LinearMap.range μ) := inferInstance
          exact Module.Finite.equiv
            ({ toFun := fun x : LinearMap.range μ => (⟨x.1, x.2⟩ : S)
               invFun := fun x : S => (⟨x.1, x.2⟩ : LinearMap.range μ)
               left_inv := fun _ => rfl
               right_inv := fun _ => rfl
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl } : LinearMap.range μ ≃ₗ[K] S)
        have hS_inv : ∀ {z : L}, z ∈ S → z⁻¹ ∈ S := by
          intro z hz
          by_cases hz0 : z = 0
          · subst hz0; rw [inv_zero]; exact S.zero_mem
          · let u : S := ⟨z, hz⟩
            have hu0 : u ≠ 0 := fun h => hz0 (congrArg Subtype.val h)
            have hinj : Function.Injective (LinearMap.mulLeft K u) := fun a b hab => by
              have h1 : u * (a - b) = 0 := by
                rw [mul_sub, sub_eq_zero]
                exact hab
              rcases mul_eq_zero.mp h1 with h | h
              · exact (hu0 h).elim
              · exact sub_eq_zero.mp h
            have hsurj : Function.Surjective (LinearMap.mulLeft K u) :=
              LinearMap.injective_iff_surjective.mp hinj
            obtain ⟨v, hv⟩ := hsurj 1
            have hvz : z * v.1 = 1 := congrArg Subtype.val hv
            rw [inv_eq_of_mul_eq_one_right hvz]
            exact v.2
        let SF : IntermediateField K Ω :=
          { carrier := {z : Ω | ∃ hz : z ∈ L, (⟨z, hz⟩ : L) ∈ S}
            mul_mem' := fun ⟨ha, hSa⟩ ⟨hb, hSb⟩ => ⟨L.mul_mem ha hb, S.mul_mem hSa hSb⟩
            one_mem' := ⟨L.one_mem, S.one_mem⟩
            add_mem' := fun ⟨ha, hSa⟩ ⟨hb, hSb⟩ => ⟨L.add_mem ha hb, S.add_mem hSa hSb⟩
            zero_mem' := ⟨L.zero_mem, S.zero_mem⟩
            algebraMap_mem' := fun k => ⟨L.algebraMap_mem k, S.algebraMap_mem k⟩
            inv_mem' := fun {z} ⟨hz, hSz⟩ => ⟨L.inv_mem hz, hS_inv hSz⟩ }
        have hLS : L ≤ SF := sup_le
          (fun x hx => ⟨(show L₁ ≤ L from le_sup_left) hx, ⟨⟨x, hx⟩ ⊗ₜ[K] 1, by simp [μ]; rfl⟩⟩)
          (fun y hy => ⟨(show L₂ ≤ L from le_sup_right) hy, ⟨1 ⊗ₜ[K] ⟨y, hy⟩, by simp [μ]; rfl⟩⟩)
        have hSF_fin : Module.Finite K SF :=
          Module.Finite.of_injective
            ({ toFun := fun z : SF => (⟨⟨z.1, z.2.1⟩, z.2.2⟩ : S)
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl } : SF →ₗ[K] S)
            (fun a b h => Subtype.ext (congrArg (fun x : S => x.1.1) h))
        have hSFL : SF = L := le_antisymm (fun z hz => hz.1) hLS
        exact hSFL ▸ hSF_fin
      let m₁ : A₀ ⊗[K] L₁ →+* A₀ ⊗[K] L := (Algebra.TensorProduct.map (AlgHom.id K A₀) i₁).toRingHom
      let m₂ : A₀ ⊗[K] L₂ →+* A₀ ⊗[K] L := (Algebra.TensorProduct.map (AlgHom.id K A₀) i₂).toRingHom
      have hcomp₁ : ∀ z : A₀ ⊗[K] L₁,
          (Algebra.TensorProduct.map (AlgHom.id K A₀) (IsScalarTower.toAlgHom K L Ω)).toRingHom (m₁ z) =
          (Algebra.TensorProduct.map (AlgHom.id K A₀) (IsScalarTower.toAlgHom K L₁ Ω)).toRingHom z := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul a l₁ => rfl
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      have hcomp₂ : ∀ z : A₀ ⊗[K] L₂,
          (Algebra.TensorProduct.map (AlgHom.id K A₀) (IsScalarTower.toAlgHom K L Ω)).toRingHom (m₂ z) =
          (Algebra.TensorProduct.map (AlgHom.id K A₀) (IsScalarTower.toAlgHom K L₂ Ω)).toRingHom z := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul a l₂ => rfl
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      exact ⟨L, hL_fin, m₁ y₁ + m₂ y₂, by rw [map_add, hcomp₁ y₁, hcomp₂ y₂, hy₁, hy₂]⟩
  obtain ⟨L, hL_fin, y, hy⟩ := hgen x
  refine ⟨L, hL_fin, y, hy, ?_⟩
  let fLΩ : A₀ ⊗[K] L →+* A₀ ⊗[K] Ω :=
    (Algebra.TensorProduct.map (AlgHom.id K A₀) (IsScalarTower.toAlgHom K L Ω)).toRingHom
  have hfLΩ_inj : Function.Injective fLΩ := by
    have h1 : (fLΩ : A₀ ⊗[K] L → A₀ ⊗[K] Ω) =
        LinearMap.lTensor A₀ (IsScalarTower.toAlgHom K L Ω).toLinearMap := by
      ext z
      induction z using TensorProduct.inductionOn with
      | tmul a l => rfl
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    rw [h1]
    exact Module.Flat.lTensor_preserves_injective_linearMap
      (IsScalarTower.toAlgHom K L Ω).toLinearMap Subtype.val_injective
  apply hfLΩ_inj
  rw [map_pow, map_zero]
  have hyn : fLΩ y ^ n = 0 := by
    rw [show fLΩ y = x from hy]
    exact hn
  exact hyn

private theorem isReduced_fractionRing_of_isAlgebraic_adjoin {K A₀ Ω F₀ E : Type}
    [Field K] [CharZero K] [CommRing A₀] [IsDomain A₀] [Algebra K A₀]
    [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    [Field F₀] [CharZero F₀] [Algebra K F₀]
    [Field E] [CharZero E] [Algebra A₀ E] [IsFractionRing A₀ E] [Algebra K E] [IsScalarTower K A₀ E]
    [Algebra F₀ E] [IsScalarTower K F₀ E] (hE_fin : Module.Finite F₀ E) :
    _root_.IsReduced (A₀ ⊗[K] Ω) := by
  classical
  let fAE : A₀ ⊗[K] Ω →+* E ⊗[K] Ω :=
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom K A₀ E) (AlgHom.id K Ω)).toRingHom
  have hfAE_inj : Function.Injective fAE :=
    Module.Flat.rTensor_preserves_injective_linearMap
      (IsScalarTower.toAlgHom K A₀ E).toLinearMap (IsFractionRing.injective A₀ E)
  have hfx0 : ∀ x : A₀ ⊗[K] Ω, IsNilpotent x → fAE x = 0 := by
    intro x ⟨n, hn⟩
    have hfxn : (fAE x) ^ n = 0 := by rw [← map_pow, hn, map_zero]
    obtain ⟨L, hL_fin, y, hy, hy_pow⟩ := exists_fin_field_factor (K := K) (A₀ := E) (fAE x) n hfxn
    have hEL_red : _root_.IsReduced (E ⊗[K] L) := by
      have hfin : ∀ (L' : Type) [Field L'] [Algebra K L'] [Module.Finite K L'],
          _root_.IsReduced (E ⊗[K] L') := by
        intro L' _ _ _
        let : Algebra.FormallyUnramified K L' := Algebra.FormallyUnramified.of_isSeparable K L'
        let : Algebra.EssFiniteType K L' := inferInstance
        let B := F₀ ⊗[K] L'
        let : Algebra.FormallyUnramified F₀ B := Algebra.FormallyUnramified.base_change (B := F₀)
        let : Algebra.EssFiniteType F₀ B := Algebra.EssFiniteType.baseChange K L' F₀
        let : _root_.IsReduced B := Algebra.FormallyUnramified.isReduced_of_field F₀ B
        let : Module.Finite F₀ B := Module.Finite.base_change K F₀ L'
        let : IsArtinianRing B := isArtinian_of_tower F₀ inferInstance
        let : Algebra.FormallyUnramified F₀ E := Algebra.FormallyUnramified.of_isSeparable F₀ E
        have hBE_red : _root_.IsReduced (B ⊗[F₀] E) :=
          isReduced_tensor_of_reduced_artinian (F₀ := F₀) (B := B) (E := E)
        let eqv : E ⊗[F₀] B ≃+* E ⊗[K] L' :=
          (Algebra.TensorProduct.cancelBaseChange K F₀ F₀ E L').toRingEquiv
        have hEB_red : _root_.IsReduced (E ⊗[F₀] B) :=
          @_root_.isReduced_of_injective (E ⊗[F₀] B) (B ⊗[F₀] E) _ _
            ((E ⊗[F₀] B) ≃+* (B ⊗[F₀] E)) _ _
            (Algebra.TensorProduct.comm F₀ B E).symm.toRingEquiv
            (Algebra.TensorProduct.comm F₀ B E).symm.toRingEquiv.injective hBE_red
        exact @_root_.isReduced_of_injective (E ⊗[K] L') (E ⊗[F₀] B) _ _
            ((E ⊗[K] L') ≃+* (E ⊗[F₀] B)) _ _
            eqv.symm eqv.symm.injective hEB_red
      let : Module.Finite K L := hL_fin
      exact hfin L
    have hy0 : y = 0 := hEL_red.eq_zero y ⟨n, hy_pow⟩
    rw [← hy, hy0, map_zero]
  refine ⟨fun x hx => ?_⟩
  apply hfAE_inj
  rw [hfx0 x hx, map_zero]

private theorem isReduced_of_subalgebra_adjoin {K A₀ Ω : Type} [Field K] [CharZero K]
    [CommRing A₀] [IsDomain A₀] [Algebra K A₀]
    [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (R₀ : Subalgebra K A₀) [Algebra.FiniteType K R₀]
    (T₀ : Finset A₀) (hT₀ : Algebra.adjoin K (T₀ : Set A₀) = ⊤)
    (hT₀_alg : ∀ a ∈ T₀, IsAlgebraic R₀ a) :
    _root_.IsReduced (A₀ ⊗[K] Ω) := by
  let E := FractionRing A₀
  let F₀ := FractionRing R₀
  have : CharZero R₀ := ⟨fun m n h => by
    have h1 : algebraMap K A₀ (m : K) = algebraMap K A₀ (n : K) := by
      rw [map_natCast, map_natCast]
      exact congrArg Subtype.val h
    exact Nat.cast_injective (R := K) (RingHom.injective (algebraMap K A₀) h1)⟩
  have : CharZero F₀ := ⟨fun m n h => by
    have h1 : algebraMap R₀ F₀ (m : R₀) = algebraMap R₀ F₀ (n : R₀) := by
      simpa [map_natCast] using h
    exact Nat.cast_injective (R := R₀) (IsFractionRing.injective R₀ F₀ h1)⟩
  let liftE : R₀ →+* E := (algebraMap A₀ E).comp R₀.val
  let algFE : F₀ →+* E := IsLocalization.lift (M := nonZeroDivisors R₀)
    (g := liftE) (fun y => IsUnit.mk0 (liftE y) (by
      intro h0
      have hy0 : (y : R₀) = 0 :=
        Subtype.ext ((IsFractionRing.injective A₀ E) (h0.trans (map_zero _).symm))
      exact mem_nonZeroDivisors_iff_ne_zero.mp y.2 hy0))
  let : Algebra F₀ E := algFE.toAlgebra
  have : IsScalarTower R₀ F₀ E := IsScalarTower.of_algebraMap_eq (fun r => by
    change liftE r = algFE (algebraMap R₀ F₀ r)
    rw [IsLocalization.lift_eq])
  have hE_fin : Module.Finite F₀ E :=
    module_finite_of_isAlgebraic_adjoin R₀ T₀ hT₀ hT₀_alg
  have : CharZero E := ⟨fun m n h => by
    have h1 : algebraMap K E (m : K) = algebraMap K E (n : K) := by
      simpa [map_natCast] using h
    exact Nat.cast_injective (R := K) (RingHom.injective (algebraMap K E) h1)⟩
  have : IsScalarTower K F₀ E := IsScalarTower.of_algebraMap_eq (fun k => by
    change algebraMap K E k = (algebraMap F₀ E) (algebraMap R₀ F₀ (algebraMap K R₀ k))
    rw [← IsScalarTower.algebraMap_apply R₀ F₀ E, ← IsScalarTower.algebraMap_apply K R₀ E,
      IsScalarTower.algebraMap_apply K A₀ E])
  exact isReduced_fractionRing_of_isAlgebraic_adjoin (Ω := Ω) (F₀ := F₀) (E := E) hE_fin

theorem isReduced_tensor_of_domain {K A₀ Ω : Type} [Field K] [CharZero K]
    [CommRing A₀] [IsDomain A₀] [Algebra K A₀] [Algebra.FiniteType K A₀]
    [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] :
    _root_.IsReduced (A₀ ⊗[K] Ω) := by
  classical
  obtain ⟨T₀, hT₀⟩ := Algebra.FiniteType.out (R := K) (A := A₀)
  obtain ⟨s₀, hs₀_ind, hT₀_alg⟩ := exists_transcendence_basis_finset (K := K) (A₀ := A₀) T₀
  let R₀ := Algebra.adjoin K (Set.range fun i : s₀ => (i.1.1 : A₀))
  have : Algebra.FiniteType K R₀ := by
    refine ⟨⟨s₀.attach.image (fun i =>
      (⟨i.1.1, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : R₀)), ?_⟩⟩
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro y ⟨i, rfl⟩
      exact Algebra.subset_adjoin (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨⟨i, i.2⟩, Finset.mem_attach _ _, rfl⟩))
    · intro k; exact Subalgebra.algebraMap_mem _ k
    · intro u v _ _ hu hv; exact Subalgebra.add_mem _ hu hv
    · intro u v _ _ hu hv; exact Subalgebra.mul_mem _ hu hv
  exact isReduced_of_subalgebra_adjoin (Ω := Ω) R₀ T₀ hT₀ hT₀_alg

private theorem quotient_tensor_reduced {K A Ω : Type} [Field K] [CharZero K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (p₀ : Ideal A) [p₀.IsPrime] :
    _root_.IsReduced ((A ⊗[K] Ω) ⧸ p₀.map (algebraMap A (A ⊗[K] Ω))) := by
  let I : Ideal (A ⊗[K] Ω) := p₀.map (algebraMap A (A ⊗[K] Ω))
  let q : A ⊗[K] Ω →+* (A ⧸ p₀) ⊗[K] Ω :=
    (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K p₀) (AlgHom.id K Ω)).toRingHom
  let fA : A ⧸ p₀ →+* (A ⊗[K] Ω) ⧸ I :=
    Ideal.Quotient.lift p₀ ((Ideal.Quotient.mk I).comp (algebraMap A (A ⊗[K] Ω)))
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))
  let fΩ : Ω →+* (A ⊗[K] Ω) ⧸ I :=
    (Ideal.Quotient.mk I).comp Algebra.TensorProduct.includeRight.toRingHom
  let : Algebra K (A ⧸ p₀) := Ideal.Quotient.algebra K
  let : Algebra K ((A ⊗[K] Ω) ⧸ I) :=
    ((Ideal.Quotient.mk I).comp (algebraMap K (A ⊗[K] Ω))).toAlgebra
  have h1 : ∀ k : K, fA (algebraMap K (A ⧸ p₀) k) = fΩ (algebraMap K Ω k) := fun k => by
    change Ideal.Quotient.mk I (algebraMap A (A ⊗[K] Ω) (algebraMap K A k)) =
      Ideal.Quotient.mk I ((1 : A) ⊗ₜ[K] algebraMap K Ω k)
    rw [← IsScalarTower.algebraMap_apply K A (A ⊗[K] Ω), Algebra.TensorProduct.algebraMap_apply]
    congr 1
    rw [← mul_one (algebraMap K A k), ← Algebra.smul_def, TensorProduct.smul_tmul,
      ← mul_one (algebraMap K Ω k), ← Algebra.smul_def, TensorProduct.tmul_smul]
  have hsmul : ∀ (k : K) (x : (A ⊗[K] Ω) ⧸ I),
      k • x = fA (algebraMap K (A ⧸ p₀) k) * x := fun k x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1' : k • Ideal.Quotient.mk I y = Ideal.Quotient.mk I (k • y) := rfl
    rw [h1', Algebra.smul_def, IsScalarTower.algebraMap_apply K A (A ⊗[K] Ω), map_mul]; rfl
  let β : A ⧸ p₀ →ₗ[K] Ω →ₗ[K] (A ⊗[K] Ω) ⧸ I :=
    LinearMap.mk₂ K (fun b ω => fA b * fΩ ω)
      (fun b₁ b₂ ω => by rw [map_add, add_mul])
      (fun k b ω => by rw [Algebra.smul_def, map_mul, mul_assoc, h1 k, ← h1 k, ← hsmul k])
      (fun b ω₁ ω₂ => by rw [map_add, mul_add])
      (fun k b ω => by rw [Algebra.smul_def, map_mul, mul_left_comm, ← h1 k, ← hsmul k])
  let g_lin : (A ⧸ p₀) ⊗[K] Ω →ₗ[K] (A ⊗[K] Ω) ⧸ I := TensorProduct.lift β
  have hg_mul : ∀ x y : (A ⧸ p₀) ⊗[K] Ω, g_lin (x * y) = g_lin x * g_lin y := by
    intro x y
    induction x using TensorProduct.inductionOn with
    | tmul b₁ ω₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul b₂ ω₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        simp only [g_lin, TensorProduct.lift.tmul, β, LinearMap.mk₂_apply, map_mul]; ring
      | add u v hu hv => simp [map_add, mul_add, hu, hv]
    | add u v hu hv => simp [map_add, add_mul, hu, hv]
  let g : (A ⧸ p₀) ⊗[K] Ω →+* (A ⊗[K] Ω) ⧸ I :=
    { toFun := g_lin
      map_one' := by
        change g_lin (1 ⊗ₜ[K] 1) = 1
        simp only [g_lin, TensorProduct.lift.tmul, β, LinearMap.mk₂_apply, map_one, mul_one]
      map_mul' := hg_mul
      map_zero' := map_zero g_lin
      map_add' := map_add g_lin }
  have hgq : ∀ x : A ⊗[K] Ω, g (q x) = Ideal.Quotient.mk I x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a ω =>
      change fA (Ideal.Quotient.mk p₀ a) * fΩ ω = Ideal.Quotient.mk I (a ⊗ₜ[K] ω)
      have hfa : fA (Ideal.Quotient.mk p₀ a) = Ideal.Quotient.mk I (a ⊗ₜ[K] 1) := by
        change Ideal.Quotient.mk I (algebraMap A (A ⊗[K] Ω) a) = _
        rw [Algebra.TensorProduct.algebraMap_apply]; rfl
      have hfω : fΩ ω = Ideal.Quotient.mk I ((1 : A) ⊗ₜ[K] ω) := rfl
      rw [hfa, hfω, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  have hq_surj : Function.Surjective q := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul b ω =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := p₀) b
      exact ⟨a ⊗ₜ[K] ω, rfl⟩
    | add u v hu hv =>
      obtain ⟨x, rfl⟩ := hu; obtain ⟨y, rfl⟩ := hv; exact ⟨x + y, map_add q x y⟩
  have hker : RingHom.ker q = I := by
    apply le_antisymm
    · intro x hx
      have h0 : Ideal.Quotient.mk I x = 0 := by
        rw [← hgq x, show q x = 0 from hx, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change q (a ⊗ₜ[K] 1) = 0
      simp only [q, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul,
        Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply, Ideal.Quotient.eq_zero_iff_mem.mpr ha,
        TensorProduct.zero_tmul]
  have : IsDomain (A ⧸ p₀) := Ideal.Quotient.isDomain p₀
  have : Algebra.FiniteType K (A ⧸ p₀) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K p₀) Ideal.Quotient.mk_surjective
  have hred : _root_.IsReduced ((A ⧸ p₀) ⊗[K] Ω) :=
    isReduced_tensor_of_domain (K := K) (A₀ := A ⧸ p₀) (Ω := Ω)
  let eqv : (A ⊗[K] Ω) ⧸ I ≃+* (A ⧸ p₀) ⊗[K] Ω :=
    (Ideal.quotientEquiv I (RingHom.ker q) (RingEquiv.refl (A ⊗[K] Ω))
      (by rw [hker]; ext y; simp)).trans (RingHom.quotientKerEquivOfSurjective hq_surj)
  exact isReduced_of_ringEquiv eqv

private theorem quotient_localization_reduced {B : Type} [CommRing B]
    (I P : Ideal B) [P.IsPrime] (hIP : I ≤ P)
    (hred : _root_.IsReduced (B ⧸ I)) :
    _root_.IsReduced (Localization.AtPrime P ⧸
      I.map (algebraMap B (Localization.AtPrime P))) := by
  obtain ⟨Q, hQ_eq⟩ : ∃ Q : Ideal (B ⧸ I), Q = P.map (Ideal.Quotient.mk I) := ⟨_, rfl⟩
  have hP_prime : P.IsPrime := inferInstance
  have hQ_prime : Q.IsPrime := by
    refine ⟨fun htop => hP_prime.ne_top ?_, fun {x y} hxy => ?_⟩
    · have h1Q : (1 : B ⧸ I) ∈ P.map (Ideal.Quotient.mk I) :=
        hQ_eq ▸ (Ideal.eq_top_iff_one (I := Q)).mp htop
      obtain ⟨a, haP, ha1⟩ :=
        (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h1Q
      have h1 : 1 - a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, ha1, sub_self])
      exact (Ideal.eq_top_iff_one (I := P)).mpr (by simpa using P.add_mem haP (hIP h1))
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hxy' : Ideal.Quotient.mk I a * Ideal.Quotient.mk I b ∈ P.map (Ideal.Quotient.mk I) :=
        hQ_eq ▸ (by rw [← map_mul]; exact hxy)
      obtain ⟨c, hcP, hc_eq⟩ :=
        (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hxy'
      have hsub : a * b - c ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_mul, hc_eq, sub_self])
      rcases hP_prime.mem_or_mem (by simpa using P.add_mem (hIP hsub) hcP) with ha | hb
      · exact Or.inl (hQ_eq ▸ Ideal.mem_map_of_mem _ ha)
      · exact Or.inr (hQ_eq ▸ Ideal.mem_map_of_mem _ hb)
  let f : Localization.AtPrime P →+* Localization.AtPrime Q :=
    IsLocalization.lift (M := P.primeCompl)
      (g := (algebraMap (B ⧸ I) (Localization.AtPrime Q)).comp (Ideal.Quotient.mk I))
      (fun s => IsLocalization.map_units (M := Q.primeCompl) (S := Localization.AtPrime Q)
        ⟨Ideal.Quotient.mk I s.1, fun hmem => by
          obtain ⟨a, haP, ha_eq⟩ :=
            (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp (hQ_eq ▸ hmem)
          have h1 : s.1 - a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, ha_eq, sub_self])
          have hmem : s.1 - a + a ∈ P := add_mem (hIP h1) haP
          rw [sub_add_cancel] at hmem
          exact s.2 hmem⟩)
  let g₀ : B ⧸ I →+* Localization.AtPrime P ⧸ I.map (algebraMap B (Localization.AtPrime P)) :=
    Ideal.Quotient.lift I
      ((Ideal.Quotient.mk (I.map (algebraMap B (Localization.AtPrime P)))).comp
        (algebraMap B (Localization.AtPrime P)))
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))
  let g : Localization.AtPrime Q →+*
      Localization.AtPrime P ⧸ I.map (algebraMap B (Localization.AtPrime P)) :=
    IsLocalization.lift (M := Q.primeCompl) (g := g₀) (fun t => by
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := I) t.1
      have hbP : b ∉ P := fun h => t.2 (hb ▸ hQ_eq ▸ Ideal.mem_map_of_mem _ h)
      have hgb : g₀ t.1 = Ideal.Quotient.mk _ (algebraMap B (Localization.AtPrime P) b) := by
        rw [← hb]; rfl
      rw [hgb]
      exact (IsLocalization.map_units (M := P.primeCompl) (S := Localization.AtPrime P)
        ⟨b, hbP⟩).map _)
  let f' : (Localization.AtPrime P ⧸ I.map (algebraMap B (Localization.AtPrime P))) →+*
      Localization.AtPrime Q :=
    Ideal.Quotient.lift _ f (fun x hx => by
      have hle : I.map (algebraMap B (Localization.AtPrime P)) ≤ RingHom.ker f := by
        rw [Ideal.map_le_iff_le_comap]
        intro a ha
        change f (algebraMap B _ a) = 0
        rw [IsLocalization.lift_eq]
        simp [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact hle hx)
  have hfg : ∀ x : Localization.AtPrime Q, f' (g x) = x := by
    intro x
    have hcomp : f'.comp g = RingHom.id (Localization.AtPrime Q) := by
      apply IsLocalization.ringHom_ext Q.primeCompl
      apply RingHom.ext
      intro b
      obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) b
      change f' (g (algebraMap (B ⧸ I) _ (Ideal.Quotient.mk I b₀))) =
        algebraMap (B ⧸ I) (Localization.AtPrime Q) (Ideal.Quotient.mk I b₀)
      rw [IsLocalization.lift_eq]
      change f' (Ideal.Quotient.mk _ (algebraMap B _ b₀)) = _
      exact IsLocalization.lift_eq _ b₀
    exact congrArg (fun φ : Localization.AtPrime Q →+* Localization.AtPrime Q => φ x) hcomp
  have hgf : ∀ x : (Localization.AtPrime P ⧸ I.map (algebraMap B (Localization.AtPrime P))),
      g (f' x) = x := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
    have hfb : f' (Ideal.Quotient.mk _ (algebraMap B _ b)) =
        algebraMap (B ⧸ I) (Localization.AtPrime Q) (Ideal.Quotient.mk I b) :=
      IsLocalization.lift_eq _ b
    have hfs : f' (Ideal.Quotient.mk _ (algebraMap B _ s.1)) =
        algebraMap (B ⧸ I) (Localization.AtPrime Q) (Ideal.Quotient.mk I s.1) :=
      IsLocalization.lift_eq _ s.1
    have hs_unit : IsUnit (f' (Ideal.Quotient.mk _ (algebraMap B _ s.1))) := by
      rw [hfs]
      exact IsLocalization.map_units (M := Q.primeCompl) (S := Localization.AtPrime Q)
        ⟨Ideal.Quotient.mk I s.1, fun hmem => by
          obtain ⟨a, haP, ha_eq⟩ :=
            (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp (hQ_eq ▸ hmem)
          have h1 : s.1 - a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, ha_eq, sub_self])
          have hmem' : s.1 - a + a ∈ P := add_mem (hIP h1) haP
          rw [sub_add_cancel] at hmem'
          exact s.2 hmem'⟩
    have hgs_unit : IsUnit (g (f' (Ideal.Quotient.mk _ (algebraMap B _ s.1)))) := hs_unit.map g
    have hgb : g (f' (Ideal.Quotient.mk _ (algebraMap B _ b))) =
        Ideal.Quotient.mk _ (algebraMap B _ b) := by rw [hfb, IsLocalization.lift_eq]; rfl
    have hgs_eq : g (f' (Ideal.Quotient.mk _ (algebraMap B _ s.1))) =
        Ideal.Quotient.mk _ (algebraMap B _ s.1) := by rw [hfs, IsLocalization.lift_eq]; rfl
    have h1 : g (f' (Ideal.Quotient.mk _ (IsLocalization.mk' _ b s))) *
        g (f' (Ideal.Quotient.mk _ (algebraMap B _ s.1))) =
        g (f' (Ideal.Quotient.mk _ (IsLocalization.mk' _ b s * algebraMap B _ s.1))) := by
      rw [map_mul, map_mul, map_mul]
    have hmk_spec : IsLocalization.mk' (Localization.AtPrime P) b s *
        algebraMap B (Localization.AtPrime P) s.1 =
        algebraMap B (Localization.AtPrime P) b := by
      rw [mul_comm]; exact IsLocalization.mk'_spec' (Localization.AtPrime P) b s
    have h2 : Ideal.Quotient.mk (I.map (algebraMap B (Localization.AtPrime P)))
        (algebraMap B (Localization.AtPrime P) b) =
        Ideal.Quotient.mk (I.map (algebraMap B (Localization.AtPrime P)))
        (IsLocalization.mk' (Localization.AtPrime P) b s * algebraMap B (Localization.AtPrime P) s.1) :=
      congrArg _ hmk_spec.symm
    have hmul_eq : g (f' (Ideal.Quotient.mk _ (IsLocalization.mk' _ b s))) *
        Ideal.Quotient.mk _ (algebraMap B _ s.1) =
        Ideal.Quotient.mk _ (IsLocalization.mk' _ b s) *
          Ideal.Quotient.mk _ (algebraMap B _ s.1) :=
      calc g (f' (Ideal.Quotient.mk _ (IsLocalization.mk' _ b s))) *
            Ideal.Quotient.mk _ (algebraMap B _ s.1)
          = g (f' (Ideal.Quotient.mk _ (IsLocalization.mk' _ b s))) *
            g (f' (Ideal.Quotient.mk _ (algebraMap B _ s.1))) := by rw [hgs_eq]
        _ = g (f' (Ideal.Quotient.mk _ (IsLocalization.mk' _ b s * algebraMap B _ s.1))) := h1
        _ = Ideal.Quotient.mk _ (algebraMap B _ b) := by rw [hmk_spec, hgb]
        _ = Ideal.Quotient.mk _ (IsLocalization.mk' _ b s * algebraMap B _ s.1) := h2
        _ = Ideal.Quotient.mk _ (IsLocalization.mk' _ b s) *
            Ideal.Quotient.mk _ (algebraMap B _ s.1) := by rw [map_mul]
    dsimp only
    exact hgs_unit.mul_right_cancel (by rw [hgs_eq]; exact hmul_eq)
  let eqv : (Localization.AtPrime P ⧸ I.map (algebraMap B (Localization.AtPrime P))) ≃+*
      Localization.AtPrime Q :=
    RingEquiv.ofRingHom f' g (RingHom.ext hfg) (RingHom.ext hgf)
  have hred_loc : _root_.IsReduced (Localization.AtPrime Q) := by
    refine ⟨fun x ⟨n, hn⟩ => ?_⟩
    rcases n with _ | n
    · rw [pow_zero] at hn; exact (one_ne_zero hn).elim
    · obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl x
      dsimp only at hn
      have hpow : algebraMap (B ⧸ I) (Localization.AtPrime Q) (a ^ (n + 1)) = 0 := by
        have hmk : IsLocalization.mk' (Localization.AtPrime Q) a s *
            (IsLocalization.map_units (M := Q.primeCompl) (S := Localization.AtPrime Q) s).unit =
            algebraMap (B ⧸ I) (Localization.AtPrime Q) a :=
          IsLocalization.mk'_spec (Localization.AtPrime Q) a s
        have h1 : (algebraMap (B ⧸ I) (Localization.AtPrime Q) a) ^ (n + 1) = 0 := by
          rw [← hmk, mul_pow, hn, zero_mul]
        rw [map_pow]; exact h1
      have hmk1 : IsLocalization.mk' (Localization.AtPrime Q) (a ^ (n + 1)) (1 : Q.primeCompl) = 0 :=
        (IsLocalization.mk'_one (S := Localization.AtPrime Q) (M := Q.primeCompl) (a ^ (n + 1))).trans hpow
      obtain ⟨t, ht⟩ :=
        (IsLocalization.mk'_eq_zero_iff (R := B ⧸ I) (S := Localization.AtPrime Q)
          (M := Q.primeCompl) (x := a ^ (n + 1)) (1 : Q.primeCompl)).mp hmk1
      have hta_pow : (t.1 * a) ^ (n + 1) = 0 := by
        calc (t.1 * a) ^ (n + 1) = t.1 ^ n * (t.1 * a ^ (n + 1)) := by
              rw [mul_pow, pow_succ, mul_assoc]
          _ = 0 := by rw [ht, mul_zero]
      have hta : t.1 * a = 0 := hred.eq_zero (t.1 * a) ⟨n + 1, hta_pow⟩
      rw [IsLocalization.mk'_eq_zero_iff (R := B ⧸ I) (S := Localization.AtPrime Q)
        (M := Q.primeCompl)]
      exact ⟨t, hta⟩
  exact isReduced_of_ringEquiv eqv

private theorem isAffineOpen_preimage_tensor {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) {Y : Scheme.{0}} (q : Y ⟶ Sp (AlgebraicClosure K))
    (j : Y ⟶ X) (sq : IsPullback j q π (geomBase K))
    (U : X.Opens) (hU : IsAffineOpen U) :
    let : Algebra K Γ(X, U) :=
      ((π.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra
    ∃ eB : Γ(Y, j ⁻¹ᵁ U) ≃+* (Γ(X, U) ⊗[K] AlgebraicClosure K),
      ∀ a : Γ(X, U), eB ((j.appLE U (j ⁻¹ᵁ U) le_rfl) a) = a ⊗ₜ[K] 1 := by
  have : IsIntegralHom (geomBase K) := IsIntegralHom.SpecMap_iff.mpr
    (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral K (AlgebraicClosure K)))
  have : IsIntegralHom j := MorphismProperty.of_isPullback sq.flip inferInstance
  let : Algebra K Γ(X, U) :=
    ((π.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra
  let V : Y.Opens := j ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage j
  let Ω := AlgebraicClosure K
  let A := Γ(X, U)
  let B := Γ(Y, V)
  let jVU : (V : Scheme) ⟶ (U : Scheme) := j.resLE U V le_rfl
  have hjVU : jVU ≫ U.ι = V.ι ≫ j := j.resLE_comp_ι le_rfl
  have hw : jVU ≫ U.ι ≫ π = (V.ι ≫ q) ≫ geomBase K := by
    rw [← Category.assoc, hjVU, Category.assoc, sq.w, Category.assoc]
  have pbVU : IsPullback jVU (V.ι ≫ q) (U.ι ≫ π) (geomBase K) := by
    have hex : ∀ s : PullbackCone (U.ι ≫ π) (geomBase K), ∃ m : s.pt ⟶ V,
        m ≫ jVU = s.fst ∧ m ≫ V.ι ≫ q = s.snd := fun s => by
      have h1 : sq.lift (s.fst ≫ U.ι) s.snd (by rw [Category.assoc, s.condition]) ≫ j =
          s.fst ≫ U.ι := sq.lift_fst ..
      have hmem : Set.range (sq.lift (s.fst ≫ U.ι) s.snd (by rw [Category.assoc, s.condition])) ⊆
          Set.range V.ι := by
        rintro y ⟨t, rfl⟩
        have hjt : j ((sq.lift (s.fst ≫ U.ι) s.snd (by rw [Category.assoc, s.condition])) t) =
            U.ι (s.fst t) := congrArg (fun φ : s.pt ⟶ X => φ t) h1
        refine ⟨⟨_, ?_⟩, rfl⟩
        change j ((sq.lift (s.fst ≫ U.ι) s.snd (by rw [Category.assoc, s.condition])) t) ∈ U
        rw [hjt]; exact (s.fst t).2
      let m : s.pt ⟶ V := IsOpenImmersion.lift V.ι
        (sq.lift (s.fst ≫ U.ι) s.snd (by rw [Category.assoc, s.condition])) hmem
      have hm : m ≫ V.ι = sq.lift (s.fst ≫ U.ι) s.snd (by rw [Category.assoc, s.condition]) :=
        IsOpenImmersion.lift_fac V.ι _ hmem
      refine ⟨m, ?_, ?_⟩
      · rw [← cancel_mono U.ι, Category.assoc, hjVU, ← Category.assoc, hm]
        exact sq.lift_fst ..
      · rw [← Category.assoc, hm]; exact sq.lift_snd ..
    choose lift hl₁ hl₂ using hex
    exact IsPullback.of_isLimit (c := PullbackCone.mk jVU (V.ι ≫ q) hw)
      (PullbackCone.IsLimit.mk hw lift hl₁ hl₂ fun s m hm₁ hm₂ =>
        (cancel_mono V.ι).mp (sq.hom_ext
          (calc (m ≫ V.ι) ≫ j = m ≫ (jVU ≫ U.ι) := by rw [Category.assoc, ← hjVU]
            _ = (m ≫ jVU) ≫ U.ι := by rw [← Category.assoc]
            _ = s.fst ≫ U.ι := by rw [hm₁]
            _ = (lift s ≫ jVU) ≫ U.ι := by rw [hl₁]
            _ = (lift s ≫ V.ι) ≫ j := by simp only [Category.assoc, hjVU])
          (calc (m ≫ V.ι) ≫ q = m ≫ V.ι ≫ q := by rw [Category.assoc]
            _ = s.snd := hm₂
            _ = lift s ≫ V.ι ≫ q := (hl₂ s).symm
            _ = (lift s ≫ V.ι) ≫ q := by rw [← Category.assoc])))
  have hU_π : hU.isoSpec.hom ≫ Spec.map (π.appLE ⊤ U le_top) =
      (U.ι ≫ π) ≫ (Sp K).isoSpec.hom := by
    have h1 : hU.isoSpec.hom ≫ hU.fromSpec = U.ι := by
      rw [IsAffineOpen.fromSpec, ← Category.assoc, hU.isoSpec.hom_inv_id, Category.id_comp]
    have h2 : hU.fromSpec ≫ π = Spec.map (π.appLE ⊤ U le_top) ≫ (Sp K).isoSpec.inv :=
      (IsAffineOpen.fromSpec_top (X := Sp K)) ▸
        (IsAffineOpen.SpecMap_appLE_fromSpec π (isAffineOpen_top (Sp K)) hU le_top).symm
    calc hU.isoSpec.hom ≫ Spec.map (π.appLE ⊤ U le_top)
        = hU.isoSpec.hom ≫ (Spec.map (π.appLE ⊤ U le_top) ≫ (Sp K).isoSpec.inv) ≫ (Sp K).isoSpec.hom := by
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = hU.isoSpec.hom ≫ (hU.fromSpec ≫ π) ≫ (Sp K).isoSpec.hom := by rw [← h2]
      _ = (U.ι ≫ π) ≫ (Sp K).isoSpec.hom := by rw [← Category.assoc, ← Category.assoc, h1, Category.assoc]
  have hV_q : hV.isoSpec.hom ≫ Spec.map (q.appLE ⊤ V le_top) =
      (V.ι ≫ q) ≫ (Sp Ω).isoSpec.hom := by
    have h1 : hV.isoSpec.hom ≫ hV.fromSpec = V.ι := by
      rw [IsAffineOpen.fromSpec, ← Category.assoc, hV.isoSpec.hom_inv_id, Category.id_comp]
    have h2 : hV.fromSpec ≫ q = Spec.map (q.appLE ⊤ V le_top) ≫ (Sp Ω).isoSpec.inv :=
      (IsAffineOpen.fromSpec_top (X := Sp Ω)) ▸
        (IsAffineOpen.SpecMap_appLE_fromSpec q (isAffineOpen_top (Sp Ω)) hV le_top).symm
    calc hV.isoSpec.hom ≫ Spec.map (q.appLE ⊤ V le_top)
        = hV.isoSpec.hom ≫ (Spec.map (q.appLE ⊤ V le_top) ≫ (Sp Ω).isoSpec.inv) ≫ (Sp Ω).isoSpec.hom := by
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = hV.isoSpec.hom ≫ (hV.fromSpec ≫ q) ≫ (Sp Ω).isoSpec.hom := by rw [← h2]
      _ = (V.ι ≫ q) ≫ (Sp Ω).isoSpec.hom := by rw [← Category.assoc, ← Category.assoc, h1, Category.assoc]
  have hV_j : hV.isoSpec.hom ≫ Spec.map (j.appLE U V le_rfl) = jVU ≫ hU.isoSpec.hom := by
    rw [hV.isoSpec_hom, hU.isoSpec_hom]
    exact Scheme.Opens.toSpecΓ_SpecMap_appLE j U V le_rfl
  let f_base : Spec Γ(Sp Ω, ⊤) ⟶ Spec Γ(Sp K, ⊤) :=
    (Sp Ω).isoSpec.inv ≫ geomBase K ≫ (Sp K).isoSpec.hom
  let fKΩ : Γ(Sp K, ⊤) ⟶ Γ(Sp Ω, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫ CommRingCat.ofHom (algebraMap K Ω) ≫
      (Scheme.ΓSpecIso (CommRingCat.of Ω)).inv
  have hinvΩ : (Sp Ω).isoSpec.inv = Spec.map (Scheme.ΓSpecIso (CommRingCat.of Ω)).inv :=
    Scheme.isoSpec_Spec_inv (CommRingCat.of Ω)
  have hhomΩ : (Sp Ω).isoSpec.hom = Spec.map (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom := by
    rw [← cancel_mono (Sp Ω).isoSpec.inv, Iso.hom_inv_id, hinvΩ, ← Spec.map_comp,
      CategoryTheory.Iso.inv_hom_id, Spec.map_id]
  have hinvK : (Sp K).isoSpec.inv = Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv :=
    Scheme.isoSpec_Spec_inv (CommRingCat.of K)
  have hhomK : (Sp K).isoSpec.hom = Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom := by
    rw [← cancel_mono (Sp K).isoSpec.inv, Iso.hom_inv_id, hinvK, ← Spec.map_comp,
      CategoryTheory.Iso.inv_hom_id, Spec.map_id]
  have hbase : f_base = Spec.map fKΩ := by
    dsimp [f_base, geomBase, Sp.map, fKΩ]
    rw [hinvΩ, hhomK, ← Spec.map_comp, ← Spec.map_comp]; rfl
  have pb_spec0 : IsPullback
      (Spec.map (j.appLE U V le_rfl))
      (Spec.map (q.appLE ⊤ V le_top))
      (Spec.map (π.appLE ⊤ U le_top))
      f_base :=
    IsPullback.of_iso pbVU hV.isoSpec hU.isoSpec (Sp Ω).isoSpec (Sp K).isoSpec
      hV_j.symm hV_q.symm hU_π.symm
      (by dsimp [f_base]; rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp])
  have pb_spec : IsPullback
      (Spec.map (j.appLE U V le_rfl))
      (Spec.map (q.appLE ⊤ V le_top))
      (Spec.map (π.appLE ⊤ U le_top))
      (Spec.map fKΩ) := hbase ▸ pb_spec0
  let ePull : pullback (Spec.map (π.appLE ⊤ U le_top)) (Spec.map fKΩ) ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap K A)))
        (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) :=
    { hom := pullback.map _ _ _ _ (𝟙 (Spec A)) (Sp Ω).isoSpec.inv (Sp K).isoSpec.inv
        (by rw [Category.id_comp, hinvK, ← Spec.map_comp]; rfl)
        (by rw [← hbase, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]; rfl)
      inv := pullback.map _ _ _ _ (𝟙 (Spec A)) (Sp Ω).isoSpec.hom (Sp K).isoSpec.hom
        (by
          change Spec.map (CommRingCat.ofHom (algebraMap K A)) ≫ (Sp K).isoSpec.hom =
            𝟙 (Spec A) ≫ Spec.map (π.appLE ⊤ U le_top)
          rw [Category.id_comp, hhomK, ← Spec.map_comp]
          congr 1; ext x
          change (π.appLE ⊤ U le_top) (((Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫
            (Scheme.ΓSpecIso (CommRingCat.of K)).inv) x) = (π.appLE ⊤ U le_top) x
          rw [CategoryTheory.Iso.hom_inv_id]; rfl)
        (by
          rw [← hbase]
          change Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ (Sp K).isoSpec.hom =
            (Sp Ω).isoSpec.hom ≫ f_base
          dsimp [f_base]
          rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, hhomK, ← Spec.map_comp]
          dsimp [geomBase, Sp.map]; rw [← Spec.map_comp])
      hom_inv_id := by
        apply pullback.hom_ext
        · calc (pullback.map _ _ _ _ (𝟙 (Spec A)) (Sp Ω).isoSpec.inv (Sp K).isoSpec.inv _ _ ≫
                pullback.map _ _ _ _ (𝟙 (Spec A)) (Sp Ω).isoSpec.hom (Sp K).isoSpec.hom _ _) ≫
                pullback.fst (Spec.map (π.appLE ⊤ U le_top)) (Spec.map fKΩ)
            = pullback.map _ _ _ _ (𝟙 (Spec A)) (Sp Ω).isoSpec.inv (Sp K).isoSpec.inv _ _ ≫
                (pullback.fst _ _ ≫ 𝟙 (Spec A)) := by rw [Category.assoc, pullback.lift_fst]
          _ = (pullback.map _ _ _ _ (𝟙 (Spec A)) (Sp Ω).isoSpec.inv (Sp K).isoSpec.inv _ _ ≫
                pullback.fst _ _) ≫ 𝟙 (Spec A) := by rw [← Category.assoc]
          _ = pullback.fst _ _ ≫ 𝟙 (Spec A) ≫ 𝟙 (Spec A) := by rw [pullback.lift_fst, Category.assoc]
          _ = 𝟙 _ ≫ pullback.fst _ _ := by simp
        · calc (pullback.map _ _ _ _ (𝟙 (Spec A)) (Sp Ω).isoSpec.inv (Sp K).isoSpec.inv _ _ ≫
                pullback.map _ _ _ _ (𝟙 (Spec A)) (Sp Ω).isoSpec.hom (Sp K).isoSpec.hom _ _) ≫
                pullback.snd (Spec.map (π.appLE ⊤ U le_top)) (Spec.map fKΩ)
            = pullback.map _ _ _ _ (𝟙 (Spec A)) (Sp Ω).isoSpec.inv (Sp K).isoSpec.inv _ _ ≫
                (pullback.snd _ _ ≫ (Sp Ω).isoSpec.hom) := by rw [Category.assoc, pullback.lift_snd]
          _ = (pullback.map _ _ _ _ (𝟙 (Spec A)) (Sp Ω).isoSpec.inv (Sp K).isoSpec.inv _ _ ≫
                pullback.snd _ _) ≫ (Sp Ω).isoSpec.hom := by rw [← Category.assoc]
          _ = pullback.snd _ _ ≫ (Sp Ω).isoSpec.inv ≫ (Sp Ω).isoSpec.hom := by
                rw [pullback.lift_snd, Category.assoc]
          _ = 𝟙 _ ≫ pullback.snd _ _ := by rw [Iso.inv_hom_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · calc (pullback.map _ _ _ _ (𝟙 (Spec A)) (Sp Ω).isoSpec.hom (Sp K).isoSpec.hom _ _ ≫
                pullback.map _ _ _ _ (𝟙 (Spec A)) (Sp Ω).isoSpec.inv (Sp K).isoSpec.inv _ _) ≫
                pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K A)))
                  (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
            = pullback.map _ _ _ _ (𝟙 (Spec A)) (Sp Ω).isoSpec.hom (Sp K).isoSpec.hom _ _ ≫
                (pullback.fst _ _ ≫ 𝟙 (Spec A)) := by rw [Category.assoc, pullback.lift_fst]
          _ = (pullback.map _ _ _ _ (𝟙 (Spec A)) (Sp Ω).isoSpec.hom (Sp K).isoSpec.hom _ _ ≫
                pullback.fst _ _) ≫ 𝟙 (Spec A) := by rw [← Category.assoc]
          _ = pullback.fst _ _ ≫ 𝟙 (Spec A) ≫ 𝟙 (Spec A) := by rw [pullback.lift_fst, Category.assoc]
          _ = 𝟙 _ ≫ pullback.fst _ _ := by simp
        · calc (pullback.map _ _ _ _ (𝟙 (Spec A)) (Sp Ω).isoSpec.hom (Sp K).isoSpec.hom _ _ ≫
                pullback.map _ _ _ _ (𝟙 (Spec A)) (Sp Ω).isoSpec.inv (Sp K).isoSpec.inv _ _) ≫
                pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K A)))
                  (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
            = pullback.map _ _ _ _ (𝟙 (Spec A)) (Sp Ω).isoSpec.hom (Sp K).isoSpec.hom _ _ ≫
                (pullback.snd _ _ ≫ (Sp Ω).isoSpec.inv) := by rw [Category.assoc, pullback.lift_snd]
          _ = (pullback.map _ _ _ _ (𝟙 (Spec A)) (Sp Ω).isoSpec.hom (Sp K).isoSpec.hom _ _ ≫
                pullback.snd _ _) ≫ (Sp Ω).isoSpec.inv := by rw [← Category.assoc]
          _ = pullback.snd _ _ ≫ (Sp Ω).isoSpec.hom ≫ (Sp Ω).isoSpec.inv := by
                rw [pullback.lift_snd, Category.assoc]
          _ = 𝟙 _ ≫ pullback.snd _ _ := by rw [Iso.hom_inv_id, Category.comp_id, Category.id_comp] }
  let eSpec : Spec B ≅ Spec (CommRingCat.of (A ⊗[K] Ω)) :=
    pb_spec.isoPullback ≪≫ ePull ≪≫ pullbackSpecIso K A Ω
  have heSpec_inv : eSpec.inv ≫ Spec.map (j.appLE U V le_rfl) =
      Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[K] Ω))) := by
    have h1 : eSpec.inv = (pullbackSpecIso K A Ω).inv ≫ ePull.inv ≫ pb_spec.isoPullback.inv := rfl
    rw [h1, Category.assoc, Category.assoc, pb_spec.isoPullback_inv_fst]
    change (pullbackSpecIso K A Ω).inv ≫ ePull.inv ≫ pullback.fst _ _ = _
    have h2 : ePull.inv ≫ pullback.fst (Spec.map (π.appLE ⊤ U le_top)) (Spec.map fKΩ) =
        pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K A)))
          (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) := by
      dsimp [ePull, pullback.map]; rw [pullback.lift_fst]; exact Category.comp_id _
    rw [h2, pullbackSpecIso_inv_fst]
  have heSpec : eSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[K] Ω))) =
      Spec.map (j.appLE U V le_rfl) := by
    rw [← cancel_epi eSpec.inv, Iso.inv_hom_id_assoc, heSpec_inv]
  let eTop : Γ(Spec B, ⊤) ≅ Γ(Spec (CommRingCat.of (A ⊗[K] Ω)), ⊤) :=
    { hom := eSpec.inv.appTop
      inv := eSpec.hom.appTop
      hom_inv_id := by rw [← Scheme.Hom.comp_appTop, eSpec.hom_inv_id, Scheme.Hom.id_appTop]
      inv_hom_id := by rw [← Scheme.Hom.comp_appTop, eSpec.inv_hom_id, Scheme.Hom.id_appTop] }
  let eB : B ≃+* (A ⊗[K] Ω) :=
    ((Scheme.ΓSpecIso B).symm ≪≫ eTop ≪≫
      Scheme.ΓSpecIso (CommRingCat.of (A ⊗[K] Ω))).commRingCatIsoToRingEquiv
  refine ⟨eB, fun a => ?_⟩
  have h3 : (Spec.map (j.appLE U V le_rfl)).appTop ≫ eSpec.inv.appTop =
      (Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[K] Ω)))).appTop := by
    rw [← Scheme.Hom.comp_appTop, heSpec_inv]
  have h4 : (Scheme.ΓSpecIso A).inv ≫ (Spec.map (j.appLE U V le_rfl)).appTop =
      (j.appLE U V le_rfl) ≫ (Scheme.ΓSpecIso B).inv := by
    rw [← cancel_mono (Scheme.ΓSpecIso B).hom, Category.assoc, Category.assoc,
      Scheme.ΓSpecIso_naturality, CategoryTheory.Iso.inv_hom_id_assoc]
    simp [CategoryTheory.Iso.inv_hom_id]
  have h5 : (j.appLE U V le_rfl) ≫ (Scheme.ΓSpecIso B).inv ≫ eSpec.inv.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of (A ⊗[K] Ω))).hom =
      CommRingCat.ofHom (algebraMap (↑Γ(X, U)) (↑Γ(X, U) ⊗[K] AlgebraicClosure K)) := by
    have hnat := Scheme.ΓSpecIso_naturality
      (CommRingCat.ofHom (algebraMap (↑Γ(X, U)) (↑Γ(X, U) ⊗[K] AlgebraicClosure K)))
    calc (j.appLE U V le_rfl) ≫ (Scheme.ΓSpecIso B).inv ≫ eSpec.inv.appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of (↑Γ(X, U) ⊗[K] AlgebraicClosure K))).hom
        = ((j.appLE U V le_rfl) ≫ (Scheme.ΓSpecIso B).inv) ≫ eSpec.inv.appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of (↑Γ(X, U) ⊗[K] AlgebraicClosure K))).hom := by
            rw [Category.assoc]
      _ = ((Scheme.ΓSpecIso A).inv ≫ (Spec.map (j.appLE U V le_rfl)).appTop) ≫
          eSpec.inv.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (↑Γ(X, U) ⊗[K] AlgebraicClosure K))).hom := by
            rw [← h4]
      _ = (Scheme.ΓSpecIso A).inv ≫ ((Spec.map (j.appLE U V le_rfl)).appTop ≫
          eSpec.inv.appTop) ≫ (Scheme.ΓSpecIso (CommRingCat.of (↑Γ(X, U) ⊗[K] AlgebraicClosure K))).hom := by
            simp only [Category.assoc]
      _ = (Scheme.ΓSpecIso A).inv ≫
          (Spec.map (CommRingCat.ofHom (algebraMap (↑Γ(X, U)) (↑Γ(X, U) ⊗[K] AlgebraicClosure K)))).appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of (↑Γ(X, U) ⊗[K] AlgebraicClosure K))).hom := by rw [h3]
      _ = (Scheme.ΓSpecIso A).inv ≫ ((Scheme.ΓSpecIso A).hom ≫
          CommRingCat.ofHom (algebraMap (↑Γ(X, U)) (↑Γ(X, U) ⊗[K] AlgebraicClosure K))) :=
            congrArg _ hnat
      _ = CommRingCat.ofHom (algebraMap (↑Γ(X, U)) (↑Γ(X, U) ⊗[K] AlgebraicClosure K)) :=
          CategoryTheory.Iso.inv_hom_id_assoc (Scheme.ΓSpecIso A) _
  exact congrArg (fun φ : A ⟶ CommRingCat.of (A ⊗[K] Ω) => φ a) h5

private theorem fromSpec_bot_eq_genericPoint {Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Z]
    {W : Z.Opens} (hW : IsAffineOpen W) [IsDomain Γ(Z, W)] (hw : genericPoint Z ∈ W) :
    hW.fromSpec (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Γ(Z, W)) = genericPoint Z := by
  let pbot : PrimeSpectrum Γ(Z, W) := ⟨⊥, Ideal.isPrime_bot⟩
  let wp : W := ⟨hW.fromSpec pbot, hW.range_fromSpec.le ⟨pbot, rfl⟩⟩
  let wg : W := ⟨genericPoint Z, hw⟩
  have hwp_sp : ∀ y : W, wp ⤳ y := fun y => by
    obtain ⟨q, hq⟩ := hW.isoSpec.inv.homeomorph.surjective y
    have hq_val : hW.fromSpec q = y.1 := congrArg Subtype.val hq
    have hpq : pbot ⤳ q := (PrimeSpectrum.le_iff_specializes pbot q).mp bot_le
    have hsp : wp.1 ⤳ y.1 := by
      rw [show wp.1 = hW.fromSpec pbot from rfl, ← hq_val]
      exact hpq.map hW.fromSpec.continuous
    exact (Topology.IsInducing.subtypeVal.specializes_iff (x := wp) (y := y)).mp hsp
  have h2 : IsGenericPoint wp univ := by
    change closure ({wp} : Set W) = univ
    exact Subset.antisymm (subset_univ _) fun y _ => specializes_iff_mem_closure.mp (hwp_sp y)
  have h4 : IsGenericPoint wg univ := by
    change closure ({wg} : Set W) = univ
    refine Subset.antisymm (subset_univ _) fun y _ => ?_
    rw [mem_closure_iff]
    intro O hO hyO
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.mp hO
    exact ⟨wg, show wg.1 ∈ O' from mem_of_mem_nhds
      (genericPoint_specializes y.1 (hO'.mem_nhds hyO) : O' ∈ nhds wg.1), rfl⟩
  exact congrArg Subtype.val (h2.eq h4)

private theorem ideal_eq_maximal_of_height_one {Y : Scheme.{0}}
    {k : Type} [Field k] (q : Y ⟶ Sp k) [IsProjective q] [LocallyOfFiniteType q]
    [AlgebraicGeometry.IsIntegral Y] (hYdim : topologicalKrullDim Y = 2)
    (z : Y) (hz : Order.height z = 1)
    {V : Y.Opens} (hV : IsAffineOpen V) (hzV : z ∈ V)
    [IsDomain Γ(Y, V)]
    [Algebra Γ(Y, V) (Y.Os z)] [IsLocalization.AtPrime (Y.Os z) (hV.primeIdealOf ⟨z, hzV⟩).asIdeal]
    (I : Ideal (Y.Os z)) (hI_ne_bot : I ≠ ⊥)
    (P : Ideal (Y.Os z)) (hP_prime : P.IsPrime) (hfib_le_P : I ≤ P) :
    maximalIdeal (Y.Os z) ≤ P := by
  have : IsProper q := IsProjective.isProper q
  have : AlgebraicGeometry.IsNoetherian Y := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType q
  have hP_le_m : P ≤ maximalIdeal (Y.Os z) := IsLocalRing.le_maximalIdeal hP_prime.ne_top
  by_contra hnot_le
  have hI_le_m : I ≤ maximalIdeal (Y.Os z) := fun y hy =>
    (IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
      hnot_le (le_trans (fun z _ => Ideal.eq_top_of_isUnit_mem I hy hu ▸ Submodule.mem_top)
        hfib_le_P)
  have hP_lt_m : P < maximalIdeal (Y.Os z) :=
    lt_of_le_of_ne hP_le_m (fun heq => hnot_le heq.symm.le)
  let p := hV.primeIdealOf ⟨z, hzV⟩
  let Q : Ideal Γ(Y, V) := P.comap (algebraMap Γ(Y, V) (Y.Os z))
  have hQ_prime : Q.IsPrime := Ideal.comap_isPrime _ P
  have hQ_le_p : Q ≤ p.asIdeal := by
    intro b hb
    by_contra hbp
    have hu : IsUnit (algebraMap Γ(Y, V) (Y.Os z) b) :=
      IsLocalization.map_units (M := p.asIdeal.primeCompl) (S := Y.Os z) ⟨b, hbp⟩
    exact IsLocalRing.notMem_maximalIdeal.mpr hu (hP_le_m hb)
  have hQ_ne_p : Q ≠ p.asIdeal := fun heq => by
    apply hP_lt_m.ne
    refine le_antisymm hP_le_m fun y hy => ?_
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl y
    have hu := IsLocalization.map_units (M := p.asIdeal.primeCompl) (S := Y.Os z) s
    let us : (Y.Os z)ˣ := hu.unit
    have hy' : IsLocalization.mk' (Y.Os z) b s ∈ maximalIdeal (Y.Os z) := hy
    have hb_m : algebraMap Γ(Y, V) (Y.Os z) b ∈ maximalIdeal (Y.Os z) := by
      have hmul : algebraMap Γ(Y, V) (Y.Os z) b * algebraMap Γ(Y, V) (Y.Os z) s.1 ∈ maximalIdeal (Y.Os z) := by
        have h1 : algebraMap Γ(Y, V) (Y.Os z) s.1 * IsLocalization.mk' (Y.Os z) b s ∈ maximalIdeal (Y.Os z) :=
          Ideal.mul_mem_left (maximalIdeal (Y.Os z)) (algebraMap Γ(Y, V) (Y.Os z) s.1) hy'
        have h2 : algebraMap Γ(Y, V) (Y.Os z) b =
            algebraMap Γ(Y, V) (Y.Os z) s.1 * IsLocalization.mk' (Y.Os z) b s :=
          (IsLocalization.mk'_spec' (S := Y.Os z) (x := b) (y := s)).symm
        exact (congrArg (· * algebraMap Γ(Y, V) (Y.Os z) s.1) h2).symm ▸
          Ideal.mul_mem_right (algebraMap Γ(Y, V) (Y.Os z) s.1) (maximalIdeal (Y.Os z)) h1
      exact (IsLocalRing.mem_maximalIdeal _).mpr fun hu_b => by
        obtain ⟨c, hc⟩ := hu_b.exists_right_inv
        have h1 : (1 : Y.Os z) ∈ maximalIdeal (Y.Os z) := by
          have h2 : algebraMap Γ(Y, V) (Y.Os z) b * (us : Y.Os z) *
              (c * ((us⁻¹ : (Y.Os z)ˣ) : Y.Os z)) = 1 := by
            calc algebraMap Γ(Y, V) (Y.Os z) b * (us : Y.Os z) *
                  (c * ((us⁻¹ : (Y.Os z)ˣ) : Y.Os z))
                = (algebraMap Γ(Y, V) (Y.Os z) b * c) *
                  ((us : Y.Os z) * ((us⁻¹ : (Y.Os z)ˣ) : Y.Os z)) := by ring
              _ = 1 * 1 := congrArg₂ (· * ·) hc us.mul_inv
              _ = 1 := mul_one 1
          have h3 : algebraMap Γ(Y, V) (Y.Os z) b * (us : Y.Os z) ∈ maximalIdeal (Y.Os z) := hmul
          exact h2.symm ▸ Ideal.mul_mem_right _ _ h3
        exact IsLocalRing.notMem_maximalIdeal.mpr isUnit_one h1
    have hbP : algebraMap Γ(Y, V) (Y.Os z) b ∈ P := by
      have hb_p : b ∈ p.asIdeal := by
        by_contra hbp
        exact IsLocalRing.notMem_maximalIdeal.mpr
          (IsLocalization.map_units (M := p.asIdeal.primeCompl) (S := Y.Os z) ⟨b, hbp⟩) hb_m
      rw [← heq] at hb_p
      exact hb_p
    have hmk : IsLocalization.mk' (Y.Os z) b s =
        algebraMap Γ(Y, V) (Y.Os z) b * ((us⁻¹ : (Y.Os z)ˣ) : Y.Os z) :=
      hu.mul_left_cancel (calc
        (us : Y.Os z) * IsLocalization.mk' (Y.Os z) b s
          = algebraMap Γ(Y, V) (Y.Os z) b :=
              IsLocalization.mk'_spec' (S := Y.Os z) (x := b) (y := s)
        _ = 1 * algebraMap Γ(Y, V) (Y.Os z) b := (one_mul _).symm
        _ = ((us : Y.Os z) * ((us⁻¹ : (Y.Os z)ˣ) : Y.Os z)) *
              algebraMap Γ(Y, V) (Y.Os z) b := by rw [us.mul_inv]
        _ = (us : Y.Os z) *
              (algebraMap Γ(Y, V) (Y.Os z) b * ((us⁻¹ : (Y.Os z)ˣ) : Y.Os z)) := by ring)
    change IsLocalization.mk' (Y.Os z) b s ∈ P
    rw [hmk]
    exact P.mul_mem_right _ hbP
  have hQ_lt_p : Q < p.asIdeal := lt_of_le_of_ne hQ_le_p hQ_ne_p
  let w : Y := hV.fromSpec ⟨Q, hQ_prime⟩
  have hQ_sp_p : (⟨Q, hQ_prime⟩ : PrimeSpectrum Γ(Y, V)) ⤳ p :=
    (PrimeSpectrum.le_iff_specializes ⟨Q, hQ_prime⟩ p).mp hQ_le_p
  have hw_sp_z : w ⤳ z := by
    have hz_eq : z = hV.fromSpec p := (hV.fromSpec_primeIdealOf ⟨z, hzV⟩).symm
    rw [hz_eq]
    exact hQ_sp_p.map hV.fromSpec.continuous
  have hw_ne_z : w ≠ z := fun heq => by
    have hz_hom : hV.isoSpec.hom ⟨z, hzV⟩ = p := by
      have hp : hV.isoSpec.inv p = ⟨z, hzV⟩ := Subtype.ext (hV.fromSpec_primeIdealOf ⟨z, hzV⟩)
      rw [← hp]
      exact congrArg (fun φ : Spec Γ(Y, V) ⟶ Spec Γ(Y, V) => φ p) hV.isoSpec.inv_hom_id
    have hw_hom : hV.isoSpec.hom ⟨w, hV.range_fromSpec.le ⟨⟨Q, hQ_prime⟩, rfl⟩⟩ = ⟨Q, hQ_prime⟩ := by
      have hq : hV.isoSpec.inv ⟨Q, hQ_prime⟩ = ⟨w, hV.range_fromSpec.le ⟨⟨Q, hQ_prime⟩, rfl⟩⟩ :=
        Subtype.ext rfl
      rw [← hq]
      exact congrArg (fun φ : Spec Γ(Y, V) ⟶ Spec Γ(Y, V) => φ ⟨Q, hQ_prime⟩) hV.isoSpec.inv_hom_id
    have h1 : (⟨Q, hQ_prime⟩ : PrimeSpectrum Γ(Y, V)) = p := by
      have hV_eq : (⟨w, hV.range_fromSpec.le ⟨⟨Q, hQ_prime⟩, rfl⟩⟩ : V) = ⟨z, hzV⟩ :=
        Subtype.ext heq
      rw [← hw_hom, ← hz_hom, hV_eq]
    exact hQ_ne_p (congrArg PrimeSpectrum.asIdeal h1)
  have hz_lt_w : z < w := ⟨hw_sp_z, fun h => hw_ne_z (h.antisymm hw_sp_z).eq.symm⟩
  have hgenY2 : Order.height (genericPoint Y) = 2 := by
    apply WithBot.coe_eq_coe.mp
    exact (Scheme.dim_eq_height (x := genericPoint Y)
      (fun u => genericPoint_specializes u)).symm.trans hYdim
  have hw_ge2 : (2 : ℕ∞) ≤ Order.height w :=
    Order.add_one_le_of_lt (by
      have hlt : Order.height z < Order.height w := Order.height_strictMono hz_lt_w (q.height_lt_top z)
      rwa [hz] at hlt)
  have hw_le2 : Order.height w ≤ 2 :=
    WithBot.coe_le_coe.mp ((Scheme.height_le_dim w).trans_eq hYdim)
  have hw_eq2 : Order.height w = 2 := le_antisymm hw_le2 hw_ge2
  have hw_gen : w = genericPoint Y := by
    have hsp : w ⤳ genericPoint Y := by
      by_contra hnot
      have hlt2 : Order.height w < Order.height (genericPoint Y) :=
        Order.height_strictMono (⟨genericPoint_specializes w, hnot⟩ : w < genericPoint Y)
          (q.height_lt_top w)
      rw [hw_eq2, hgenY2] at hlt2
      exact lt_irrefl _ hlt2
    exact ((genericPoint_specializes w).antisymm hsp).eq.symm
  have hgenV : genericPoint Y ∈ V := by
    have hcl : z ∈ closure ({genericPoint Y} : Set Y) := by
      rw [genericPoint_spec Y]; exact mem_univ z
    obtain ⟨u, huV, hugen⟩ := mem_closure_iff.mp hcl V V.isOpen hzV
    rcases Set.mem_singleton_iff.mp hugen with rfl; exact huV
  have hVfrom_bot : hV.fromSpec (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Γ(Y, V)) = genericPoint Y :=
    fromSpec_bot_eq_genericPoint hV hgenV
  have h2 : (⟨Q, hQ_prime⟩ : PrimeSpectrum Γ(Y, V)) = ⟨⊥, Ideal.isPrime_bot⟩ := by
    have hw_hom : hV.isoSpec.hom ⟨w, hV.range_fromSpec.le ⟨⟨Q, hQ_prime⟩, rfl⟩⟩ = ⟨Q, hQ_prime⟩ := by
      have hq : hV.isoSpec.inv ⟨Q, hQ_prime⟩ = ⟨w, hV.range_fromSpec.le ⟨⟨Q, hQ_prime⟩, rfl⟩⟩ :=
        Subtype.ext rfl
      rw [← hq]
      exact congrArg (fun φ : Spec Γ(Y, V) ⟶ Spec Γ(Y, V) => φ ⟨Q, hQ_prime⟩) hV.isoSpec.inv_hom_id
    have hbot_hom : hV.isoSpec.hom ⟨genericPoint Y, hgenV⟩ = ⟨⊥, Ideal.isPrime_bot⟩ := by
      have hb : hV.isoSpec.inv ⟨⊥, Ideal.isPrime_bot⟩ = ⟨genericPoint Y, hgenV⟩ :=
        Subtype.ext hVfrom_bot
      rw [← hb]
      exact congrArg (fun φ : Spec Γ(Y, V) ⟶ Spec Γ(Y, V) => φ ⟨⊥, Ideal.isPrime_bot⟩)
        hV.isoSpec.inv_hom_id
    have hV_eq : (⟨w, hV.range_fromSpec.le ⟨⟨Q, hQ_prime⟩, rfl⟩⟩ : V) = ⟨genericPoint Y, hgenV⟩ :=
      Subtype.ext hw_gen
    rw [← hw_hom, ← hbot_hom, hV_eq]
  have hQ_bot : Q = ⊥ := congrArg PrimeSpectrum.asIdeal h2
  obtain ⟨x, hx_I, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_ne_bot
  obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl x
  dsimp only at hbs
  have hu := IsLocalization.map_units (M := p.asIdeal.primeCompl) (S := Y.Os z) s
  let us : (Y.Os z)ˣ := hu.unit
  have hbP : algebraMap Γ(Y, V) (Y.Os z) b ∈ P := by
    have hx_P : IsLocalization.mk' (Y.Os z) b s ∈ P := hbs.symm ▸ hfib_le_P hx_I
    have hmul : IsLocalization.mk' (Y.Os z) b s * (us : Y.Os z) ∈ P :=
      P.mul_mem_right (us : Y.Os z) hx_P
    have hspec : IsLocalization.mk' (Y.Os z) b s * (us : Y.Os z) =
        algebraMap Γ(Y, V) (Y.Os z) b := IsLocalization.mk'_spec (S := Y.Os z) (x := b) (y := s)
    exact hspec ▸ hmul
  have hbQ : b ∈ Q := hbP
  rw [hQ_bot] at hbQ
  have hb0 : b = 0 := hbQ
  have hx0 : IsLocalization.mk' (Y.Os z) b s = 0 := by
    rw [hb0, IsLocalization.mk'_eq_zero_iff (R := Γ(Y, V)) (S := Y.Os z) (M := p.asIdeal.primeCompl)]
    exact ⟨1, by simp⟩
  exact hx_ne (hbs.symm.trans hx0)

private theorem geomProj_ne_genericPoint_of_height_one {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π]
    [Smooth π] [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2)
    (z : geom π) (hz : Order.height z = 1) :
    geomProj π z ≠ genericPoint X := by
  let Ω := AlgebraicClosure K
  let Y := geom π
  let q : Y ⟶ Sp Ω := geomπ π
  let j : Y ⟶ X := geomProj π
  have sq : IsPullback j q π (geomBase K) := .of_hasPullback ..
  have : IsIntegralHom (geomBase K) := IsIntegralHom.SpecMap_iff.mpr
    (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral K Ω))
  have : IsIntegralHom j := MorphismProperty.of_isPullback sq.flip inferInstance
  have hqproj : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have := IsProjective.isProper q
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have hYdim : topologicalKrullDim Y = 2 :=
    (DML.Extension.dimension π (geomBase K) j q sq).trans dim
  have : AlgebraicGeometry.IsNoetherian Y := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType q
  intro heq
  let C := locus z
  let jC : C ⟶ X := incl z ≫ j
  have : IsIntegralHom jC := inferInstance
  have hCdim : topologicalKrullDim C = 1 := locus_dim z hz
  have hjC_gen : jC (genericPoint C) = genericPoint X := by
    change j (incl z (genericPoint C)) = genericPoint X
    rw [locus_generic, heq]
  have hsurj : Function.Surjective jC := by
    rw [← Set.range_eq_univ]
    have hcl : IsClosed (range jC) := jC.isClosedMap.isClosed_range
    have huniv : (univ : Set X) ⊆ range jC := by
      rw [← genericPoint_spec X, ← hjC_gen, ← hcl.closure_eq]
      exact closure_mono (singleton_subset_iff.mpr ⟨genericPoint C, rfl⟩)
    exact Set.subset_univ _ |>.antisymm huniv
  have hgenX2 : Order.height (genericPoint X) = 2 := by
    apply WithBot.coe_eq_coe.mp
    exact (Scheme.dim_eq_height (x := genericPoint X)
      (fun w => genericPoint_specializes w)).symm.trans dim
  obtain ⟨pser, hlast, hlen⟩ := Order.exists_series_of_height_eq_coe (genericPoint X) hgenX2
  have h2len : pser.length = 2 := hlen
  let x₀ : X := pser ⟨0, by omega⟩
  let x₁ : X := pser ⟨1, by omega⟩
  have hx01 : x₀ < x₁ := pser.step ⟨0, by omega⟩
  have hx12 : x₁ < genericPoint X := by
    have hfin : (⟨2, by omega⟩ : Fin (pser.length + 1)) =
        ⟨pser.length, Nat.lt_succ_self _⟩ := Fin.ext h2len.symm
    have hp2 : pser ⟨2, by omega⟩ = genericPoint X := (congrArg pser hfin).trans hlast
    rw [← hp2]; exact pser.step ⟨1, by omega⟩
  obtain ⟨Ua, hUa, hx₀Ua, _⟩ := exists_isAffineOpen_mem_and_subset
    (show x₀ ∈ (⊤ : X.Opens) from trivial)
  have hx₁Ua : x₁ ∈ Ua := by
    have hcl : x₀ ∈ closure ({x₁} : Set X) :=
      specializes_iff_mem_closure.mp (show x₁ ⤳ x₀ from hx01.le)
    obtain ⟨y, hyUa, hy1⟩ := mem_closure_iff.mp hcl Ua Ua.isOpen hx₀Ua
    rcases Set.mem_singleton_iff.mp hy1 with rfl; exact hyUa
  let Va : C.Opens := jC ⁻¹ᵁ Ua
  have hVa : IsAffineOpen Va := hUa.preimage jC
  obtain ⟨c₁, hc₁⟩ := hsurj x₁
  have hc₁Va : c₁ ∈ Va := by change jC c₁ ∈ Ua; rw [hc₁]; exact hx₁Ua
  let pa := hUa.primeIdealOf ⟨x₀, hx₀Ua⟩
  let pb := hUa.primeIdealOf ⟨x₁, hx₁Ua⟩
  let pc₁ := hVa.primeIdealOf ⟨c₁, hc₁Va⟩
  let : Algebra Γ(X, Ua) Γ(C, Va) := (jC.app Ua).hom.toAlgebra
  have : Algebra.IsIntegral Γ(X, Ua) Γ(C, Va) := ⟨jC.isIntegral_app Ua hUa⟩
  have hpb_eq : pb.asIdeal = pc₁.asIdeal.under Γ(X, Ua) := by
    have h1 : Spec.map (jC.appLE Ua Va le_rfl) pc₁ = pb := by
      apply hUa.isoSpec.inv.homeomorph.injective
      apply Subtype.ext
      change (Spec.map (jC.appLE Ua Va le_rfl) ≫ hUa.fromSpec) pc₁ = hUa.fromSpec pb
      rw [IsAffineOpen.SpecMap_appLE_fromSpec jC hUa hVa le_rfl]
      exact (congrArg jC (hVa.fromSpec_primeIdealOf ⟨c₁, hc₁Va⟩)).trans
        (hc₁.trans (hUa.fromSpec_primeIdealOf ⟨x₁, hx₁Ua⟩).symm)
    have hmap : (jC.appLE Ua Va le_rfl).hom = (jC.app Ua).hom := by
      change (C.presheaf.map (𝟙 (Opposite.op Va))).hom.comp (jC.app Ua).hom = (jC.app Ua).hom
      rw [CategoryTheory.Functor.map_id]; rfl
    change pb.asIdeal = pc₁.asIdeal.comap (jC.app Ua).hom
    rw [← hmap]; exact (congrArg PrimeSpectrum.asIdeal h1).symm
  have hpb_le_pa : pb.asIdeal ≤ pa.asIdeal := by
    have hspU : (⟨x₁, hx₁Ua⟩ : Ua) ⤳ ⟨x₀, hx₀Ua⟩ :=
      (Topology.IsInducing.specializes_iff (f := (Subtype.val : Ua → X))
        Topology.IsInducing.subtypeVal
        (x := (⟨x₁, hx₁Ua⟩ : Ua)) (y := (⟨x₀, hx₀Ua⟩ : Ua))).mp hx01.le
    exact (PrimeSpectrum.le_iff_specializes pb pa).mpr
      (hspU.map hUa.isoSpec.hom.homeomorph.continuous)
  obtain ⟨Q, hpc₁_le_Q, hQ_prime, hQ_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime (R := Γ(X, Ua)) (S := Γ(C, Va))
      pa.asIdeal pc₁.asIdeal (hpb_eq ▸ hpb_le_pa)
  let c₀ : C := hVa.fromSpec ⟨Q, hQ_prime⟩
  have hc₁_sp_c₀ : c₁ ⤳ c₀ := by
    have hc₁_eq : c₁ = hVa.fromSpec pc₁ := (hVa.fromSpec_primeIdealOf ⟨c₁, hc₁Va⟩).symm
    rw [hc₁_eq]
    exact ((PrimeSpectrum.le_iff_specializes pc₁ ⟨Q, hQ_prime⟩).mp hpc₁_le_Q).map
      hVa.fromSpec.continuous
  have hjc₀ : jC c₀ = x₀ := by
    have hqu : (Spec.map (jC.appLE Ua Va le_rfl) ⟨Q, hQ_prime⟩).asIdeal = pa.asIdeal := by
      change Q.comap (jC.appLE Ua Va le_rfl).hom = pa.asIdeal
      have hmap : (jC.appLE Ua Va le_rfl).hom = (jC.app Ua).hom := by
        change (C.presheaf.map (𝟙 (Opposite.op Va))).hom.comp (jC.app Ua).hom = (jC.app Ua).hom
        rw [CategoryTheory.Functor.map_id]; rfl
      rw [hmap]; exact hQ_under
    have h1 : Spec.map (jC.appLE Ua Va le_rfl) ⟨Q, hQ_prime⟩ = pa := PrimeSpectrum.ext hqu
    have h4 := congrArg (fun φ : Spec Γ(C, Va) ⟶ X => φ ⟨Q, hQ_prime⟩)
      (IsAffineOpen.SpecMap_appLE_fromSpec jC hUa hVa le_rfl)
    exact h4.symm.trans ((congrArg hUa.fromSpec h1).trans (hUa.fromSpec_primeIdealOf ⟨x₀, hx₀Ua⟩))
  have hc₀_lt_c₁ : c₀ < c₁ :=
    ⟨hc₁_sp_c₀, fun h => hx01.2 (by rw [← hjc₀, ← hc₁]; exact h.map jC.continuous)⟩
  have hc₁_lt_gen : c₁ < genericPoint C :=
    ⟨genericPoint_specializes c₁, fun h => by
      have hx1_gen : x₁ = genericPoint X :=
        ((genericPoint_specializes x₁).antisymm (by
          rw [← hc₁, ← hjC_gen]; exact h.map jC.continuous)).eq.symm
      exact hx12.ne hx1_gen⟩
  let hchain : LTSeries C := RelSeries.mk 2 ![c₀, c₁, genericPoint C] (fun i => by
    fin_cases i
    · change c₀ < c₁; exact hc₀_lt_c₁
    · change c₁ < genericPoint C; exact hc₁_lt_gen)
  have hh2 : (2 : ℕ∞) ≤ Order.height (genericPoint C) := by
    have hlast : RelSeries.last hchain ≤ genericPoint C := by
      change ![c₀, c₁, genericPoint C] (Fin.last 2) ≤ genericPoint C; simp
    exact Order.length_le_height hlast
  have hle1 : Order.height (genericPoint C) ≤ 1 :=
    WithBot.coe_le_coe.mp ((Scheme.height_le_dim (genericPoint C)).trans_eq hCdim)
  exact (by decide : ¬ (2 : ℕ∞) ≤ 1) (hh2.trans hle1)

private theorem fibre_radical_of_height_one {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2)
    (z : geom π) (hz : Order.height z = 1) :
    topologicalKrullDim (geom π) = 2 ∧
    ∃ V : (geom π).Opens, ∃ _ : IsAffineOpen V, z ∈ V ∧
      IsDomain Γ(geom π, V) ∧
      fibreIdeal (geomProj π) z ≠ ⊥ ∧
      Ideal.radical (fibreIdeal (geomProj π) z) = fibreIdeal (geomProj π) z := by
  let Ω := AlgebraicClosure K
  let Y := geom π
  let q : Y ⟶ Sp Ω := geomπ π
  let j : Y ⟶ X := geomProj π
  have sq : IsPullback j q π (geomBase K) := .of_hasPullback ..
  have : IsIntegralHom (geomBase K) := IsIntegralHom.SpecMap_iff.mpr
    (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral K Ω))
  have : IsIntegralHom j := MorphismProperty.of_isPullback sq.flip inferInstance
  have hqproj : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have := IsProjective.isProper q
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have hqint : AlgebraicGeometry.IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton q
  have hYdim : topologicalKrullDim Y = 2 :=
    (DML.Extension.dimension π (geomBase K) j q sq).trans dim
  have : AlgebraicGeometry.IsNoetherian Y := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType q
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  have hgenY : Order.height (genericPoint Y) = 2 := by
    apply WithBot.coe_eq_coe.mp
    exact (Scheme.dim_eq_height (x := genericPoint Y)
      (fun w => genericPoint_specializes w)).symm.trans hYdim
  have hz_ne_gen : z ≠ genericPoint Y := fun heq => by
    rw [heq, hgenY] at hz; exact (by decide : (2 : ℕ∞) ≠ 1) hz
  have hjz_ne_gen : j z ≠ genericPoint X := geomProj_ne_genericPoint_of_height_one π dim z hz
  have hjz_not_closed : ¬ IsClosed ({j z} : Set X) := by
    intro hcl_x
    have hcl_z : IsClosed ({z} : Set Y) := IntegralFibers.reflects_closed j z hcl_x
    have hz0 : Order.height z = 0 := Order.height_eq_zero.mpr fun w hw =>
      le_of_eq (Set.mem_singleton_iff.mp (hcl_z.closure_eq ▸
        (specializes_iff_mem_closure.mp hw : w ∈ closure {z}))).symm
    exact one_ne_zero (hz.symm.trans hz0)
  have hjz_height : Order.height (j z) = 1 :=
    height_one_of_not_closed dim.le hjz_not_closed hjz_ne_gen
  obtain ⟨U, hU, hzU, _⟩ := exists_isAffineOpen_mem_and_subset
    (show j z ∈ (⊤ : X.Opens) from trivial)
  let V : Y.Opens := j ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage j
  have hzV : z ∈ V := hzU
  let A := Γ(X, U)
  let B := Γ(Y, V)
  let : Algebra K A :=
    ((π.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra
  let : Algebra A B := (j.appLE U V le_rfl).hom.toAlgebra
  let p₀ := hU.primeIdealOf ⟨j z, hzU⟩
  let p := hV.primeIdealOf ⟨z, hzV⟩
  have : IsDomain A := by have : Nonempty U := ⟨⟨j z, hzU⟩⟩; infer_instance
  classical
  have : Algebra.FiniteType K A := by
    have hft : (π.appLE ⊤ U le_top).hom.FiniteType :=
      π.finiteType_appLE (isAffineOpen_top (Sp K)) hU le_top
    let : Algebra Γ(Sp K, ⊤) A := (π.appLE ⊤ U le_top).hom.toAlgebra
    obtain ⟨S, hS⟩ := hft
    let eK_iso : Γ(Sp K, ⊤) ≃+* K := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
    refine ⟨⟨S, ?_⟩⟩
    let S_sub : Subalgebra Γ(Sp K, ⊤) A :=
      { carrier := Algebra.adjoin K (S : Set A)
        mul_mem' := mul_mem
        add_mem' := add_mem
        algebraMap_mem' := fun r => by
          have hr : (π.appLE ⊤ U le_top).hom r = algebraMap K A (eK_iso r) := by
            change (π.appLE ⊤ U le_top).hom r =
              (π.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
                ((Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom r))
            rw [(Scheme.ΓSpecIso (CommRingCat.of K)).hom_inv_id_apply]
          change (π.appLE ⊤ U le_top).hom r ∈ Algebra.adjoin K (S : Set A)
          rw [hr]; exact Subalgebra.algebraMap_mem _ _ }
    have hle : Algebra.adjoin Γ(Sp K, ⊤) (S : Set A) ≤ S_sub :=
      Algebra.adjoin_le fun x hx => Algebra.subset_adjoin hx
    rw [eq_top_iff]; intro a _; exact hle (hS.symm ▸ Algebra.mem_top)
  obtain ⟨eB, heB⟩ := isAffineOpen_preimage_tensor π q j sq U hU
  let P_t : Ideal (A ⊗[K] Ω) := p.asIdeal.map eB.toRingHom
  have hPt_prime : P_t.IsPrime := Ideal.map_isPrime_of_equiv eB
  have hp_over : p.asIdeal.comap (j.appLE U V le_rfl).hom = p₀.asIdeal := by
    have h1 : Spec.map (j.appLE U V le_rfl) p = p₀ := by
      apply hU.isoSpec.inv.homeomorph.injective
      apply Subtype.ext
      change (Spec.map (j.appLE U V le_rfl) ≫ hU.fromSpec) p = hU.fromSpec p₀
      rw [IsAffineOpen.SpecMap_appLE_fromSpec j hU hV le_rfl]
      exact (congrArg j (hV.fromSpec_primeIdealOf ⟨z, hzV⟩)).trans (hU.fromSpec_primeIdealOf ⟨j z, hzU⟩).symm
    exact congrArg PrimeSpectrum.asIdeal h1
  have hIP_t : p₀.asIdeal.map (algebraMap A (A ⊗[K] Ω)) ≤ P_t := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    have h1 : (j.appLE U V le_rfl) a ∈ p.asIdeal := by
      rw [← Ideal.mem_comap, hp_over]; exact ha
    have h2 : eB ((j.appLE U V le_rfl) a) ∈ P_t := Ideal.mem_map_of_mem eB.toRingHom h1
    rwa [heB a] at h2
  have hIP_B : p₀.asIdeal.map (algebraMap A B) ≤ p.asIdeal := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    have h1 : eB ((j.appLE U V le_rfl) a) ∈ P_t := by rw [heB a]; exact hIP_t (Ideal.mem_map_of_mem _ ha)
    obtain ⟨b, hb, hbe⟩ := (Ideal.mem_map_iff_of_surjective eB.toRingHom eB.surjective).mp h1
    have hbe' : eB b = eB ((j.appLE U V le_rfl) a) := by change eB b = _ at hbe; rw [hbe, heB a]
    change (j.appLE U V le_rfl) a ∈ p.asIdeal; rw [← eB.injective hbe']; exact hb
  let B_loc := Localization.AtPrime p.asIdeal
  have hA_inj : Function.Injective (algebraMap A (A ⊗[K] Ω)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha0
    have hinj : Function.Injective (LinearMap.toSpanSingleton K A a) := fun x y hxy => by
      change x • a = y • a at hxy
      exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, hxy, sub_self])).resolve_right ha0)
    have h2 := Module.Flat.rTensor_preserves_injective_linearMap (M := Ω)
      (LinearMap.toSpanSingleton K A a) hinj
    have h3 : LinearMap.rTensor Ω (LinearMap.toSpanSingleton K A a) ((1 : K) ⊗ₜ[K] (1 : Ω)) =
        LinearMap.rTensor Ω (LinearMap.toSpanSingleton K A a) 0 := by
      rw [LinearMap.rTensor_tmul, LinearMap.toSpanSingleton_apply, one_smul, map_zero]
      rw [Algebra.TensorProduct.algebraMap_apply] at ha; exact ha
    exact one_ne_zero (h2 h3)
  let : Algebra A (X.Os (j z)) := X.presheaf.algebra_section_stalk ⟨j z, hzU⟩
  have : IsLocalization.AtPrime (X.Os (j z)) p₀.asIdeal := hU.isLocalization_stalk ⟨j z, hzU⟩
  let : Algebra B (Y.Os z) := Y.presheaf.algebra_section_stalk ⟨z, hzV⟩
  have : IsLocalization.AtPrime (Y.Os z) p.asIdeal := hV.isLocalization_stalk ⟨z, hzV⟩
  let eB_loc : Y.Os z ≃+* B_loc :=
    (IsLocalization.algEquiv p.asIdeal.primeCompl (Y.Os z) B_loc).toRingEquiv
  have hp0_ne_bot : p₀.asIdeal ≠ ⊥ := by
    intro hbot
    have hgenU : genericPoint X ∈ U := by
      have hcl : j z ∈ closure ({genericPoint X} : Set X) := by
        rw [genericPoint_spec X]; exact mem_univ (j z)
      obtain ⟨w, hwU, hwgen⟩ := mem_closure_iff.mp hcl U U.isOpen hzU
      rcases Set.mem_singleton_iff.mp hwgen with rfl; exact hwU
    have h1 : hU.fromSpec p₀ = genericPoint X :=
      (congrArg hU.fromSpec (PrimeSpectrum.ext hbot)).trans (fromSpec_bot_eq_genericPoint hU hgenU)
    exact hjz_ne_gen ((hU.fromSpec_primeIdealOf ⟨j z, hzU⟩).symm.trans h1)
  obtain ⟨I_B, hIB_eq⟩ : ∃ I_B : Ideal B, I_B = p₀.asIdeal.map (algebraMap A B) := ⟨_, rfl⟩
  have hfib_eq_B : (fibreIdeal j z).map eB_loc.toRingHom = I_B.map (algebraMap B B_loc) := by
    have hφ_eq : (eB_loc.toRingHom.comp (j.mapOs z)).comp (algebraMap A (X.Os (j z))) =
        (algebraMap B B_loc).comp (algebraMap A B) := by
      apply RingHom.ext
      intro a
      simp only [RingHom.comp_apply]
      have h1 : j.mapOs z (algebraMap A (X.Os (j z)) a) =
          algebraMap B (Y.Os z) ((j.appLE U V le_rfl) a) := by
        have h2 := ConcreteCategory.congr_hom (Scheme.Hom.germ_stalkMap j U z hzV) a
        have hid : Y.presheaf.map (𝟙 (Opposite.op V)) = 𝟙 _ := Y.presheaf.map_id (Opposite.op V)
        change j.mapOs z (X.presheaf.germ U (j z) hzU a) =
          Y.presheaf.germ (j ⁻¹ᵁ U) z hzV ((Y.presheaf.map (𝟙 (Opposite.op V))) ((j.app U) a))
        rw [hid]; exact h2
      rw [h1]
      change eB_loc (algebraMap B (Y.Os z) ((j.appLE U V le_rfl) a)) =
        algebraMap B B_loc ((j.appLE U V le_rfl) a)
      exact (IsLocalization.algEquiv p.asIdeal.primeCompl (Y.Os z) B_loc).commutes
        ((j.appLE U V le_rfl) a)
    rw [fibreIdeal, ← IsLocalization.AtPrime.map_eq_maximalIdeal p₀.asIdeal (X.Os (j z)),
      Ideal.map_map, hIB_eq, Ideal.map_map, hφ_eq, Ideal.map_map]
  have : Nonempty V := ⟨⟨z, hzV⟩⟩
  have hfib_ne_bot : fibreIdeal j z ≠ ⊥ := by
    intro hbot
    obtain ⟨a₀, ha₀_p0, ha₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0_ne_bot
    have hB_loc_inj : Function.Injective (algebraMap B B_loc) :=
      IsLocalization.injective B_loc p.asIdeal.primeCompl_le_nonZeroDivisors
    have hIB_bot : I_B = ⊥ := by
      rw [eq_bot_iff]
      intro b hb
      apply hB_loc_inj
      rw [map_zero]
      have hmem : algebraMap B B_loc b ∈ I_B.map (algebraMap B B_loc) := Ideal.mem_map_of_mem _ hb
      rw [← hfib_eq_B, hbot, Ideal.map_bot] at hmem; exact hmem
    have hIt_bot : p₀.asIdeal.map (algebraMap A (A ⊗[K] Ω)) = ⊥ := by
      have hmap_eq : p₀.asIdeal.map (algebraMap A (A ⊗[K] Ω)) = I_B.map eB.toRingHom := by
        rw [hIB_eq, Ideal.map_map]; congr 1; ext x; exact (heB x).symm
      rw [hmap_eq, hIB_bot, Ideal.map_bot]
    have ha0_t : algebraMap A (A ⊗[K] Ω) a₀ = 0 := by
      have hmem : algebraMap A (A ⊗[K] Ω) a₀ ∈ p₀.asIdeal.map (algebraMap A (A ⊗[K] Ω)) :=
        Ideal.mem_map_of_mem _ ha₀_p0
      rw [hIt_bot] at hmem; exact hmem
    exact ha₀_ne (hA_inj (ha0_t.trans (map_zero _).symm))
  have hfib_rad : Ideal.radical (fibreIdeal j z) = fibreIdeal j z := by
    have hred_B : _root_.IsReduced (B ⧸ I_B) := by
      have hred_t : _root_.IsReduced ((A ⊗[K] Ω) ⧸ p₀.asIdeal.map (algebraMap A (A ⊗[K] Ω))) :=
        quotient_tensor_reduced p₀.asIdeal
      let eqv_B : B ⧸ I_B ≃+* (A ⊗[K] Ω) ⧸ p₀.asIdeal.map (algebraMap A (A ⊗[K] Ω)) :=
        Ideal.quotientEquiv I_B (p₀.asIdeal.map (algebraMap A (A ⊗[K] Ω))) eB (by
          subst hIB_eq; symm
          change Ideal.map eB.toRingHom (p₀.asIdeal.map (algebraMap A B)) =
            p₀.asIdeal.map (algebraMap A (A ⊗[K] Ω))
          rw [Ideal.map_map]; congr 1; ext a; exact heB a)
      exact isReduced_of_ringEquiv eqv_B
    have hred_Bloc : _root_.IsReduced (B_loc ⧸ I_B.map (algebraMap B B_loc)) :=
      quotient_localization_reduced I_B p.asIdeal (hIB_eq ▸ hIP_B) hred_B
    let eqv_loc : (Y.Os z ⧸ fibreIdeal j z) ≃+* (B_loc ⧸ I_B.map (algebraMap B B_loc)) :=
      Ideal.quotientEquiv _ _ eB_loc
        (by change Ideal.map (algebraMap B B_loc) I_B = Ideal.map eB_loc.toRingHom (fibreIdeal j z); rw [hfib_eq_B])
    have hred_Y : _root_.IsReduced (Y.Os z ⧸ fibreIdeal j z) := isReduced_of_ringEquiv eqv_loc
    refine le_antisymm (fun x hx => ?_) Ideal.le_radical
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hred_Y.eq_zero _ ⟨n, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩)
  exact ⟨hYdim, V, hV, hzV, inferInstance, hfib_ne_bot, hfib_rad⟩

theorem fibreIdeal_eq_maximal_of_height_one {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2)
    (z : geom π) (hz : Order.height z = 1) :
    fibreIdeal (geomProj π) z = maximalIdeal ((geom π).Os z) := by
  let Y := geom π
  let q : Y ⟶ Sp (AlgebraicClosure K) := geomπ π
  let j : Y ⟶ X := geomProj π
  have sq : IsPullback j q π (geomBase K) := .of_hasPullback ..
  have hqproj : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have hqint : AlgebraicGeometry.IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton q
  obtain ⟨hYdim, V, hV, hzV, hdomV, hfib_ne_bot, hfib_rad⟩ :=
    fibre_radical_of_height_one π dim z hz
  have : IsDomain Γ(Y, V) := hdomV
  let : Algebra Γ(Y, V) (Y.Os z) := Y.presheaf.algebra_section_stalk ⟨z, hzV⟩
  have : IsLocalization.AtPrime (Y.Os z) (hV.primeIdealOf ⟨z, hzV⟩).asIdeal :=
    hV.isLocalization_stalk ⟨z, hzV⟩
  have hm_ne_bot : maximalIdeal (Y.Os z) ≠ ⊥ := fun hbot =>
    hfib_ne_bot (le_bot_iff.mp (hbot ▸ map_maximalIdeal_le (j.mapOs z)))
  change Ideal.radical (fibreIdeal j z) = fibreIdeal j z at hfib_rad
  change fibreIdeal j z ≠ ⊥ at hfib_ne_bot
  apply le_antisymm (map_maximalIdeal_le (j.mapOs z))
  change maximalIdeal (Y.Os z) ≤ fibreIdeal j z
  rw [← hfib_rad, Ideal.radical_eq_sInf]
  refine le_sInf fun P ⟨hfib_le_P, hP_prime⟩ => ?_
  exact ideal_eq_maximal_of_height_one q hYdim z hz hV hzV
    (fibreIdeal j z) hfib_ne_bot P hP_prime hfib_le_P

end GeomFibreIdeal

section PCFEquivalences

private theorem geom_properties {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) :
    IsProjective (geomπ π) ∧ GeometricallyIntegral (geomπ π) ∧
      topologicalKrullDim (geom π) = 2 := by
  have sq : IsPullback (geomProj π) (geomπ π) π (geomBase K) := .of_hasPullback ..
  refine ⟨IsProjective.of_isPullback sq inferInstance,
    MorphismProperty.of_isPullback sq inferInstance,
    (Extension.dimension π (geomBase K) (geomProj π) (geomπ π) sq).trans dim⟩

/-- Over any field of characteristic zero (not necessarily algebraically closed),
every geometric critical prime of a dominant surface endomorphism projects to a
critical prime downstairs. -/
theorem prime_projects_general {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π) :
    ∀ {z : geom π},
      z ∈ primes (Extension.baseMap π f hf (geomBase K)) →
      geomProj π z ∈ primes f := by
  let q := geomπ π
  let j := geomProj π
  let g := Extension.baseMap π f hf (geomBase K)
  intro z hz
  have sq : IsPullback j q π (geomBase K) := .of_hasPullback ..
  have hgq : g ≫ q = q := Extension.over π f hf (geomBase K)
  have hgj : g ≫ j = j ≫ f := (Extension.square π f hf (geomBase K)).w.symm
  have hsurj : AlgebraicGeometry.Surjective (geomBase K) := ⟨Function.surjective_to_subsingleton _⟩
  have : AlgebraicGeometry.Surjective j := MorphismProperty.of_isPullback sq.flip inferInstance
  have : IsDominant j := inferInstance
  have hn : ¬ f.EtaleAt (j z) := fun h => hz.2
    (Scheme.Hom.EtaleAt.baseChange (dynamic_square π q j (geomBase K) sq f hf g hgq hgj) h)
  obtain ⟨x, hx, hm⟩ := critical_cover f π dim hf hn
  have hle : j z ≤ x := specializes_iff_mem_closure.mpr hm
  have hb : Order.height (j z) ≤ 1 := (Order.height_mono hle).trans_eq hx.1
  refine ⟨hb.antisymm (Order.one_le_iff_ne_zero.mpr ?_), hn⟩
  intro h0
  have hcl_x : IsClosed ({j z} : Set X) := by
    apply isClosed_of_closure_subset
    intro w hw
    have hs : j z ⤳ w := specializes_iff_mem_closure.mpr hw
    exact mem_singleton_iff.mpr ((show w ⤳ j z from Order.height_eq_zero.mp h0 hs).antisymm hs).eq
  have : IsIntegralHom (geomBase K) := IsIntegralHom.SpecMap_iff.mpr
    (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral K (AlgebraicClosure K)))
  have : IsIntegralHom j := MorphismProperty.of_isPullback sq.flip inferInstance
  have hcl_z : IsClosed ({z} : Set (geom π)) := IntegralFibers.reflects_closed j z hcl_x
  have hz0 : Order.height z = 0 := Order.height_eq_zero.mpr fun w hw =>
    le_of_eq (Set.mem_singleton_iff.mp (hcl_z.closure_eq ▸
      (specializes_iff_mem_closure.mp hw : w ∈ closure {z}))).symm
  exact (by decide : (0 : ℕ∞) ≠ 1) (hz0.symm.trans hz.1)

/-- A finite dominant endomorphism of a smooth projective geometrically integral surface is
geometrically PCF if it is PCF over `K`. -/
theorem isGeomPCF_of_isPCF {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hf : f ≫ π = π) (hpcf : IsPCF f) : IsGeomPCF π f hf := by
  let Ω := AlgebraicClosure K
  let Y : Scheme.{0} := geom π
  let q : Y ⟶ Sp Ω := geomπ π
  let j : Y ⟶ X := geomProj π
  let g : Y ⟶ Y := Extension.baseMap π f hf (geomBase K)
  have sq : IsPullback j q π (geomBase K) := .of_hasPullback ..
  have hgq : g ≫ q = q := Extension.over π f hf (geomBase K)
  have hgj : g ≫ j = j ≫ f := (Extension.square π f hf (geomBase K)).w.symm
  obtain ⟨hqproj, hqgi, hYdim⟩ := geom_properties π dim
  have hYint : AlgebraicGeometry.IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton q
  have hYproper : IsProper q := hqproj.isProper
  have hYnoeth : AlgebraicGeometry.IsNoetherian Y :=
    OAI.NumberTheory.Vojta.isNoetherian_of_finiteType q
  have : IsFinite g :=
    MorphismProperty.of_isPullback (dynamic_square π q j (geomBase K) sq f hf g hgq hgj)
      (inferInstance : IsFinite f)
  have hgenY : Order.height (genericPoint Y) = 2 := by
    apply WithBot.coe_eq_coe.mp
    exact (Scheme.dim_eq_height (x := genericPoint Y)
      (fun z => genericPoint_specializes z)).symm.trans hYdim
  intro z hz
  have hjz : j z ∈ primes f := prime_projects_general π dim f hf hz
  obtain ⟨m, n, hmn, heq⟩ := hpcf (j z) hjz
  let d := n - m
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hmn
  let y : X := (⇑f)^[m] (j z)
  have hy_height : Order.height y = 1 := (height_iterate π f (j z) m).trans hjz.1
  have hfy : (⇑f)^[d] y = y := by
    change (⇑f)^[d] ((⇑f)^[m] (j z)) = (⇑f)^[m] (j z)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmn.le, ← heq]
  let D : Set X := closure {y}
  have hD_closed : IsClosed D := isClosed_closure
  have hD_irr : IsIrreducible D := isIrreducible_singleton.closure
  have hgen_notin_D : genericPoint X ∉ D := by
    intro hmem
    have hmem' : genericPoint X ∈ closure {y} := hmem
    have hgen_pt : IsGenericPoint y univ := by
      change closure {y} = univ
      exact Subset.antisymm (subset_univ _) fun z _ => by
        have hz : z ∈ closure {genericPoint X} := by
          rw [genericPoint_spec X]
          exact mem_univ z
        rw [← closure_closure]
        exact closure_mono (singleton_subset_iff.mpr hmem') hz
    have hy_eq : y = genericPoint X := hgen_pt.eq (genericPoint_spec X)
    have hgenX : Order.height (genericPoint X) = 2 := by
      apply WithBot.coe_eq_coe.mp
      exact (Scheme.dim_eq_height (x := genericPoint X)
        (fun w => genericPoint_specializes w)).symm.trans dim
    exact (by decide : (1 : ℕ∞) ≠ 2) (hy_height.symm.trans ((congrArg Order.height hy_eq).trans hgenX))
  let B : Closeds X := ⟨D, hD_closed⟩
  let Z : Scheme.{0} := (Scheme.IdealSheafData.vanishingIdeal B).subscheme
  let ι : Z ⟶ X := (Scheme.IdealSheafData.vanishingIdeal B).subschemeι
  have hZ_range : range ι = D := by
    rw [Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hι_ci : IsClosedImmersion ι := inferInstance
  have hZ_int : AlgebraicGeometry.IsIntegral Z := integral_support B hD_irr
  let W : Scheme.{0} := pullback j ι
  let iW : W ⟶ Y := pullback.fst j ι
  let pW : W ⟶ Z := pullback.snd j ι
  have pbW : IsPullback iW pW j ι := .of_hasPullback ..
  have hiW_ci : IsClosedImmersion iW := MorphismProperty.of_isPullback pbW.flip hι_ci
  have hW_range : range iW = (⇑j) ⁻¹' D := by
    rw [Scheme.Pullback.range_fst, hZ_range]
  have : IsProper (iW ≫ q) := by
    have : IsProjective (iW ≫ q) := by
      have := IsProjective.of_isClosedImmersion iW
      exact IsProjective.comp iW q
    exact this.isProper
  have hW_noeth : AlgebraicGeometry.IsNoetherian W :=
    OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (iW ≫ q)
  obtain ⟨F, hFfin, hFcl, hFirr, hFuniv⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (isClosed_univ (X := W))
  let _ := hFfin.to_subtype
  have hgen_c : ∀ c : F, ∃ w₀ ∈ (c : Set W), (c : Set W) = closure {w₀} := fun c => by
    let Bc : Closeds W := ⟨c.val, hFcl c.val c.property⟩
    have : AlgebraicGeometry.IsIntegral (Scheme.IdealSheafData.vanishingIdeal Bc).subscheme :=
      integral_support Bc (hFirr c.val c.property)
    let w₀ : W := (Scheme.IdealSheafData.vanishingIdeal Bc).subschemeι (genericPoint _)
    have hr : range (Scheme.IdealSheafData.vanishingIdeal Bc).subschemeι = c.val := by
      rw [Scheme.IdealSheafData.range_subschemeι,
        Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl
    refine ⟨w₀, hr.symm ▸ ⟨genericPoint _, rfl⟩, ?_⟩
    have h2 := (genericPoint_spec _).image (Scheme.IdealSheafData.vanishingIdeal Bc).subschemeι.continuous
    rw [Set.image_univ, hr, (hFcl c.val c.property).closure_eq] at h2
    exact h2.symm
  choose w₀ hw₀_mem hw₀_cl using hgen_c
  let M : Set W := {w : W | Order.height (iW w) = 1}
  have hM_fin : M.Finite := by
    refine ((Set.finite_range (fun c : F => w₀ c)).subset ?_)
    intro w hw
    have hw_max : ∀ u : W, w ≤ u → u = w := by
      intro u hwu
      have hiu : iW u ⤳ iW w := hwu.map iW.continuous
      by_contra hne
      have hiu_ne : iW u ≠ iW w := fun heq => hne (iW.injective heq)
      have hlt_sp : iW w < iW u := ⟨hiu, fun h => hiu_ne (h.antisymm hiu).eq.symm⟩
      have hlt : Order.height (iW w) < Order.height (iW u) :=
        Order.height_strictMono hlt_sp (q.height_lt_top (iW w))
      rw [hw] at hlt
      have hge2 : (2 : ℕ∞) ≤ Order.height (iW u) :=
        Order.add_one_le_of_lt (by simpa using hlt)
      have hle2 : Order.height (iW u) ≤ 2 :=
        WithBot.coe_le_coe.mp ((Scheme.height_le_dim (iW u)).trans_eq hYdim)
      have heq2 : Order.height (iW u) = 2 := le_antisymm hle2 hge2
      have hu_gen : iW u = genericPoint Y := by
        have hsp : iW u ⤳ genericPoint Y := by
          by_contra hnot
          have hlt2 : Order.height (iW u) < Order.height (genericPoint Y) :=
            Order.height_strictMono (⟨genericPoint_specializes (iW u), hnot⟩ : iW u < genericPoint Y)
              (q.height_lt_top (iW u))
          rw [heq2, hgenY] at hlt2
          exact lt_irrefl _ hlt2
        exact (hsp.antisymm (genericPoint_specializes (iW u))).eq
      have hmem_D : genericPoint Y ∈ (⇑j) ⁻¹' D := by
        rw [← hu_gen, ← hW_range]
        exact ⟨u, rfl⟩
      change j (genericPoint Y) ∈ D at hmem_D
      rw [j.genericPoint_map] at hmem_D
      exact hgen_notin_D hmem_D
    have hex_c : ∃ c : F, closure {w} ⊆ (c : Set W) := by
      have _ : Fintype F := hFfin.fintype
      have hcl_sub : closure {w} ⊆ ⋃ i ∈ (Finset.univ : Finset F), (i : Set W) := fun u hu => by
        obtain ⟨V, hVF, huV⟩ := Set.mem_sUnion.mp (hFuniv.symm ▸ mem_univ u)
        exact mem_iUnion₂.mpr ⟨(⟨V, hVF⟩ : F), Finset.mem_univ _, huV⟩
      obtain ⟨c, _, hc_sub⟩ := exists_subset_of_finset_cover (closure {w})
        isIrreducible_singleton.closure (Finset.univ : Finset F) (fun c : F => (c : Set W))
        (fun c _ => hFcl c.val c.property) hcl_sub
      exact ⟨c, hc_sub⟩
    obtain ⟨c, hc_sub⟩ := hex_c
    have hw_in_cl : w ∈ closure {w₀ c} := by
      rw [← hw₀_cl c]
      exact hc_sub (subset_closure (mem_singleton w))
    have hle_c : w ≤ w₀ c := specializes_iff_mem_closure.mpr hw_in_cl
    exact mem_range.mpr ⟨c, hw_max _ hle_c⟩
  have hstep : ∀ w : M, ∃ w' : M,
      iW w'.val = (⇑g)^[d] (iW w.val) := by
    intro w
    have hyw : y ⤳ j (iW w.val) := by
      have hmem : j (iW w.val) ∈ D := by
        rw [← mem_preimage, ← hW_range]
        exact ⟨w.val, rfl⟩
      exact specializes_iff_mem_closure.mpr hmem
    have hfyD : (⇑f)^[d] y ∈ D := by
      rw [hfy]
      exact subset_closure (mem_singleton y)
    have hfyw : (⇑f)^[d] (j (iW w.val)) ∈ D :=
      hD_closed.closure_subset_iff.mpr (singleton_subset_iff.mpr hfyD)
        (specializes_iff_mem_closure.mp (hyw.map (f.continuous.iterate d)))
    have hj_eq : j ((⇑g)^[d] (iW w.val)) = (⇑f)^[d] (j (iW w.val)) :=
      over_iterate j f g hgj d (iW w.val)
    have hg_mem : (⇑g)^[d] (iW w.val) ∈ range iW := by
      rw [hW_range, mem_preimage, hj_eq]
      exact hfyw
    obtain ⟨w', hw'⟩ := hg_mem
    have hw'_h : Order.height (iW w') = 1 := by
      rw [hw']
      exact (height_iterate q g (iW w.val) d).trans w.property
    exact ⟨⟨w', hw'_h⟩, hw'⟩
  choose Φ hΦ using hstep
  have hΦ_iter : ∀ (k : ℕ) (w : M), iW ((Φ^[k] w).val) = (⇑g)^[d * k] (iW w.val) := by
    intro k
    induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      rw [Function.iterate_succ_apply', hΦ, ih, ← Function.iterate_add_apply, Nat.mul_succ, add_comm]
  let zm : Y := (⇑g)^[m] z
  have hzm_h : Order.height zm = 1 := (height_iterate q g z m).trans hz.1
  have hj_zm : j zm = y := over_iterate j f g hgj m z
  have hzm_mem : zm ∈ range iW := by
    rw [hW_range, mem_preimage, hj_zm]
    exact subset_closure (mem_singleton y)
  obtain ⟨w_start, hw_start⟩ := hzm_mem
  let m_sub : M := ⟨w_start, by change Order.height (iW w_start) = 1; rw [hw_start]; exact hzm_h⟩
  have hni : ¬ Function.Injective (fun k : ℕ => Φ^[k] m_sub) := by
    intro hi
    have _ : Finite M := hM_fin.to_subtype
    have hfin : (range (fun k : ℕ => (Φ^[k] m_sub).val)).Finite :=
      (Set.finite_range (Subtype.val : M → W)).subset fun y hy => by
        obtain ⟨k, rfl⟩ := Set.mem_range.mp hy
        exact ⟨Φ^[k] m_sub, rfl⟩
    have hi' : Function.Injective (Subtype.val ∘ fun k : ℕ => Φ^[k] m_sub) :=
      Subtype.val_injective.comp hi
    have hrange : range (Subtype.val ∘ fun k : ℕ => Φ^[k] m_sub) =
        Subtype.val '' range (fun k : ℕ => Φ^[k] m_sub) := Set.range_comp _ _
    exact (Set.infinite_range_of_injective hi') (hrange.symm ▸ hfin)
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hni
  have hΦ_eq : (Φ^[a] m_sub).val = (Φ^[b] m_sub).val := congrArg Subtype.val hab
  have hiW_eq : iW (Φ^[a] m_sub).val = iW (Φ^[b] m_sub).val := congrArg iW hΦ_eq
  rw [hΦ_iter a m_sub, hΦ_iter b m_sub] at hiW_eq
  have hm_sub_val : iW m_sub.val = zm := hw_start
  rw [hm_sub_val] at hiW_eq
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    add_comm (d * a) m, add_comm (d * b) m] at hiW_eq
  rcases lt_or_gt_of_ne (fun heq => hne (Nat.eq_of_mul_eq_mul_left hd_pos heq)) with hlt | hlt
  · exact ⟨m + d * a, m + d * b, Nat.add_lt_add_left hlt m, hiW_eq⟩
  · exact ⟨m + d * b, m + d * a, Nat.add_lt_add_left hlt m, hiW_eq.symm⟩

/-- A finite dominant endomorphism of a smooth projective geometrically integral surface is
PCF over `K` if it is geometrically PCF. -/
theorem isPCF_of_isGeomPCF {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hf : f ≫ π = π) (hpcf : IsGeomPCF π f hf) : IsPCF f := by
  let Ω := AlgebraicClosure K
  let Y : Scheme.{0} := geom π
  let q : Y ⟶ Sp Ω := geomπ π
  let j : Y ⟶ X := geomProj π
  let g : Y ⟶ Y := Extension.baseMap π f hf (geomBase K)
  have sq : IsPullback j q π (geomBase K) := .of_hasPullback ..
  have hgq : g ≫ q = q := Extension.over π f hf (geomBase K)
  have hgj : g ≫ j = j ≫ f := (Extension.square π f hf (geomBase K)).w.symm
  obtain ⟨hqproj, _, hYdim⟩ := geom_properties π dim
  have hYproper : IsProper q := hqproj.isProper
  have hYint : AlgebraicGeometry.IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton q
  have hYnoeth : AlgebraicGeometry.IsNoetherian Y :=
    OAI.NumberTheory.Vojta.isNoetherian_of_finiteType q
  have : IsFinite g :=
    MorphismProperty.of_isPullback (dynamic_square π q j (geomBase K) sq f hf g hgq hgj)
      (inferInstance : IsFinite f)
  have hsurj : AlgebraicGeometry.Surjective (geomBase K) := ⟨Function.surjective_to_subsingleton _⟩
  have : AlgebraicGeometry.Surjective j := MorphismProperty.of_isPullback sq.flip inferInstance
  have : IsAffineHom j := MorphismProperty.of_isPullback sq.flip
    (inferInstance : IsAffineHom (geomBase K))
  intro x hx
  obtain ⟨z, hjz⟩ := (inferInstance : AlgebraicGeometry.Surjective j).surj x
  have hz_not_gen : z ≠ genericPoint Y := by
    intro heq
    have hgen : j (genericPoint Y) = genericPoint X := j.genericPoint_map
    rw [← hjz, heq, hgen] at hx
    have h2 : Order.height (genericPoint X) = 2 := by
      apply WithBot.coe_eq_coe.mp
      exact (Scheme.dim_eq_height (x := genericPoint X)
        (fun w => genericPoint_specializes w)).symm.trans dim
    exact (by decide : (2 : ℕ∞) ≠ 1) (h2.symm.trans hx.1)
  have hz_not_closed : ¬ IsClosed ({z} : Set Y) := by
    intro hcl
    have : IsIntegralHom (geomBase K) := IsIntegralHom.SpecMap_iff.mpr
      (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral K Ω))
    have : IsIntegralHom j := MorphismProperty.of_isPullback sq.flip inferInstance
    let SpZ := Sp (Y.residueField z)
    let i_z : SpZ ⟶ Y := Y.fromSpecResidueField z
    have hi_z_ci : IsClosedImmersion i_z := isClosed_singleton_iff_isClosedImmersion.mp hcl
    let Cx := locus x
    have hCx1 : topologicalKrullDim Cx = 1 := locus_dim x hx.1
    have hsub_zx : range (i_z ≫ j) ⊆ closure {x} := by
      rintro _ ⟨d, rfl⟩
      have hj_d : (i_z ≫ j) d = x := by
        change j (i_z d) = x
        rw [Y.fromSpecResidueField_apply z d, hjz]
      rw [hj_d]
      exact subset_closure rfl
    obtain ⟨h_zx, hh_zx⟩ := factor_locus (i_z ≫ j) x hsub_zx
    have : IsIntegralHom h_zx := by
      have : IsIntegralHom (h_zx ≫ incl x) := by rw [hh_zx]; infer_instance
      exact IsIntegralHom.of_comp h_zx (incl x)
    have hgenCx1 : Order.height (genericPoint Cx) = 1 := by
      apply WithBot.coe_eq_coe.mp
      exact (Scheme.dim_eq_height (x := genericPoint Cx)
        (fun w => genericPoint_specializes w)).symm.trans hCx1
    obtain ⟨pser, _, hlen⟩ := Order.exists_series_of_height_eq_coe (genericPoint Cx) hgenCx1
    have h1len : pser.length = 1 := hlen
    let c₀ : Cx := pser ⟨0, by omega⟩
    let c₁ : Cx := pser ⟨1, by omega⟩
    have hc01 : c₀ < c₁ := pser.step ⟨0, by omega⟩
    obtain ⟨Ua, hUa, hc₀Ua, _⟩ := exists_isAffineOpen_mem_and_subset
      (show c₀ ∈ (⊤ : Cx.Opens) from trivial)
    have hc₁Ua : c₁ ∈ Ua := by
      have hcl : c₀ ∈ closure ({c₁} : Set Cx) :=
        specializes_iff_mem_closure.mp (show c₁ ⤳ c₀ from hc01.le)
      obtain ⟨u, huUa, hu1⟩ := mem_closure_iff.mp hcl Ua Ua.isOpen hc₀Ua
      rcases Set.mem_singleton_iff.mp hu1 with rfl; exact huUa
    have hzx_gen : h_zx (genericPoint SpZ) = genericPoint Cx :=
      (incl x).isEmbedding.injective (by
        rw [← Scheme.Hom.comp_apply, hh_zx, Scheme.Hom.comp_apply,
          Y.fromSpecResidueField_apply z (genericPoint SpZ), hjz, locus_generic])
    have hzx_surj : Function.Surjective h_zx := by
      rw [← Set.range_eq_univ]
      have hcl_r : IsClosed (range h_zx) := h_zx.isClosedMap.isClosed_range
      have huniv : (univ : Set Cx) ⊆ range h_zx := by
        rw [← genericPoint_spec Cx, ← hzx_gen, ← hcl_r.closure_eq]
        exact closure_mono (singleton_subset_iff.mpr ⟨genericPoint SpZ, rfl⟩)
      exact Set.subset_univ _ |>.antisymm huniv
    let Va : SpZ.Opens := h_zx ⁻¹ᵁ Ua
    have hVa : IsAffineOpen Va := hUa.preimage h_zx
    obtain ⟨d₁, hd₁⟩ := hzx_surj c₁
    have hd₁Va : d₁ ∈ Va := by change h_zx d₁ ∈ Ua; rw [hd₁]; exact hc₁Ua
    let pa := hUa.primeIdealOf ⟨c₀, hc₀Ua⟩
    let pb := hUa.primeIdealOf ⟨c₁, hc₁Ua⟩
    let pd₁ := hVa.primeIdealOf ⟨d₁, hd₁Va⟩
    let : Algebra Γ(Cx, Ua) Γ(SpZ, Va) := (h_zx.app Ua).hom.toAlgebra
    have : Algebra.IsIntegral Γ(Cx, Ua) Γ(SpZ, Va) := ⟨h_zx.isIntegral_app Ua hUa⟩
    have hpb_eq : pb.asIdeal = pd₁.asIdeal.under Γ(Cx, Ua) := by
      have h1 : Spec.map (h_zx.appLE Ua Va le_rfl) pd₁ = pb := by
        apply hUa.isoSpec.inv.homeomorph.injective
        apply Subtype.ext
        change (Spec.map (h_zx.appLE Ua Va le_rfl) ≫ hUa.fromSpec) pd₁ = hUa.fromSpec pb
        rw [IsAffineOpen.SpecMap_appLE_fromSpec h_zx hUa hVa le_rfl]
        exact (congrArg h_zx (hVa.fromSpec_primeIdealOf ⟨d₁, hd₁Va⟩)).trans
          (hd₁.trans (hUa.fromSpec_primeIdealOf ⟨c₁, hc₁Ua⟩).symm)
      have hmap : (h_zx.appLE Ua Va le_rfl).hom = (h_zx.app Ua).hom := by
        change (SpZ.presheaf.map (𝟙 (Opposite.op Va))).hom.comp (h_zx.app Ua).hom = (h_zx.app Ua).hom
        rw [CategoryTheory.Functor.map_id]; rfl
      change pb.asIdeal = pd₁.asIdeal.comap (h_zx.app Ua).hom
      rw [← hmap]; exact (congrArg PrimeSpectrum.asIdeal h1).symm
    have hpb_le_pa : pb.asIdeal ≤ pa.asIdeal := by
      have hspU : (⟨c₁, hc₁Ua⟩ : Ua) ⤳ ⟨c₀, hc₀Ua⟩ :=
        (Topology.IsInducing.specializes_iff (f := (Subtype.val : Ua → Cx))
          Topology.IsInducing.subtypeVal
          (x := (⟨c₁, hc₁Ua⟩ : Ua)) (y := (⟨c₀, hc₀Ua⟩ : Ua))).mp hc01.le
      exact (PrimeSpectrum.le_iff_specializes pb pa).mpr
        (hspU.map hUa.isoSpec.hom.homeomorph.continuous)
    obtain ⟨Q, hpd₁_le_Q, hQ_prime, hQ_under⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime (R := Γ(Cx, Ua)) (S := Γ(SpZ, Va))
        pa.asIdeal pd₁.asIdeal (hpb_eq ▸ hpb_le_pa)
    let d₀ : SpZ := hVa.fromSpec ⟨Q, hQ_prime⟩
    have hd₁_sp_d₀ : d₁ ⤳ d₀ := by
      have hd₁_eq : d₁ = hVa.fromSpec pd₁ := (hVa.fromSpec_primeIdealOf ⟨d₁, hd₁Va⟩).symm
      rw [hd₁_eq]
      exact ((PrimeSpectrum.le_iff_specializes pd₁ ⟨Q, hQ_prime⟩).mp hpd₁_le_Q).map
        hVa.fromSpec.continuous
    have hzd₀ : h_zx d₀ = c₀ := by
      have hqu : (Spec.map (h_zx.appLE Ua Va le_rfl) ⟨Q, hQ_prime⟩).asIdeal = pa.asIdeal := by
        change Q.comap (h_zx.appLE Ua Va le_rfl).hom = pa.asIdeal
        have hmap : (h_zx.appLE Ua Va le_rfl).hom = (h_zx.app Ua).hom := by
          change (SpZ.presheaf.map (𝟙 (Opposite.op Va))).hom.comp (h_zx.app Ua).hom = (h_zx.app Ua).hom
          rw [CategoryTheory.Functor.map_id]; rfl
        rw [hmap]; exact hQ_under
      have h1 : Spec.map (h_zx.appLE Ua Va le_rfl) ⟨Q, hQ_prime⟩ = pa := PrimeSpectrum.ext hqu
      have h4 := congrArg (fun φ : Spec Γ(SpZ, Va) ⟶ Cx => φ ⟨Q, hQ_prime⟩)
        (IsAffineOpen.SpecMap_appLE_fromSpec h_zx hUa hVa le_rfl)
      exact h4.symm.trans ((congrArg hUa.fromSpec h1).trans (hUa.fromSpec_primeIdealOf ⟨c₀, hc₀Ua⟩))
    have hd₀_lt_d₁ : d₀ < d₁ :=
      ⟨hd₁_sp_d₀, fun h => hc01.2 (by rw [← hzd₀, ← hd₁]; exact h.map h_zx.continuous)⟩
    have hd₁_zero : Order.height d₁ = 0 :=
      Order.height_eq_zero.mpr fun b _ => (Subsingleton.elim b d₁).ge
    exact hd₀_lt_d₁.2 (Order.height_eq_zero.mp hd₁_zero hd₀_lt_d₁.le)
  have hz_height : Order.height z = 1 :=
    height_one_of_not_closed hYdim.le hz_not_closed hz_not_gen
  have hfib_gz : fibreIdeal j (g z) = maximalIdeal (Y.Os (g z)) :=
    fibreIdeal_eq_maximal_of_height_one π dim (g z) ((height_image q g z).trans hz_height)
  have hz_not_etale : ¬ g.EtaleAt z := by
    intro het
    have hfib_x : fibreIdeal f x = maximalIdeal (X.Os x) := by
      have h := fibre_descends j f g hgj z hfib_gz het
      rwa [hjz] at h
    have := IsProjective.isProper π
    have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
    have : LocallyOfFinitePresentation f :=
      LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
    have h := rank_two π dim
    have : Flat f := f.flat_of_smooth_lqf π π (fun w => by rw [h.rdim, h.rdim])
    exact hx.2 (etaleAt_of_stalk_unramified f x (stalk_unramified_of_map π f hf x hfib_x))
  obtain ⟨m, n, hmn, heq⟩ := hpcf z ⟨hz_height, hz_not_etale⟩
  refine ⟨m, n, hmn, ?_⟩
  rw [← hjz, ← over_iterate j f g hgj m z, ← over_iterate j f g hgj n z, heq]

/-- For a finite dominant endomorphism of a smooth projective geometrically integral surface,
PCF over `K` and PCF over `AlgebraicClosure K` are equivalent. -/
theorem isPCF_iff_geomPCF {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hf : f ≫ π = π) : IsPCF f ↔ IsGeomPCF π f hf :=
  ⟨isGeomPCF_of_isPCF π dim f hf, isPCF_of_isGeomPCF π dim f hf⟩

/-- A dominant finite PCF endomorphism of a smooth projective surface is postcritically
confined (`Confined X f`). -/
theorem confined_of_isPCF {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hf : f ≫ π = π) (hpcf : IsPCF f) : Confined X f := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  let T : Set X := ⋃ x ∈ primes f, hull f (f x)
  have hfin : (primes f).Finite := primes_finite π dim f hf
  have hT_closed : IsClosed T := hfin.isClosed_biUnion fun _ _ => isClosed_closure
  have hgen2 : Order.height (genericPoint X) = 2 := by
    apply WithBot.coe_eq_coe.mp
    exact (Scheme.dim_eq_height (x := genericPoint X)
      (fun z => genericPoint_specializes z)).symm.trans dim
  have hgen_ne : ∀ x ∈ primes f, ∀ n : ℕ, (⇑f)^[n] (f x) ≠ genericPoint X := by
    intro x hx n heq
    have hh := height_iterate π f (f x) n
    have hfx : Order.height (f x) = 1 := (height_image π f x).trans hx.1
    rw [heq, hgen2, hfx] at hh
    exact (by decide : (2 : ℕ∞) ≠ 1) hh
  have hgen_notin : genericPoint X ∉ T := by
    intro hmem
    obtain ⟨x, hx, hmem'⟩ := mem_iUnion₂.mp hmem
    obtain ⟨m, n, hmn, heq⟩ := hpcf x hx
    let S : Set X := range fun k : ℕ => (⇑f)^[k] x
    have hSfin : S.Finite := by
      have hrep : (⇑f)^[m + (n - m)] x = (⇑f)^[m] x := by
        rw [Nat.add_sub_of_le hmn.le, heq]
      refine ((Set.finite_Iio (m + (n - m))).image fun k => (⇑f)^[k] x).subset ?_
      rintro _ ⟨k, rfl⟩
      induction k using Nat.strong_induction_on with
      | h k ih =>
        by_cases hk : k < m + (n - m)
        · exact mem_image_of_mem _ hk
        · have hstep : (⇑f)^[k] x = (⇑f)^[k - (n - m)] x := by
            conv_lhs => rw [show k = (k - (m + (n - m))) + (m + (n - m)) by omega,
              Function.iterate_add_apply, hrep]
            rw [← Function.iterate_add_apply, show k - (m + (n - m)) + m = k - (n - m) by omega]
          exact mem_of_eq_of_mem hstep (ih (k - (n - m)) (by omega))
    have hsub : hull f (f x) ⊆ ⋃ y ∈ S, closure {y} := by
      apply hull_subset (hSfin.isClosed_biUnion fun _ _ => isClosed_closure)
      intro k
      exact mem_iUnion₂.mpr ⟨_, ⟨k + 1, rfl⟩, subset_closure rfl⟩
    obtain ⟨y, ⟨k, rfl⟩, hsp⟩ := mem_iUnion₂.mp (hsub hmem')
    have hy_eq : (⇑f)^[k] x = genericPoint X := by
      have h1 : (⇑f)^[k] x ⤳ genericPoint X := specializes_iff_mem_closure.mpr hsp
      exact (h1.antisymm (genericPoint_specializes _)).eq
    cases k with
    | zero =>
      have hx_eq : x = genericPoint X := by simpa using hy_eq
      have hfx_eq : f x = genericPoint X := by
        rw [hx_eq]
        exact f.genericPoint_map
      exact hgen_ne x hx 0 (by rw [iterate_zero_apply, hfx_eq])
    | succ k =>
      have hh := height_iterate π f x (k + 1)
      rw [hy_eq, hgen2, hx.1] at hh
      exact (by decide : ¬ (2 : ℕ∞) = 1) hh
  refine ⟨T, hT_closed, fun huniv => hgen_notin (huniv.ge trivial), ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hmem⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨y, hy, hull_maps f.continuous _ hmem⟩
  · intro x hx
    by_contra hns
    have hnot_etale : ¬ f.EtaleAt x := fun he =>
      hns (Scheme.Hom.etaleAt_iff_rdim.mp he).1
    obtain ⟨y, hy, hxy⟩ := critical_cover f π dim hf hnot_etale
    exact hx (mem_iUnion₂.mpr ⟨y, hy,
      ((specializes_iff_mem_closure.mpr hxy).map f.continuous).mem_closed
        isClosed_closure (in_hull f (f y) 0)⟩)

end PCFEquivalences

section Theorem16

/-! ### Theorem 1.6 (`th:G`): PCF polarized surfaces -/

/-- **Theorem 1.6 (`th:G`)**: Every PCF polarized endomorphism of a smooth projective
geometrically integral surface in characteristic zero satisfies `FieldDML`. -/
theorem pcf_polarized_surface_fieldDML {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ)))
    (hpcf : IsPCF f) :
    FieldDML π f hf := by
  have : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  have := polarized_dominant π dim f hf hH (by omega : 0 < d) hpol
  have := polarized_finite π dim f hf hH (by omega : 0 < d) hpol
  exact projective_branch_dml π dim f hf hpcf

/-- **Theorem 1.6 (`th:G`)** (geometric PCF over `AlgebraicClosure K`): Every geometrically
PCF polarized endomorphism of a smooth projective geometrically integral surface in
characteristic zero satisfies `FieldDML`. -/
theorem geom_pcf_polarized_surface_fieldDML {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ)))
    (hpcf : IsGeomPCF π f hf) :
    FieldDML π f hf := by
  have : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  have := polarized_dominant π dim f hf hH (by omega : 0 < d) hpol
  have := polarized_finite π dim f hf hH (by omega : 0 < d) hpol
  exact projective_branch_dml π dim f hf (isPCF_of_isGeomPCF π dim f hf hpcf)

/-- **Theorem 1.6 (`th:G`)** (`[AlgebraicGeometry.IsIntegral X]` + `[GeometricallyIntegral π]`). -/
theorem pcf_polarized_integral_surface_fieldDML {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ)))
    (hpcf : IsPCF f) :
    FieldDML π f hf :=
  pcf_polarized_surface_fieldDML π dim f hf hH hd hpol hpcf

/-- **Theorem 1.6 (`th:G`)** (`[AlgebraicGeometry.IsIntegral X]` + geometric PCF over
`AlgebraicClosure K`). -/
theorem geom_pcf_polarized_integral_surface_fieldDML {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ)))
    (hpcf : IsGeomPCF π f hf) :
    FieldDML π f hf :=
  geom_pcf_polarized_surface_fieldDML π dim f hf hH hd hpol hpcf

/-- Scheme-level DML corollary of Theorem 1.6 (`th:G`). -/
theorem pcf_polarized_surface_schemeDML {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ)))
    (hpcf : IsPCF f) :
    SchemeDML f :=
  FieldDML.to_scheme π f hf (pcf_polarized_surface_fieldDML π dim f hf hH hd hpol hpcf)

/-- Scheme-level DML corollary of Theorem 1.6 (`th:G`), geometric PCF form. -/
theorem geom_pcf_polarized_surface_schemeDML {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ)))
    (hpcf : IsGeomPCF π f hf) :
    SchemeDML f :=
  FieldDML.to_scheme π f hf (geom_pcf_polarized_surface_fieldDML π dim f hf hH hd hpol hpcf)

/-- Combined Theorem 1.6 (`th:G`): equivalence of PCF over `K` and over `AlgebraicClosure K`,
together with `FieldDML`, `SchemeDML`, and `Confined`. -/
theorem pcf_polarized_surface_theorem {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ))) :
    (IsPCF f ↔ IsGeomPCF π f hf) ∧
    (IsPCF f → FieldDML π f hf) ∧
    (IsGeomPCF π f hf → FieldDML π f hf) ∧
    (IsPCF f → Confined X f) ∧
    (IsPCF f → SchemeDML f) ∧
    (IsGeomPCF π f hf → SchemeDML f) := by
  have : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  have := polarized_dominant π dim f hf hH (by omega : 0 < d) hpol
  have := polarized_finite π dim f hf hH (by omega : 0 < d) hpol
  exact ⟨isPCF_iff_geomPCF π dim f hf,
    pcf_polarized_surface_fieldDML π dim f hf hH hd hpol,
    geom_pcf_polarized_surface_fieldDML π dim f hf hH hd hpol,
    confined_of_isPCF π dim f hf,
    pcf_polarized_surface_schemeDML π dim f hf hH hd hpol,
    geom_pcf_polarized_surface_schemeDML π dim f hf hH hd hpol⟩

/-! ### General non-polarized / non-dominant / quasi-projective PCF surfaces -/

/-- General PCF surface DML (no polarization or dominance required). -/
theorem pcf_surface_fieldDML {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (hpcf : IsPCF f) :
    FieldDML π f hf := by
  have : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  exact projective_branch_dml π dim f hf hpcf

/-- General geometrically PCF surface DML (no polarization or dominance required). -/
theorem geom_pcf_surface_fieldDML {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (hpcf : IsGeomPCF π f hf) :
    FieldDML π f hf := by
  obtain ⟨hqproj, hqgi, hYdim⟩ := geom_properties π dim
  have sq : IsPullback (geomProj π) (geomπ π) π (geomBase K) := .of_hasPullback ..
  exact FieldDML.descend hf sq (Extension.over π f hf (geomBase K))
    (Extension.square π f hf (geomBase K)).w.symm
    (projective_branch_dml (geomπ π) hYdim _ _ hpcf)

/-- General PCF surface DML for `[AlgebraicGeometry.IsIntegral X]`. -/
theorem pcf_integral_surface_fieldDML {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (hpcf : IsPCF f) :
    FieldDML π f hf :=
  pcf_surface_fieldDML π dim f hf hpcf

/-- General geometrically PCF surface DML for `[AlgebraicGeometry.IsIntegral X]`. -/
theorem geom_pcf_integral_surface_fieldDML {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (hpcf : IsGeomPCF π f hf) :
    FieldDML π f hf :=
  geom_pcf_surface_fieldDML π dim f hf hpcf

/-- Quasi-projective confined smooth surface DML. -/
theorem confined_surface_fieldDML {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [IrreducibleSpace X] (π : X ⟶ Sp K) [IsQuasiProjective π] [Smooth π]
    (hd : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (hc : Confined X f) :
    FieldDML π f hf :=
  postcritical_field_dml π hd f hf hc

/-- Quasi-projective non-dense critical orbit smooth surface DML. -/
theorem nondense_critical_surface_fieldDML {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [IrreducibleSpace X] (π : X ⟶ Sp K) [IsQuasiProjective π] [Smooth π]
    (hd : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (h : ∀ x, ¬ f.SmoothAt x → hull f (f x) ≠ univ) :
    FieldDML π f hf :=
  nondense_critical_field_dml π hd f hf h

end Theorem16

end DML.PCF
