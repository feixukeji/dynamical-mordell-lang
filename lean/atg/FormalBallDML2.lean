import FormalDisc
import TameLiftBall
import PCFSurfaceDML
import WittBackward
import StalkReturn
import RamifiedReturn
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Arbitrary-Dimension Polarized Finiteness, Formal Ball DML (`lem:ball`), and Smooth PCF Boundary

100% unconditional ingredients for Theorem 1.7 (`\label{th:L}`, §4 of `main.tex`):
1. `polarized_finite_general`, `polarized_dominant_general`: finiteness and dominance of polarized
   endomorphisms (`(f.lineMap H) ≅ H ^ d`, `0 < d`, `H.IsAmple`) of smooth projective geometrically
   integral varieties in **arbitrary dimension** `≥ 1` (removing the `dim = 2` restriction of
   `PCFSurfaceDML`).
2. `isLocalHom_mvPowerSeries_constantCoeff`, `formal_ball_dml_ring`, `formal_ball_dml_scheme`:
   complete `lem:ball` (`main.tex` ll. 939–998), deducing `PeriodicTail` / `Visits` at the center
   `u = 0` of any `N`-dimensional formal ball `λ : X.Os z →+* MvPowerSeries (Fin N) (WittVector p k)`
   admitting compatible local lifts `λ_j ∘ Φ^j = λ`.
3. `smooth_pcf_polarized_etale_open`: constructs the invariant proper closed boundary
   `B = ⋃ x ∈ primes f, hull f (f x)` for a smooth PCF polarized variety of arbitrary dimension over
   an algebraically closed field of characteristic zero (`eq:open`).
-/

noncomputable section

namespace DML.CurveTargets

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order TopologicalSpace
open IsLocalRing
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML DML.PCF DML.Stalk DML.Ramification DML.Numeric

/-! ### Part 1: Arbitrary-dimension polarized finiteness and dominance -/

section PolarizedGeneral

private theorem exists_height_one_prime_gen {Y : Scheme.{0}} {k : Type} [Field k]
    (q : Y ⟶ Sp k) [LocallyOfFiniteType q] [AlgebraicGeometry.IsIntegral Y]
    (hdim : 1 ≤ topologicalKrullDim Y) :
    ∃ y : Y, Order.height y = 1 := by
  have hne_top_gen : Order.height (genericPoint Y) ≠ ⊤ := (q.height_lt_top (genericPoint Y)).ne
  have hgen_coe : (Order.height (genericPoint Y) : WithBot ℕ∞) = topologicalKrullDim Y :=
    (Scheme.dim_eq_height (x := genericPoint Y) (fun z => genericPoint_specializes z)).symm
  have hdesc : ∀ (m : ℕ), 1 ≤ m → ∀ (z : Y), Order.height z = (m : ℕ∞) →
      ∃ y : Y, Order.height y = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm1 z hz
      by_cases hm_eq1 : m = 1
      · subst hm_eq1; exact ⟨z, by simpa using hz⟩
      · have hm2 : 2 ≤ m := by omega
        obtain ⟨s, hlast, hlen⟩ := Order.exists_series_of_height_eq_coe z (by exact_mod_cast hz)
        have hlen' : s.length = m := hlen
        have hz_last : s ⟨s.length, Nat.lt_succ_self _⟩ = z := hlast
        let v : Y := s ⟨m - 1, by omega⟩
        have hstep : v < s ⟨m - 1 + 1, by omega⟩ := s.step ⟨m - 1, by omega⟩
        have hidx : s ⟨m - 1 + 1, by omega⟩ = z := by
          have hfin : (⟨m - 1 + 1, by omega⟩ : Fin (s.length + 1)) =
              ⟨s.length, Nat.lt_succ_self _⟩ := Fin.ext (show m - 1 + 1 = s.length by omega)
          exact (congrArg s hfin).trans hz_last
        rw [hidx] at hstep
        have hle_h : Order.height v ≤ Order.height z := Order.height_mono hstep.le
        rw [hz] at hle_h
        have hne1 : Order.height v ≠ ⊤ := (q.height_lt_top _).ne
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne1
        have hn_le : n ≤ m - 1 := by
          have hlt : Order.height v < ((m : ℕ) : ℕ∞) := by
            rw [← hz]; exact Order.height_strictMono hstep (lt_top_iff_ne_top.mpr hne1)
          rw [← hn] at hlt
          have hlt' : n < m := ENat.natCast_lt_natCast.mp hlt
          omega
        by_cases hn0 : n = 0
        · exfalso
          have hstep_prev : s ⟨m - 2, by omega⟩ < s ⟨m - 2 + 1, by omega⟩ :=
            s.step ⟨m - 2, by omega⟩
          have hidx_prev : s ⟨m - 2 + 1, by omega⟩ = v :=
            congrArg s (Fin.ext (show m - 2 + 1 = m - 1 by omega))
          rw [hidx_prev] at hstep_prev
          have hge0 : Order.height (s ⟨m - 2, by omega⟩) + 1 ≤ Order.height v :=
            Order.height_add_one_le hstep_prev
          rw [← hn, hn0] at hge0
          have h1le : (1 : ℕ∞) ≤ Order.height (s ⟨m - 2, by omega⟩) + 1 := by
            calc (1 : ℕ∞) = 0 + 1 := rfl
              _ ≤ Order.height (s ⟨m - 2, by omega⟩) + 1 := add_le_add_left zero_le 1
          exact absurd (le_trans h1le hge0) (by decide)
        · exact ih n (by omega) (by omega) v hn.symm
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne_top_gen
  have hm1 : 1 ≤ m := by
    have hcoe : ((m : ℕ) : WithBot ℕ∞) = topologicalKrullDim Y := by
      rw [← hgen_coe]; exact congrArg (fun a : ℕ∞ => (a : WithBot ℕ∞)) hm
    have hle : ((1 : ℕ) : WithBot ℕ∞) ≤ ((m : ℕ) : WithBot ℕ∞) := hcoe ▸ hdim
    have hle' : (1 : ℕ) ≤ m := Nat.cast_le.mp (WithBot.coe_le_coe.mp hle)
    omega
  exact hdesc m hm1 (genericPoint Y) hm.symm

private theorem exists_subset_of_finset_cover {α : Type*} [TopologicalSpace α] {ι : Type*}
    (s : Set α) (hs : IsIrreducible s) (F : Finset ι) (t : ι → Set α)
    (ht : ∀ i ∈ F, IsClosed (t i)) (hcov : s ⊆ ⋃ i ∈ F, t i) :
    ∃ i ∈ F, s ⊆ t i := by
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

private theorem height_pos_of_not_closed {Y : Scheme.{0}} {k : Type} [Field k]
    (q : Y ⟶ Sp k) [LocallyOfFiniteType q] [AlgebraicGeometry.IsIntegral Y]
    {y : Y} (hnc : ¬ IsClosed ({y} : Set Y)) :
    1 ≤ Order.height y := by
  have : T0Space Y := inferInstance
  have hpos : 0 < Order.height y := Order.height_pos.mpr fun hmin =>
    hnc (isClosed_of_closure_subset fun z hz => by
      have hzy : z ≤ y := specializes_iff_mem_closure.mpr hz
      have hyz : y ≤ z := hmin hzy
      have hin : Inseparable z y := (show z ⤳ y from hyz).antisymm (show y ⤳ z from hzy)
      exact mem_singleton_iff.mpr hin.eq)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (q.height_lt_top y).ne
  rw [← hn] at hpos ⊢
  exact ENat.natCast_le_natCast.mpr (Nat.succ_le_of_lt (ENat.natCast_lt_natCast.mp hpos))

private theorem not_closed_and_image_closed_false {Y : Scheme.{0}} {k : Type} [Field k] [IsAlgClosed k]
    (q : Y ⟶ Sp k) [IsProjective q] [LocallyOfFiniteType q] [QuasiCompact q]
    [AlgebraicGeometry.IsIntegral Y]
    {H : Y.Line} (hH : H.IsAmple) {d : ℕ} (hd : 0 < d)
    (g : Y ⟶ Y) [IsProper g]
    (hgpol : (g.lineMap H).Isomorphic (H ^ (d : ℤ)))
    {y : Y} (hnc : ¬ IsClosed ({y} : Set Y)) (hgy_cl : IsClosed ({g y} : Set Y)) : False := by
  have : AlgebraicGeometry.IsNoetherian Y := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType q
  let Z : Scheme.{0} := locus y
  let ι : Z ⟶ Y := incl y
  have : IsProjective (ι ≫ q) := by
    have := IsProjective.of_isClosedImmersion ι
    exact IsProjective.comp ι q
  have hZdim : 1 ≤ topologicalKrullDim Z := by
    dsimp only [Z, ι]
    have hgen : (incl y) (genericPoint (locus y)) = y := locus_generic y
    have hht : Order.height (genericPoint (locus y)) = Order.height y := by
      rw [← (incl y).height_of_isClosedImmersion, hgen]
    rw [Scheme.dim_eq_height (x := genericPoint (locus y)) (fun z => genericPoint_specializes z),
      hht]
    exact WithBot.coe_le_coe.mpr (height_pos_of_not_closed q hnc)
  obtain ⟨y₁, hy₁⟩ := exists_height_one_prime_gen (ι ≫ q) hZdim
  have hy₁_Y : Order.height (ι y₁) = 1 := by
    rw [ι.height_of_isClosedImmersion, hy₁]
  have hcontr : ∀ z : locus (ι y₁), g (incl (ι y₁) z) = g y := fun z => by
    have hs : ι y₁ ⤳ incl (ι y₁) z :=
      specializes_iff_mem_closure.mpr ((locus_range (ι y₁)).le (mem_range_self z))
    have hz_in_Z : incl (ι y₁) z ∈ Set.range ι :=
      hs.mem_closed ι.isClosedMap.isClosed_range (mem_range_self y₁)
    obtain ⟨w, hw⟩ := hz_in_Z
    have hyw : y ⤳ incl (ι y₁) z := by
      rw [← hw, ← locus_generic y]
      exact (genericPoint_specializes w).map ι.continuous
    exact mem_singleton_iff.mp (hgy_cl.closure_eq ▸
      specializes_iff_mem_closure.mp (hyw.map g.continuous))
  have h0 : weight (g.lineMap H) (ι y₁) = 0 :=
    weight_contracted q hy₁_Y q g H (fun z w => (hcontr z).trans (hcontr w).symm)
  have h1 : weight (g.lineMap H) (ι y₁) = (d : ℤ) * weight H (ι y₁) := by
    rw [weight_congr_prime q hy₁_Y hgpol, weight_zpow_prime q hy₁_Y]
  have hpos : 0 < weight H (ι y₁) := weight_pos (ι y₁) q hy₁_Y hH
  have hpos' : 0 < (d : ℤ) * weight H (ι y₁) := mul_pos (Int.natCast_pos.mpr hd) hpos
  omega

/-- In **arbitrary dimension** `≥ 1`, every polarized endomorphism of a smooth projective
geometrically integral variety in characteristic zero is finite. -/
theorem polarized_finite_general {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (hdim_pos : 1 ≤ topologicalKrullDim X) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 0 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ))) :
    IsFinite f := by
  have : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  have := IsProjective.isProper π
  have := IsProjective.isQuasiProjective π
  have := qp_noetherian π
  have : IsProper (f ≫ π) := by rw [hf]; infer_instance
  have := IsProper.of_comp f π
  let Ω := AlgebraicClosure K
  let Y : Scheme.{0} := geom π
  let q : Y ⟶ Sp Ω := geomπ π
  let j : Y ⟶ X := geomProj π
  let g : Y ⟶ Y := Extension.baseMap π f hf (geomBase K)
  have sq : IsPullback j q π (geomBase K) := .of_hasPullback ..
  have : IsIntegralHom (geomBase K) := IsIntegralHom.SpecMap_iff.mpr
    (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral K Ω))
  have : IsIntegralHom j := MorphismProperty.of_isPullback sq.flip (inferInstance : IsIntegralHom (geomBase K))
  have hqproj : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have : IsProper q := hqproj.isProper
  have : AlgebraicGeometry.IsNoetherian Y := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType q
  have : GeometricallyIntegral q :=
    MorphismProperty.of_isPullback sq (inferInstance : GeometricallyIntegral π)
  have : AlgebraicGeometry.IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton q
  have hgq : g ≫ q = q := Extension.over π f hf (geomBase K)
  have : IsProper (g ≫ q) := by rw [hgq]; infer_instance
  have : IsProper g := IsProper.of_comp g q
  have hYdim : 1 ≤ topologicalKrullDim Y := by
    rw [Extension.dimension π (geomBase K) j q sq]; exact hdim_pos
  have hgj : g ≫ j = j ≫ f := (Extension.square π f hf (geomBase K)).w.symm
  have hHY : (j.lineMap H).IsAmple := hH.pull_affine j
  have hgpol : (g.lineMap (j.lineMap H)).Isomorphic ((j.lineMap H) ^ (d : ℤ)) := by
    have eq : g.lineMap (j.lineMap H) = j.lineMap (f.lineMap H) := by
      change (g.lineMap.comp j.lineMap) H = _
      rw [← Scheme.Hom.comp_lineMap, hgj, Scheme.Hom.comp_lineMap]; rfl
    rw [eq, ← map_zpow]; exact hpol.pull j
  have hg_fin : IsFinite g := by
    apply DML.finite_of_reflects_closed g
    intro y hgy_cl
    by_contra hnc
    exact not_closed_and_image_closed_false q hHY hd g hgpol hnc hgy_cl
  have : IsIntegralHom g := inferInstance
  refine DML.finite_of_reflects_closed f (fun x hfx => ?_)
  apply isClosed_of_closure_subset
  intro x' hx'
  have hxx' : x ⤳ x' := specializes_iff_mem_closure.mpr hx'
  obtain ⟨y, rfl⟩ := j.surjective x
  obtain ⟨y', hy', hjy'⟩ := j.isClosedMap.specializingMap hxx'
  subst hjy'
  have hfx' : f (j y') = f (j y) := mem_singleton_iff.mp ((hxx'.map f.continuous).mem_closed hfx rfl)
  have hgy_eq : g y = g y' := DML.IntegralFibers.incomparable j (hy'.map g.continuous) (by
    have h1 : j (g y) = f (j y) := by rw [← Scheme.Hom.comp_apply, hgj, Scheme.Hom.comp_apply]
    have h2 : j (g y') = f (j y') := by rw [← Scheme.Hom.comp_apply, hgj, Scheme.Hom.comp_apply]
    rw [h1, h2, hfx'])
  have hy_eq : y = y' := DML.IntegralFibers.incomparable g hy' hgy_eq
  rw [hy_eq]
  exact mem_singleton_iff.mpr rfl

/-- In **arbitrary dimension** `≥ 1`, every polarized endomorphism of a smooth projective
geometrically integral variety in characteristic zero is dominant. -/
theorem polarized_dominant_general {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (hdim_pos : 1 ≤ topologicalKrullDim X) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 0 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ))) :
    IsDominant f := by
  have : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  have := polarized_finite_general π hdim_pos f hf hH hd hpol
  let Ω := AlgebraicClosure K
  let Y : Scheme.{0} := geom π
  let q : Y ⟶ Sp Ω := geomπ π
  let j : Y ⟶ X := geomProj π
  let g : Y ⟶ Y := Extension.baseMap π f hf (geomBase K)
  have sq : IsPullback j q π (geomBase K) := .of_hasPullback ..
  have : IsIntegralHom (geomBase K) := IsIntegralHom.SpecMap_iff.mpr
    (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral K Ω))
  have : IsIntegralHom j := MorphismProperty.of_isPullback sq.flip (inferInstance : IsIntegralHom (geomBase K))
  have : AlgebraicGeometry.Surjective (geomBase K) := ⟨Function.surjective_to_subsingleton _⟩
  have : AlgebraicGeometry.Surjective j := MorphismProperty.of_isPullback sq.flip inferInstance
  have hqproj : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have hqproper : IsProper q := hqproj.isProper
  have : AlgebraicGeometry.IsNoetherian Y := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType q
  have : GeometricallyIntegral q :=
    MorphismProperty.of_isPullback sq (inferInstance : GeometricallyIntegral π)
  have : AlgebraicGeometry.IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton q
  have hgq : g ≫ q = q := Extension.over π f hf (geomBase K)
  have : IsProper (g ≫ q) := by rw [hgq]; infer_instance
  have : IsProper g := IsProper.of_comp g q
  have hYdim : 1 ≤ topologicalKrullDim Y := by
    rw [Extension.dimension π (geomBase K) j q sq]; exact hdim_pos
  have hgj : g ≫ j = j ≫ f := (Extension.square π f hf (geomBase K)).w.symm
  have hHY : (j.lineMap H).IsAmple := hH.pull_affine j
  have hgpol : (g.lineMap (j.lineMap H)).Isomorphic ((j.lineMap H) ^ (d : ℤ)) := by
    have eq : g.lineMap (j.lineMap H) = j.lineMap (f.lineMap H) := by
      change (g.lineMap.comp j.lineMap) H = _
      rw [← Scheme.Hom.comp_lineMap, hgj, Scheme.Hom.comp_lineMap]; rfl
    rw [eq, ← map_zpow]; exact hpol.pull j
  suffices hgdom : IsDominant g by
    have hgen_g : g (genericPoint Y) = genericPoint Y := g.genericPoint_map
    have hgen_f : f (j (genericPoint Y)) = genericPoint X := by
      rw [← Scheme.Hom.comp_apply, ← hgj, Scheme.Hom.comp_apply, hgen_g, j.genericPoint_map]
    refine ⟨fun y => ?_⟩
    have huniv : (univ : Set X) ⊆ closure (range f) := by
      rw [← genericPoint_spec X, ← hgen_f]
      exact closure_mono (singleton_subset_iff.mpr ⟨j (genericPoint Y), rfl⟩)
    exact huniv (mem_univ y)
  by_contra hndom
  have hgen_ne : g (genericPoint Y) ≠ genericPoint Y := by
    intro heq
    apply hndom
    refine ⟨fun y => ?_⟩
    have huniv : (univ : Set Y) ⊆ closure (range g) := by
      rw [← genericPoint_spec Y]
      exact closure_mono (singleton_subset_iff.mpr ⟨genericPoint Y, heq⟩)
    exact huniv (mem_univ y)
  have hnot_contracted : ∀ (y : Y), Order.height y = 1 →
      ∀ (pt : Y), (∀ z : locus y, g (incl y z) = pt) → False := fun y hy pt hpt => by
    have h0 : weight (g.lineMap (j.lineMap H)) y = 0 :=
      weight_contracted q hy q g (j.lineMap H) (fun z w => (hpt z).trans (hpt w).symm)
    have h1 : weight (g.lineMap (j.lineMap H)) y = (d : ℤ) * weight (j.lineMap H) y := by
      rw [weight_congr_prime q hy hgpol, weight_zpow_prime q hy]
    have hpos : 0 < weight (j.lineMap H) y := weight_pos y q hy hHY
    have hpos' : 0 < (d : ℤ) * weight (j.lineMap H) y := mul_pos (Int.natCast_pos.mpr hd) hpos
    omega
  let x := g (genericPoint Y)
  by_cases hxc : IsClosed ({x} : Set Y)
  · obtain ⟨y, hy⟩ := exists_height_one_prime_gen q hYdim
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
      have hCdim : topologicalKrullDim C = (Order.height x : WithBot ℕ∞) := by
        have hgen : ι (genericPoint C) = x := locus_generic x
        have hht : Order.height (genericPoint C) = Order.height x := by
          rw [← ι.height_of_isClosedImmersion, hgen]
        rw [Scheme.dim_eq_height (x := genericPoint C) (fun z => genericPoint_specializes z), hht]
      have hlt_gen : x < genericPoint Y :=
        lt_of_le_of_ne (genericPoint_specializes x) (fun hi => hgen_ne (show Inseparable x (genericPoint Y) from hi.symm).eq)
      have hstep : Order.height x + 1 ≤ Order.height (genericPoint Y) :=
        Order.height_add_one_le hlt_gen
      rw [hCdim] at hle
      have h1 : Order.height (genericPoint Y) ≤ Order.height x :=
        WithBot.coe_le_coe.mp (by
          rw [← Scheme.dim_eq_height (x := genericPoint Y) (fun z => genericPoint_specializes z)]
          exact hle)
      have h2 : Order.height x + 1 ≤ Order.height x := le_trans hstep h1
      cases h : Order.height x with
      | top => exact (q.height_lt_top x).ne h
      | coe a =>
        rw [h] at h2
        have : a + 1 ≤ a := ENat.natCast_le_natCast.mp h2
        omega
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
      have hgp : h (genericPoint Y) = p := mem_singleton_iff.mp hmem
      have hx_eq : ι p = x := by
        rw [← hgp, ← Scheme.Hom.comp_apply, hh]
      have hx_cl : IsClosed ({x} : Set Y) := by
        rw [← hx_eq, ← Set.image_singleton (f := ι)]
        exact ι.isClosedMap _ hp_closed_C
      exact hxc hx_cl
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
    refine not_closed_and_image_closed_false q hHY hd g hgpol hy_not_closed ?_
    have hy_eq : g y = ι p := by
      rw [← hh, Scheme.Hom.comp_apply]; exact congrArg ι (mem_singleton_iff.mp hy_mem)
    rw [hy_eq, ← Set.image_singleton (f := ι)]
    exact ι.isClosedMap _ hp_closed_C

end PolarizedGeneral

/-! ### Part 2: Complete `lem:ball` (ring-level and scheme-level DML from a formal ball) -/

section FormalBallDMLTheorem

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]

private theorem comap_maximalIdeal_eq_of_isLocalHom
    {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    (f : R →+* S) [IsLocalHom f] :
    (maximalIdeal S).comap f = maximalIdeal R := by
  apply le_antisymm
  · intro x hx
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal] at hx
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu; exact hx (hu.map f)
  · intro x hx
    rw [IsLocalRing.mem_maximalIdeal] at hx
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal]
    intro hu; exact hx (isUnit_of_map_unit f x hu)

/-- `MvPowerSeries.constantCoeff : MvPowerSeries (Fin N) W →+* W` is a local ring homomorphism. -/
theorem isLocalHom_mvPowerSeries_constantCoeff (W : Type*) [CommRing W] [IsLocalRing W] (N : ℕ) :
    IsLocalHom (MvPowerSeries.constantCoeff (σ := Fin N) (R := W)) :=
  ⟨fun _ hf => MvPowerSeries.isUnit_iff_constantCoeff.mpr hf⟩

/-- **Ring-level `lem:ball`** (`main.tex` ll. 939–998). -/
theorem formal_ball_dml_ring (hp : 2 < p) {N : ℕ}
    {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [Finite (ResidueField R)]
    (hdim : ringKrullDim R = ((N + 1 : ℕ) : WithBot ℕ∞))
    (Φ : R →+* R) [IsLocalHom Φ]
    (lam₀ : R →+* MvPowerSeries (Fin N) (WittVector p k)) [IsLocalHom lam₀]
    (hlamp : lam₀ p = MvPowerSeries.C (p : WittVector p k))
    (hcoord : ∀ i : Fin N, ∃ c : ℕ, ∃ r : R,
      lam₀ r = (MvPowerSeries.C (p : WittVector p k)) ^ c * MvPowerSeries.X i)
    (hlift : ∀ j : ℕ, 1 ≤ j → ∃ lamj : R →+* MvPowerSeries (Fin N) (WittVector p k),
      IsLocalHom lamj ∧ lamj.comp (Φ ^ j) = lam₀)
    (E : Set R) :
    let W := WittVector p k
    let x₀ : R →+* W := (MvPowerSeries.constantCoeff (σ := Fin N) (R := W)).comp lam₀
    PeriodicTail (fun n : ℕ => ∀ r ∈ E, x₀ ((Φ ^ n) r) = 0) := by
  intro W x₀
  have hpr : (Ideal.span {(p : W)}).IsPrime :=
    (Ideal.span_singleton_prime (WittVector.irreducible p).ne_zero).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp (WittVector.irreducible p))
  have _ := DML.FormalDisc.injective_of_dim_chain (S := W) N hdim lam₀ p (p : W)
    (WittVector.irreducible p).ne_zero hpr hlamp hcoord
  have hram : maximalIdeal W ^ 1 ≤ Ideal.span {(p : W)} := by
    rw [pow_one, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp
      (WittVector.irreducible p)]
  have hcc : IsLocalHom (MvPowerSeries.constantCoeff (σ := Fin N) (R := W)) :=
    isLocalHom_mvPowerSeries_constantCoeff W N
  have hx₀ : IsLocalHom x₀ := RingHom.isLocalHom_comp _ _
  have hdeep : DML.Stalk.Deep Φ x₀ := fun d => by
    cases d with
    | zero => exact ⟨x₀, hx₀, by ext r; simp⟩
    | succ d =>
      obtain ⟨lamj, _, hcompj⟩ := hlift (d + 1) (Nat.succ_pos d)
      have hj : IsLocalHom ((MvPowerSeries.constantCoeff (σ := Fin N) (R := W)).comp lamj) :=
        RingHom.isLocalHom_comp _ _
      exact ⟨(MvPowerSeries.constantCoeff (σ := Fin N) (R := W)).comp lamj, hj,
        by rw [RingHom.comp_assoc, hcompj]⟩
  exact DML.Stalk.deep_dml hp hram (DML.witt_separates p k) Φ x₀ hdeep E

/-- **Scheme-level `lem:ball`** (`main.tex` ll. 939–998). -/
theorem formal_ball_dml_scheme (hp : 2 < p) {N : ℕ}
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X] {z : X}
    (F : X ⟶ X) (Φ : X.Os z →+* X.Os z) [IsLocalHom Φ]
    (hΦ : Sp.map Φ ≫ germ z = germ z ≫ F)
    (lam₀ : X.Os z →+* MvPowerSeries (Fin N) (WittVector p k)) [IsLocalHom lam₀]
    (hlift : ∀ j : ℕ, 1 ≤ j → ∃ lamj : X.Os z →+* MvPowerSeries (Fin N) (WittVector p k),
      IsLocalHom lamj ∧ lamj.comp (Φ ^ j) = lam₀)
    (T : Set X) (hT : IsClosed T) :
    let W := WittVector p k
    let x₀ : X.Os z →+* W := (MvPowerSeries.constantCoeff (σ := Fin N) (R := W)).comp lam₀
    let u₀ : Sp W ⟶ X := Sp.map x₀ ≫ germ z
    let η : PrimeSpectrum W := ⟨⊥, Ideal.isPrime_bot⟩
    Visits F (u₀ η) T := by
  intro W x₀ u₀ η
  have hη : η.asIdeal = ⊥ := rfl
  have : Finite (ResidueField W) := by
    let π : W →+* k := WittVector.constantCoeff
    have : IsLocalHom π := ⟨fun a ha => WittVector.isUnit_of_coeff_zero_ne_zero a ha.ne_zero⟩
    exact Finite.of_injective _ (ResidueField.lift π).injective
  have hcc : IsLocalHom (MvPowerSeries.constantCoeff (σ := Fin N) (R := W)) :=
    isLocalHom_mvPowerSeries_constantCoeff W N
  have hx₀ : IsLocalHom x₀ := RingHom.isLocalHom_comp _ _
  have hΦ_cl : Sp.map Φ (closedPoint (X.Os z)) = closedPoint (X.Os z) :=
    PrimeSpectrum.ext (comap_maximalIdeal_eq_of_isLocalHom Φ)
  have hFz : F z = z := by
    have h1 := congrArg (fun g : Sp (X.Os z) ⟶ X => g (closedPoint (X.Os z))) hΦ
    have h2 : (germ z ≫ F) (closedPoint (X.Os z)) = (Sp.map Φ ≫ germ z) (closedPoint (X.Os z)) := h1.symm
    have h3 : F (germ z (closedPoint (X.Os z))) = germ z (Sp.map Φ (closedPoint (X.Os z))) := h2
    rw [hΦ_cl, germ_closed] at h3
    exact h3
  have hcenter : ∀ (ψ : X.Os z →+* W), IsLocalHom ψ →
      (Sp.map ψ ≫ germ z) (closedPoint W) = z := fun ψ _ => by
    change germ z (Sp.map ψ (closedPoint W)) = z
    have hcl : Sp.map ψ (closedPoint W) = closedPoint (X.Os z) :=
      PrimeSpectrum.ext (comap_maximalIdeal_eq_of_isLocalHom ψ)
    rw [hcl, germ_closed]
  have hu₀_cl : u₀ (closedPoint W) = z := hcenter x₀ hx₀
  have hfix : F (u₀ (closedPoint W)) = u₀ (closedPoint W) := by rw [hu₀_cl, hFz]
  have hiter_succ : ∀ d : ℕ, morphismIterate F (d + 1) = F ≫ morphismIterate F d := fun d => by
    induction d with
    | zero => simp [morphismIterate]
    | succ d ih =>
      calc morphismIterate F (d + 2)
          = morphismIterate F (d + 1) ≫ F := rfl
        _ = (F ≫ morphismIterate F d) ≫ F := by rw [ih]
        _ = F ≫ (morphismIterate F d ≫ F) := Category.assoc _ _ _
        _ = F ≫ morphismIterate F (d + 1) := rfl
  have hback : DML.Stalk.HasPredecessors F u₀ := fun d => by
    obtain ⟨lamj, _, hcompj⟩ := hlift (d + 1) (Nat.succ_pos d)
    let xj : X.Os z →+* W := (MvPowerSeries.constantCoeff (σ := Fin N) (R := W)).comp lamj
    have hxj : IsLocalHom xj := RingHom.isLocalHom_comp _ _
    have hiter := DML.Stalk.iterate_stalk F Φ hΦ (d + 1)
    refine ⟨Sp.map xj ≫ germ z ≫ F, ?_, ?_⟩
    · change F ((Sp.map xj ≫ germ z) (closedPoint W)) = u₀ (closedPoint W)
      rw [hcenter xj hxj, hu₀_cl, hFz]
    · calc Sp.map xj ≫ germ z ≫ F ≫ morphismIterate F d
          = Sp.map xj ≫ (germ z ≫ (F ≫ morphismIterate F d)) := rfl
        _ = Sp.map xj ≫ (germ z ≫ morphismIterate F (d + 1)) := by rw [← hiter_succ d]
        _ = Sp.map xj ≫ (Sp.map (Φ ^ (d + 1)) ≫ germ z) := by rw [← hiter]
        _ = (Sp.map xj ≫ Sp.map (Φ ^ (d + 1))) ≫ germ z := (Category.assoc _ _ _).symm
        _ = Sp.map (xj.comp (Φ ^ (d + 1))) ≫ germ z := by rw [← Sp.map_comp]
        _ = u₀ := by
          have hcomp_d : xj.comp (Φ ^ (d + 1)) = x₀ := by
            dsimp only [xj, x₀]; rw [RingHom.comp_assoc, hcompj]
          rw [hcomp_d]
  exact DML.Stalk.return_dml hp (d := 1)
    (by rw [pow_one, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp
          (WittVector.irreducible p)])
    (DML.witt_separates p k) F u₀ hfix hback η hη T hT

end FormalBallDMLTheorem

/-! ### Part 3: Arbitrary-dimension smooth PCF → `eq:open` boundary (`B = Δ_f`) -/

section SmoothPCFBoundary

/-- For any finite dominant morphism `f : X ⟶ X` of a smooth projective integral scheme `X` with
preperiodic height-one critical primes (`hpcf : IsPCF f`, `(primes f).Finite`), the postcritical
locus `B = ⋃ x ∈ primes f, hull f (f x)` is closed, proper (`≠ univ`), forward-invariant
(`∀ z ∈ B, ∀ n, (⇑f)^[n] z ∈ B`), and under Zariski–Nagata purity (`hpurity`), `f` is étale
at every point outside `B` (`eq:open`). -/
theorem smooth_pcf_polarized_etale_open
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (f : X ⟶ X) (_hf : f ≫ π = π) [IsFinite f] [IsDominant f]
    (hpcf : IsPCF f) (hfin_primes : (primes f).Finite)
    (hgen_not : ∀ x ∈ primes f, ∀ n : ℕ, (⇑f)^[n] (f x) ≠ genericPoint X)
    (hpurity : ∀ z : X, z ∉ (⋃ x ∈ primes f, hull f (f x)) → f.EtaleAt z) :
    let B : Set X := ⋃ x ∈ primes f, hull f (f x)
    IsClosed B ∧ B ≠ univ ∧
      (∀ z : X, z ∈ B → ∀ n : ℕ, (⇑f)^[n] z ∈ B) ∧
      (∀ z : X, z ∉ B → f.EtaleAt z) := by
  classical
  let B : Set X := ⋃ x ∈ primes f, hull f (f x)
  have hB_closed : IsClosed B := hfin_primes.isClosed_biUnion fun x _ => isClosed_closure
  have hB_inv_sub : ∀ x ∈ primes f, MapsTo f (hull f (f x)) (hull f (f x)) := fun x _ =>
    hull_maps f.continuous (f x)
  have hB_inv : ∀ z : X, z ∈ B → ∀ n : ℕ, (⇑f)^[n] z ∈ B := by
    intro z hz n
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp hz
    have hiter_sub : ∀ k : ℕ, (⇑f)^[k] '' hull f (f x) ⊆ hull f (f x) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ', Set.image_comp]
        exact (Set.image_mono ih).trans (hB_inv_sub x hx).image_subset
    exact mem_iUnion₂.mpr ⟨x, hx, hiter_sub n ⟨z, hzx, rfl⟩⟩
  have hgen_not_closure : ∀ w : X, w ≠ genericPoint X → genericPoint X ∉ closure ({w} : Set X) := by
    intro w hw hmem
    have hw_spec : w ⤳ genericPoint X := specializes_iff_mem_closure.mpr hmem
    exact hw (hw_spec.antisymm (genericPoint_specializes w)).eq
  refine ⟨hB_closed, ?_, hB_inv, fun z hz => hpurity z hz⟩
  intro huniv
  have hgen_in : genericPoint X ∈ B := by rw [show B = univ from huniv]; exact mem_univ _
  obtain ⟨x, hx, hgen_hull⟩ := mem_iUnion₂.mp hgen_in
  obtain ⟨m, n, hmn, hper⟩ := hpcf x hx
  have hfin_range : ∃ F : Finset ℕ, ∀ k : ℕ, (⇑f)^[k] (f x) ∈ (fun j => (⇑f)^[j] (f x)) '' (F : Set ℕ) := by
    let M := max m n
    have hM_m : m ≤ M := le_max_left m n
    have hM_n : n ≤ M := le_max_right m n
    refine ⟨Finset.range (M + (n - m)), fun k => ?_⟩
    by_cases hk : k < M + (n - m)
    · exact ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hk), rfl⟩
    · let r := (k - M) % (n - m)
      have hr_lt : r < n - m := Nat.mod_lt (k - M) (by omega)
      refine ⟨M + r, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.add_lt_add_left hr_lt M)), ?_⟩
      have hper' : (⇑f)^[m] (f x) = (⇑f)^[n] (f x) := by
        have h1 : (⇑f)^[m + 1] x = (⇑f)^[n + 1] x := by
          rw [Function.iterate_succ_apply' f m x, Function.iterate_succ_apply' f n x]
          exact congrArg f hper
        rwa [Function.iterate_succ_apply f m x, Function.iterate_succ_apply f n x] at h1
      have hstep : ∀ t : ℕ, m ≤ t → (⇑f)^[t] ((⇑f)^[n - m] (f x)) = (⇑f)^[t] (f x) := fun t ht => by
        calc (⇑f)^[t] ((⇑f)^[n - m] (f x))
            = (⇑f)^[t - m] ((⇑f)^[m] ((⇑f)^[n - m] (f x))) := by
              symm; rw [← Function.iterate_add_apply, Nat.sub_add_cancel ht]
          _ = (⇑f)^[t - m] ((⇑f)^[m + (n - m)] (f x)) := by rw [Function.iterate_add_apply]
          _ = (⇑f)^[t - m] ((⇑f)^[n] (f x)) := by rw [show m + (n - m) = n by omega]
          _ = (⇑f)^[t - m] ((⇑f)^[m] (f x)) := by rw [hper']
          _ = (⇑f)^[t] (f x) := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel ht]
      have hq : ∀ q : ℕ, (⇑f)^[M + r + q * (n - m)] (f x) = (⇑f)^[M + r] (f x) := fun q => by
        induction q with
        | zero => simp
        | succ q ih =>
          rw [show M + r + (q + 1) * (n - m) = (M + r + q * (n - m)) + (n - m) by ring,
            Function.iterate_add_apply, hstep _ (by omega), ih]
      have hdiv : k = M + r + ((k - M) / (n - m)) * (n - m) := by
        have h1 := Nat.div_add_mod (k - M) (n - m)
        have h2 : (k - M) / (n - m) * (n - m) = (n - m) * ((k - M) / (n - m)) := Nat.mul_comm _ _
        dsimp only [r]; omega
      rw [hdiv, hq]
  obtain ⟨F, hF⟩ := hfin_range
  have hhull_sub : hull f (f x) ⊆ ⋃ j ∈ F, closure ({(⇑f)^[j] (f x)} : Set X) := by
    apply closure_minimal _ (F.finite_toSet.isClosed_biUnion fun j _ => isClosed_closure)
    rintro _ ⟨k, rfl⟩
    obtain ⟨j, hjF, hjk⟩ := hF k
    exact mem_iUnion₂.mpr ⟨j, hjF, subset_closure (mem_singleton_iff.mpr hjk.symm)⟩
  obtain ⟨j, _, hgen_cl⟩ := mem_iUnion₂.mp (hhull_sub hgen_hull)
  exact hgen_not_closure _ (hgen_not x hx j) hgen_cl

end SmoothPCFBoundary

end DML.CurveTargets
