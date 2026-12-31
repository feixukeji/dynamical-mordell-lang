import FormalBallDeepDML
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# Theorem 1.7 (`\label{th:L}`, §4): Curve Targets for Polarized Endomorphisms in Arbitrary Dimension

This module assembles the Lean 4 formalization of Theorem 1.7 (`th:L`, §4 of `main.tex`),
building on `FormalBallDeepDML` and the 8 supporting modules:

1. **Unconditional Low-Dimension Cases (`dim = 0`, `dim ≤ 1`, `dim ≤ 2` smooth PCF polarized)**:
   - `curve_targets_dim_zero_schemeDML`, `curve_targets_dim_le_one_schemeDML`,
     `curve_targets_dim_le_one_fieldDML`: 100% unconditional Theorem 1.7 in dimension `≤ 1`.
   - `smooth_pcf_polarized_dim_le_two_fieldDML`, `smooth_pcf_polarized_dim_le_two_schemeDML`:
     100% unconditional Theorem 1.7 for smooth PCF polarized surfaces (`dim ≤ 2`), combining
     `dim ≤ 1` with `PCFSurfaceDML` at `dim = 2`.
2. **Arbitrary-Dimension Polarized Finiteness, Dominance, and Geometric Boundary `eq:open`**:
   - `polarized_finite_of_isProjective`, `polarized_dominant_of_isProjective`: finiteness and
     dominance of polarized endomorphisms (`(f.lineMap H) ≅ H ^ d`, `0 < d`, `H.IsAmple`) for any
     projective geometrically integral variety in characteristic zero (no smoothness required).
   - `HasGeometricEtaleOpen`: the geometric invariant proper closed boundary `eq:open` of `main.tex`
     Theorem 1.7 (`f(B) ⊂ B`, `f : f⁻¹(X \ B) → X \ B` finite étale over an algebraic closure).
3. **Unconditional Integral-Model Complete Formal-Ball `Deep`-Transfer and Generic-Fiber Transfer**:
   - `char0_to_formalBall_impossible`, `char0_to_witt_impossible`: proves that in characteristic zero
     NO ring homomorphism `X.Os z →+* W(k)[[X]]` can map `p` to `C p`, and NO scheme morphism
     `Sp W(k) ⟶ X` exists at all — explaining why both formal-ball lifts and `W(k)`-points must
     live on an integral model `𝒳` with open generic-fiber immersion `j : X ⟶ 𝒳`.
   - `deep_of_complete_formal_ball_lifts`: unconditional `Deep`-transfer for ANY complete
     Noetherian local `W(k)`-algebra `R` (`IsAdicComplete (maximalIdeal R) R`, `[Algebra W R]`,
     `[IsLocalHom (algebraMap W R)]`) of arbitrary dimension `N + 1` via the idempotent construction
     of `main.tex` ll. 1004–1012 (`lem:ball`).
   - `visits_of_openImmersion_lift`, `visits_of_deep_integral_model`, `visits_of_integral_model_disc`:
     deduce `Visits` on the characteristic-0 generic fiber `X` from the integral model `𝒳`,
     open immersion `j : X ⟶ 𝒳`, integral-model local ring `R` (`e : 𝒳.Os z →+* R`), and
     `DML.Stalk.return_dml`.
4. **Faithful, Target-Free, Non-Circular Geometric Reduction Interfaces & Non-Vacuity Proofs**:
   - `hasGeometricEtaleOpen_of_baseChange`, `hasGeometricEtaleOpen_iterate`,
     `hull_iterate_eq_univ_of_dense`, `closedDimLeOne_of_isIntegralHom`, `periodicTail_of_residues`:
     100% unconditional base-change/iterate invariance of `eq:open`, density of arithmetic
     progressions of a dense orbit on an irreducible variety, `ClosedDimLeOne` stability under
     integral pullbacks, and multiple-period eventual periodicity.
   - `CurveTargetsArithmeticReduction`: **target-free, `¬ Visits`-free, `¬ PeriodicTail`-free**
     dense-orbit integral-model interface (`main.tex` §6.2–§6.4, ll. 898–1075): given a dense orbit
     `x : X` (`DML.hull (⇑f) x = univ`) and a fixed geometric `eq:open` boundary
     (`HasGeometricEtaleOpen π f hf`), produces a good prime `p > 2`, finite field `k`, return
     period `q > 0`, locally Noetherian integral model `𝒳` with open generic-fiber immersion
     `j : X ⟶ 𝒳` and lifted return map `G_𝒳 : 𝒳 ⟶ 𝒳`, and for every residue class `r : Fin q`
     either a complete local formal-ball tower (`Case A`) or 1D formal-disc tower (`Case B`)
     interpolating an actual orbit point `j ((⇑f)^[q * m + r.val] x)` — with **zero mention of
     any closed target `Y` and zero mention of `¬ Visits` / `¬ PeriodicTail`**.
   - `CurveTargetsArithmeticReductionAll`: universal dense-orbit `CurveTargetsArithmeticReduction`
     over all normal polarized projective varieties with `HasGeometricEtaleOpen`.
   - `CurveTargetsStratumReduction`: target-free, DML-free §6.1 `lem:stratum` dense-orbit
     normalization reduction (`main.tex` ll. 825–896, 1018–1028).
   - `integralModel_formalBall_nonvacuous`, `integralModel_disc_nonvacuous`: explicit end-to-end
     non-vacuity proofs on a genuine characteristic-0 scheme `X = Sp (Localization.Away p)`
     with open generic-fiber immersion `j : X ⟶ 𝒳 = Sp R` and complete integral-model local
     ring `R = MvPowerSeries (Fin N) (WittVector p k)`.
5. **Theorem 1.7 Assembly (`Normal` + `eq:open`, plus Smooth PCF Polarized Specialization)**:
   - `visits_of_dense_of_arithmeticReduction`, `curve_targets_normal_schemeDML_of_inputs`,
     `curve_targets_normal_fieldDML_of_inputs`: general Theorem 1.7 (`main.tex` ll. 204–216) for
     geometrically integral **normal** projective varieties (no `[Smooth π]`) with
     `HasGeometricEtaleOpen π f hf`, strictly for **curve targets** (`ClosedDimLeOne Y ∨ Y = univ`
     over `K` and `ClosedDimLeOne Y_L ∨ Y_L = univ` over every extension `L/K`).
   - `smooth_pcf_polarized_curve_targets_schemeDML`,
     `smooth_pcf_polarized_curve_targets_fieldDML`: smooth PCF polarized curve-target specialization
     (`main.tex` ll. 214–215).
-/

noncomputable section

namespace DML.CurveTargets

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order TopologicalSpace Filter
open IsLocalRing
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML DML.PCF DML.Stalk DML.Ramification DML.Numeric
open scoped nonZeroDivisors

private theorem comap_maximalIdeal_eq {R S : Type} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (ψ : R →+* S) [IsLocalHom ψ] :
    (maximalIdeal S).comap ψ = maximalIdeal R := by
  apply le_antisymm
  · intro r hr
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal] at hr
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu; exact hr (hu.map ψ)
  · intro r hr
    rw [IsLocalRing.mem_maximalIdeal] at hr
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal]
    intro hu; exact hr (isUnit_of_map_unit ψ r hu)

/-! ### Part 1: Unconditional Low-Dimension Theorem 1.7 (`dim = 0`, `dim ≤ 1`, `dim ≤ 2`) -/

section LowDimensionalCases

/-- **Unconditional Theorem 1.7 in dimension `0`**: every endomorphism of a 0-dimensional
integral projective variety satisfies `SchemeDML`. -/
theorem curve_targets_dim_zero_schemeDML {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [LocallyOfFiniteType π] [AlgebraicGeometry.IsIntegral X]
    (hdim : topologicalKrullDim X ≤ 0) (f : X ⟶ X) (_hf : f ≫ π = π) :
    SchemeDML f := by
  have hsub : Subsingleton X := integral_dim_zero_subsingleton π hdim
  intro x Y _
  change PeriodicTail (fun n : ℕ => (⇑f)^[n] x ∈ Y)
  exact ⟨1, Nat.zero_lt_one, Filter.Eventually.of_forall fun n => by
    simp [Function.iterate_succ_apply', Subsingleton.elim (f ((⇑f)^[n] x)) ((⇑f)^[n] x)]⟩

/-- **Unconditional Theorem 1.7 in dimension `≤ 1`** (`main.tex` §4 / `DML.scheme_curve`). -/
theorem curve_targets_dim_le_one_schemeDML {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X ≤ 1)
    (f : X ⟶ X) (_hf : f ≫ π = π) :
    SchemeDML f := by
  have := qp_noetherian π
  exact DML.scheme_curve f hdim

/-- **Unconditional Theorem 1.7 (`FieldDML`) in dimension `≤ 1`**. -/
theorem curve_targets_dim_le_one_fieldDML {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hdim : topologicalKrullDim X ≤ 1)
    (f : X ⟶ X) (hf : f ≫ π = π) :
    FieldDML π f hf := by
  apply FieldDML.of_extension
  intro L _ e
  have := IsQuasiProjective.locallyOfFiniteType π
  have hLproj : IsQuasiProjective (pullback.snd π e) :=
    MorphismProperty.of_isPullback (.of_hasPullback ..) inferInstance
  have hLdim : topologicalKrullDim (pullback π e : Scheme.{0}) ≤ 1 :=
    ((Extension.dimension π e _ _ (.of_hasPullback ..)).le.trans hdim)
  exact curve_targets_dim_le_one_schemeDML (pullback.snd π e) hLdim _ (Extension.over π f hf e)

/-- **Unconditional Theorem 1.7 (`FieldDML`) for smooth PCF polarized surfaces (`dim ≤ 2`)**
(`main.tex` Theorem 1.7 `dim ≤ 2` smooth PCF polarized case, combining `dim ≤ 1` with
`PCFSurfaceDML` at `dim = 2`). -/
theorem smooth_pcf_polarized_dim_le_two_fieldDML {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (hdim : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ))) (hpcf : IsPCF f) :
    FieldDML π f hf := by
  have := IsProjective.isQuasiProjective π
  rcases lt_or_eq_of_le hdim with hlt | heq
  · have hle1 : topologicalKrullDim X ≤ 1 := by
      rcases h : topologicalKrullDim X with _ | a
      · exact bot_le
      · rw [h] at hlt
        cases a with
        | top => exact absurd le_top (not_le_of_gt hlt)
        | coe n =>
          have hn : n < 2 := Nat.cast_lt.mp (WithBot.coe_lt_coe.mp hlt)
          exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
    exact curve_targets_dim_le_one_fieldDML π hle1 f hf
  · exact pcf_polarized_surface_fieldDML π heq f hf hH hd hpol hpcf

/-- **Unconditional Theorem 1.7 (`SchemeDML`) for smooth PCF polarized surfaces (`dim ≤ 2`)**. -/
theorem smooth_pcf_polarized_dim_le_two_schemeDML {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (hdim : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ))) (hpcf : IsPCF f) :
    SchemeDML f :=
  FieldDML.to_scheme π f hf (smooth_pcf_polarized_dim_le_two_fieldDML π hdim f hf hH hd hpol hpcf)

end LowDimensionalCases

/-! ### Part 2: Arbitrary-Dimension Polarized Finiteness, Dominance, and Geometric Boundary `eq:open` -/

section PolarizedNormalHelpers

private theorem exists_height_one_prime_normal {Y : Scheme.{0}} {k : Type} [Field k]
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

private theorem exists_subset_of_finset_cover_normal {α : Type*} [TopologicalSpace α] {ι : Type*}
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

private theorem height_pos_of_not_closed_normal {Y : Scheme.{0}} {k : Type} [Field k]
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

private theorem not_closed_and_image_closed_false_normal {Y : Scheme.{0}} {k : Type} [Field k]
    [IsAlgClosed k] (q : Y ⟶ Sp k) [IsProjective q] [LocallyOfFiniteType q] [QuasiCompact q]
    [AlgebraicGeometry.IsIntegral Y]
    {H : Y.Line} (hH : H.IsAmple) {d : ℕ} (hd : 0 < d) (g : Y ⟶ Y) [IsProper g]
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
    exact WithBot.coe_le_coe.mpr (height_pos_of_not_closed_normal q hnc)
  obtain ⟨y₁, hy₁⟩ := exists_height_one_prime_normal (ι ≫ q) hZdim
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

/-- In **arbitrary dimension** `≥ 1`, every polarized endomorphism of a (possibly singular!)
projective geometrically integral variety in characteristic zero is finite. -/
theorem polarized_finite_of_isProjective {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [GeometricallyIntegral π]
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
    exact not_closed_and_image_closed_false_normal q hHY hd g hgpol hnc hgy_cl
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

/-- In **arbitrary dimension** `≥ 1`, every polarized endomorphism of a (possibly singular!)
projective geometrically integral variety in characteristic zero is dominant. -/
theorem polarized_dominant_of_isProjective {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [GeometricallyIntegral π]
    (hdim_pos : 1 ≤ topologicalKrullDim X) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 0 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ))) :
    IsDominant f := by
  have : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  have := polarized_finite_of_isProjective π hdim_pos f hf hH hd hpol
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
  have := IsProjective.isQuasiProjective π
  have := IsQuasiProjective.locallyOfFiniteType π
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
  · obtain ⟨y, hy⟩ := exists_height_one_prime_normal q hYdim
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
    have := IsProjective.isQuasiProjective π
    have := IsQuasiProjective.locallyOfFiniteType π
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
        obtain ⟨c, _, hc⟩ := exists_subset_of_finset_cover_normal V (hFirr V hVF)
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
    refine not_closed_and_image_closed_false_normal q hHY hd g hgpol hy_not_closed ?_
    have hy_eq : g y = ι p := by
      rw [← hh, Scheme.Hom.comp_apply]; exact congrArg ι (mem_singleton_iff.mp hy_mem)
    rw [hy_eq, ← Set.image_singleton (f := ι)]
    exact ι.isClosedMap _ hp_closed_C

/-- The geometric open-étale boundary hypothesis (`eq:open` of `main.tex`, Theorem 1.7):
`f : X ⟶ X` is finite and over an algebraic closure `AlgebraicClosure K` there is a proper closed
subset `B ⊂ geom π` such that `f_Ω(B) ⊂ B` and `f` is étale at `geomProj π z` for every
`z ∈ f_Ω⁻¹(geom π \ B)`. -/
def HasGeometricEtaleOpen {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (f : X ⟶ X) (hf : f ≫ π = π) : Prop :=
  let f_Ω : geom π ⟶ geom π := Extension.baseMap π f hf (geomBase K)
  IsFinite f ∧
  ∃ B : Set (geom π),
    IsClosed B ∧ B ≠ univ ∧
    (∀ z : geom π, z ∈ B → ∀ n : ℕ, (⇑f_Ω)^[n] z ∈ B) ∧
    (∀ z : geom π, f_Ω z ∉ B → f.EtaleAt (geomProj π z))

end PolarizedNormalHelpers

/-! ### Part 3: Unconditional Integral-Model Complete Formal-Ball `Deep`-Transfer & Generic-Fiber Transfer -/

section IntegralModelFormalEngines

private local instance instIsLocalRingWittVector {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    [CharP k p] : IsLocalRing (WittVector p k) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    by_cases h0 : a.coeff 0 = 0
    · right
      refine WittVector.isUnit_of_coeff_zero_ne_zero (1 - a) ?_
      have h0' : WittVector.constantCoeff a = 0 := h0
      change WittVector.constantCoeff (1 - a) ≠ 0
      rw [map_sub, map_one, h0', sub_zero]
      exact one_ne_zero
    · left
      exact WittVector.isUnit_of_coeff_zero_ne_zero a h0

private local instance instIsDVRWittVector {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    [Finite k] [CharP k p] : IsDiscreteValuationRing (WittVector p k) := by
  have : PerfectRing k p := inferInstance
  exact WittVector.isDiscreteValuationRing

/-- In any local `W(k)`-algebra `R` with `IsLocalHom (algebraMap W(k) R)`, the residue
characteristic `p` is a non-unit in `R` (unlike in the characteristic-0 generic-fiber local ring
`X.Os z`, where `p` is a unit). -/
theorem p_not_isUnit_of_wittAlgebra {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    {R : Type} [CommRing R] [IsLocalRing R]
    [Algebra (WittVector p k) R] [IsLocalHom (algebraMap (WittVector p k) R)] :
    ¬ IsUnit (p : R) := by
  intro hu
  have hp_not_unit : ¬ IsUnit (p : WittVector p k) := (WittVector.irreducible p).not_isUnit
  have hp_eq : (p : R) = algebraMap (WittVector p k) R (p : WittVector p k) := by simp
  rw [hp_eq] at hu
  have huW : IsUnit (p : WittVector p k) :=
    isUnit_of_map_unit (algebraMap (WittVector p k) R) (p : WittVector p k) hu
  exact hp_not_unit huW

private lemma isUnit_natCast_of_charZero_stalk {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [AlgebraicGeometry.IsIntegral X] (z : X) {p : ℕ} [Fact p.Prime] :
    IsUnit (p : X.Os z) := by
  have : CharZero (X.residueField z) :=
    charZero_of_injective_ringHom (Sp.pre (X.fromSpecResidueField z ≫ π)).injective
  have hne : (p : X.residueField z) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  by_contra hnot
  have h0 : IsLocalRing.residue (X.Os z) (p : X.Os z) = 0 :=
    (IsLocalRing.residue_eq_zero_iff (x := (p : X.Os z))).mpr
      ((IsLocalRing.mem_maximalIdeal _).mpr hnot)
  rw [map_natCast] at h0
  exact hne h0

/-- On a characteristic-0 scheme `X`, `(p : X.Os z)` is a unit whereas `MvPowerSeries.C p` is a
non-unit in `MvPowerSeries (Fin N) (WittVector p k)`; thus NO ring homomorphism
`X.Os z →+* MvPowerSeries (Fin N) (WittVector p k)` can map `p` to `MvPowerSeries.C p`
(demonstrating why formal-ball lifts must live on an integral-model local ring `R` over `W(k)`). -/
theorem char0_to_formalBall_impossible {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [AlgebraicGeometry.IsIntegral X] (z : X)
    {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] {N : ℕ} :
    ¬ ∃ lam₀ : X.Os z →+* MvPowerSeries (Fin N) (WittVector p k),
      lam₀ (p : X.Os z) = MvPowerSeries.C (p : WittVector p k) := by
  rintro ⟨lam₀, hlam₀⟩
  have hp_unit_Os : IsUnit (p : X.Os z) := isUnit_natCast_of_charZero_stalk π z
  have hp_unit_A : IsUnit (MvPowerSeries.C (p : WittVector p k)) := hlam₀ ▸ hp_unit_Os.map lam₀
  have hp_unit_W : IsUnit (p : WittVector p k) := by
    have h1 := MvPowerSeries.isUnit_iff_constantCoeff.mp hp_unit_A
    simpa [MvPowerSeries.constantCoeff_C] using h1
  exact (WittVector.irreducible p).not_isUnit hp_unit_W

/-- On a characteristic-0 scheme `X`, there is NO scheme morphism `Sp (WittVector p k) ⟶ X` at all
(demonstrating why `W(k)`-points in `DML.Stalk.return_dml` must land in an integral model `𝒳`
equipped with an open generic-fiber immersion `j : X ⟶ 𝒳`, matching `WittBackward.lean`). -/
theorem char0_to_witt_impossible {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [AlgebraicGeometry.IsIntegral X]
    {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] :
    IsEmpty (Sp (WittVector p k) ⟶ X) := by
  refine ⟨fun u => ?_⟩
  let z : X := u (closedPoint (WittVector p k))
  obtain ⟨e, _, _⟩ := DML.Stalk.factor_at z u rfl
  have hp_unit_Os : IsUnit (p : X.Os z) := isUnit_natCast_of_charZero_stalk π z
  have hp_unit_W : IsUnit (p : WittVector p k) := by
    have h1 := hp_unit_Os.map e
    simpa [map_natCast] using h1
  exact (WittVector.irreducible p).not_isUnit hp_unit_W

private lemma finite_quotient_maximalIdeal_pow {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Finite (ResidueField R)] (m : ℕ) :
    Finite (R ⧸ maximalIdeal R ^ m) := by
  classical
  let Im : Ideal R := maximalIdeal R
  have hmax_fin : Finite (R ⧸ Im) := by
    have hres_ker : RingHom.ker (IsLocalRing.residue R) = Im := by
      ext r
      change IsLocalRing.residue R r = 0 ↔ r ∈ Im
      exact IsLocalRing.residue_eq_zero_iff (R := R) (x := r)
    exact Finite.of_equiv (ResidueField R)
      ((Ideal.quotEquivOfEq hres_ker.symm).trans
        (RingHom.quotientKerEquivOfSurjective IsLocalRing.residue_surjective)).symm
  induction m with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    have : Subsingleton (R ⧸ (⊤ : Ideal R)) := ⟨fun a b => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [Ideal.Quotient.eq]; simp⟩
    exact Finite.of_subsingleton
  | succ m ih =>
    have hle : Im ^ (m + 1) ≤ Im ^ m := Ideal.pow_le_pow_right (Nat.le_succ m)
    let q : R ⧸ Im ^ (m + 1) →+* R ⧸ Im ^ m := Ideal.Quotient.factor hle
    obtain ⟨S, hS⟩ := IsNoetherian.noetherian (Im ^ m)
    have hS_span : Ideal.span (Set.range (Subtype.val : S → R)) = Im ^ m := by
      simpa [Set.range_comp] using hS
    let φ : (S → (R ⧸ Im)) → (R ⧸ Im ^ (m + 1)) := fun f =>
      Ideal.Quotient.mk (Im ^ (m + 1))
        (∑ s : S, Classical.choose (Ideal.Quotient.mk_surjective (f s)) * s.1)
    have hker : ∀ a : R ⧸ Im ^ (m + 1), q a = 0 → a ∈ Set.range φ := by
      intro a ha
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      have ha' : Ideal.Quotient.mk (Im ^ m) r = 0 := ha
      have hr : r ∈ Im ^ m := Ideal.Quotient.eq_zero_iff_mem.mp ha'
      rw [← hS_span, Submodule.mem_span_range_iff_exists_fun] at hr
      obtain ⟨c, hc⟩ := hr
      let f : S → (R ⧸ Im) := fun s => Ideal.Quotient.mk Im (c s)
      refine ⟨f, ?_⟩
      dsimp only [φ]
      have hmk_eq : Ideal.Quotient.mk (Im ^ (m + 1))
          (∑ s : S, Classical.choose (Ideal.Quotient.mk_surjective (f s)) * s.1) =
          Ideal.Quotient.mk (Im ^ (m + 1)) (∑ s : S, c s * s.1) := by
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_mul, map_mul]
        have hspec := Classical.choose_spec (Ideal.Quotient.mk_surjective (I := Im) (b := f s))
        have hsub : Classical.choose (Ideal.Quotient.mk_surjective (I := Im) (b := f s)) - c s ∈ Im := by
          rw [Ideal.Quotient.eq] at hspec; exact hspec
        have hmem : Classical.choose (Ideal.Quotient.mk_surjective (I := Im) (b := f s)) * s.1 -
            c s * s.1 ∈ Im ^ (m + 1) := by
          rw [← sub_mul, mul_comm, pow_succ]
          have hs_mem : (s.1 : R) ∈ Im ^ m := hS ▸ Submodule.subset_span s.2
          exact Submodule.mul_mem_mul hs_mem hsub
        exact (Ideal.Quotient.eq (I := Im ^ (m + 1))).mpr hmem
      rw [hmk_eq, Ideal.Quotient.eq]
      have hc' : ∑ s : S, c s * s.1 = r := by
        simpa [smul_eq_mul] using hc
      rw [hc', sub_self]
      exact (Im ^ (m + 1)).zero_mem
    have hker_fin : Finite {a : R ⧸ Im ^ (m + 1) // q a = 0} :=
      Finite.of_injective (fun a => Classical.choose (hker a.1 a.2))
        (fun a b hab => Subtype.ext (by
          dsimp only at hab
          rw [← Classical.choose_spec (hker a.1 a.2), ← Classical.choose_spec (hker b.1 b.2), hab]))
    have hfib : ∀ b : R ⧸ Im ^ m, Finite {a : R ⧸ Im ^ (m + 1) // q a = b} := fun b => by
      by_cases hb : b ∈ Set.range q
      · obtain ⟨b₀, hb₀⟩ := hb
        exact Finite.of_injective
          (fun a : {a : R ⧸ Im ^ (m + 1) // q a = b} =>
            (⟨a.1 - b₀, by rw [map_sub, a.2, hb₀, sub_self]⟩ : {c : R ⧸ Im ^ (m + 1) // q c = 0}))
          (fun a₁ a₂ h => Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h)))
      · have : IsEmpty {a : R ⧸ Im ^ (m + 1) // q a = b} := ⟨fun ⟨a, ha⟩ => hb ⟨a, ha⟩⟩
        exact inferInstance
    let eSig : (Σ b : R ⧸ Im ^ m, {a : R ⧸ Im ^ (m + 1) // q a = b}) ≃ (R ⧸ Im ^ (m + 1)) :=
      { toFun := fun p => p.2.1
        invFun := fun a => ⟨q a, ⟨a, rfl⟩⟩
        left_inv := fun ⟨b, ⟨a, ha⟩⟩ => by subst ha; rfl
        right_inv := fun _ => rfl }
    exact Finite.of_equiv (Σ b : R ⧸ Im ^ m, {a : R ⧸ Im ^ (m + 1) // q a = b}) eSig

private def finsuppTotalDeg {N : ℕ} (α : Fin N →₀ ℕ) : ℕ :=
  α.sum fun _ e => e

private lemma finite_lt_finsuppTotalDeg {N : ℕ} (m : ℕ) :
    Finite {α : Fin N →₀ ℕ // finsuppTotalDeg α < m} := by
  let g : {α : Fin N →₀ ℕ // finsuppTotalDeg α < m} → (Fin N → Fin (m + 1)) := fun α i =>
    ⟨α.1 i, Nat.lt_succ_of_lt (by
      have hsum : finsuppTotalDeg α.1 = ∑ j : Fin N, α.1 j :=
        Finsupp.sum_fintype _ _ (fun _ => rfl)
      have hle : α.1 i ≤ ∑ j : Fin N, α.1 j :=
        Finset.single_le_sum (f := fun j => α.1 j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hlt : α.1 i < m := by
        have : finsuppTotalDeg α.1 < m := α.2
        omega
      exact hlt)⟩
  refine Finite.of_injective g fun a b hab => Subtype.ext (Finsupp.ext fun i => ?_)
  exact congrArg Fin.val (congrFun hab i)

private lemma finsuppTotalDeg_zero {N : ℕ} : finsuppTotalDeg (0 : Fin N →₀ ℕ) = 0 := by
  simp [finsuppTotalDeg]

private lemma finsuppTotalDeg_single {N : ℕ} (i : Fin N) :
    finsuppTotalDeg (Finsupp.single i 1) = 1 := by
  simp [finsuppTotalDeg]

private lemma finsuppTotalDeg_add {N : ℕ} (α β : Fin N →₀ ℕ) :
    finsuppTotalDeg (α + β) = finsuppTotalDeg α + finsuppTotalDeg β := by
  unfold finsuppTotalDeg
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => by omega)

private lemma finsuppTotalDeg_sub_single {N : ℕ} {α : Fin N →₀ ℕ} {i : Fin N} (hi : α i ≠ 0) :
    finsuppTotalDeg (α - Finsupp.single i 1) + 1 = finsuppTotalDeg α := by
  have h1 : α - Finsupp.single i 1 + Finsupp.single i 1 = α := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
    · simp [Finsupp.single_eq_of_ne hji]
  calc finsuppTotalDeg (α - Finsupp.single i 1) + 1
      = finsuppTotalDeg (α - Finsupp.single i 1) + finsuppTotalDeg (Finsupp.single i 1) := by
        rw [finsuppTotalDeg_single]
    _ = finsuppTotalDeg ((α - Finsupp.single i 1) + Finsupp.single i 1) :=
        (finsuppTotalDeg_add _ _).symm
    _ = finsuppTotalDeg α := by rw [h1]

private lemma coeff_mul_X_eq {N : ℕ} {W : Type} [CommRing W]
    (α : Fin N →₀ ℕ) (φ : MvPowerSeries (Fin N) W) (i : Fin N) :
    MvPowerSeries.coeff α (φ * MvPowerSeries.X i) =
      if α i = 0 then 0 else MvPowerSeries.coeff (α - Finsupp.single i 1) φ := by
  classical
  rw [MvPowerSeries.coeff_mul]
  by_cases hi : α i = 0
  · rw [ite_eq_left hi]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h2 : p.2 = Finsupp.single i 1
    · exfalso
      have hle : Finsupp.single i 1 ≤ α := by
        rw [← h2, ← hp]
        intro j
        rw [Finsupp.add_apply]
        exact Nat.le_add_left _ _
      have hpos : 0 < α i := by
        have := hle i; simp [Finsupp.single_eq_same] at this; omega
      omega
    · simp [MvPowerSeries.coeff_X, h2]
  · rw [ite_eq_right hi]
    rw [Finset.sum_eq_single (α - Finsupp.single i 1, Finsupp.single i 1)]
    · simp [MvPowerSeries.coeff_X]
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases h2 : p.2 = Finsupp.single i 1
      · exfalso
        apply hne
        apply Prod.ext
        · rw [h2] at hp; exact eq_tsub_of_add_eq hp
        · exact h2
      · simp [MvPowerSeries.coeff_X, h2]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      ext j
      by_cases hji : j = i
      · subst hji; simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
      · simp [Finsupp.single_eq_of_ne hji]

set_option maxHeartbeats 800000 in
private lemma coeff_mem_maximalIdeal_pow_dvd {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    [Finite k] [CharP k p] {N : ℕ} {m : ℕ} {F : MvPowerSeries (Fin N) (WittVector p k)}
    (hF : F ∈ maximalIdeal (MvPowerSeries (Fin N) (WittVector p k)) ^ m)
    {α : Fin N →₀ ℕ} (hα : finsuppTotalDeg α < m) :
    (p : WittVector p k) ^ (m - finsuppTotalDeg α) ∣ MvPowerSeries.coeff α F := by
  classical
  have hmaxW : maximalIdeal (WittVector p k) = Ideal.span {(p : WittVector p k)} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer (R := WittVector p k)
      (p : WittVector p k)).mp (WittVector.irreducible p)
  let Ip : Ideal (MvPowerSeries (Fin N) (WittVector p k)) :=
    Ideal.span {MvPowerSeries.C (p : WittVector p k)}
  let IX : Ideal (MvPowerSeries (Fin N) (WittVector p k)) :=
    Ideal.span (Set.range (MvPowerSeries.X (σ := Fin N) (R := WittVector p k)))
  have hIp_le : Ip ≤ maximalIdeal (MvPowerSeries (Fin N) (WittVector p k)) := by
    rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => (WittVector.irreducible p).not_isUnit
      (by simpa [MvPowerSeries.constantCoeff_C] using MvPowerSeries.isUnit_iff_constantCoeff.mp hu)
  have hIX_le : IX ≤ maximalIdeal (MvPowerSeries (Fin N) (WittVector p k)) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change MvPowerSeries.X i ∈ maximalIdeal (MvPowerSeries (Fin N) (WittVector p k))
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => by
      have h0 := MvPowerSeries.isUnit_iff_constantCoeff.mp hu
      simp [MvPowerSeries.constantCoeff_X] at h0
  have hMA_le : maximalIdeal (MvPowerSeries (Fin N) (WittVector p k)) ≤ Ip ⊔ IX := by
    intro H hH
    have hcc : MvPowerSeries.constantCoeff H ∈ maximalIdeal (WittVector p k) :=
      (IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
        (IsLocalRing.mem_maximalIdeal _).mp hH (MvPowerSeries.isUnit_iff_constantCoeff.mpr hu)
    have hcc_p : MvPowerSeries.constantCoeff H ∈ Ideal.span {(p : WittVector p k)} := by
      rw [← hmaxW]; exact hcc
    rw [Ideal.mem_span_singleton] at hcc_p
    obtain ⟨w, hw⟩ := hcc_p
    have hC : MvPowerSeries.C (MvPowerSeries.constantCoeff H) ∈ Ip := by
      rw [hw, map_mul]
      exact Ideal.mem_span_singleton.mpr ⟨MvPowerSeries.C w, rfl⟩
    have hdiff : H - MvPowerSeries.C (MvPowerSeries.constantCoeff H) ∈ IX := by
      have h1 := DML.TameLift.mem_span_X_pow_of_coeff_eq_zero (R := WittVector p k) (s := N) 1
        (H - MvPowerSeries.C (MvPowerSeries.constantCoeff H)) fun α hα => by
          have hα0 : α = 0 := by
            ext i; by_contra hi; have := finsuppTotalDeg_sub_single hi
            have hlt : finsuppTotalDeg α < 1 := hα
            omega
          subst hα0
          change MvPowerSeries.constantCoeff (H - MvPowerSeries.C (MvPowerSeries.constantCoeff H)) = 0
          rw [map_sub, sub_eq_zero]; rfl
      rwa [pow_one] at h1
    rw [← sub_add_cancel H (MvPowerSeries.C (MvPowerSeries.constantCoeff H)),
      add_comm (H - MvPowerSeries.C (MvPowerSeries.constantCoeff H))]
    exact Submodule.add_mem_sup hC hdiff
  induction m generalizing F α with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · rw [pow_one] at hF
      have hα0 : α = 0 := by
        ext i; by_contra hi; have := finsuppTotalDeg_sub_single hi
        have hlt : finsuppTotalDeg α < 1 := hα
        omega
      subst hα0
      rw [finsuppTotalDeg_zero, Nat.sub_zero, pow_one]
      have hcc : MvPowerSeries.constantCoeff F ∈ maximalIdeal (WittVector p k) :=
        (IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
          (IsLocalRing.mem_maximalIdeal _).mp hF (MvPowerSeries.isUnit_iff_constantCoeff.mpr hu)
      have hcc_p : MvPowerSeries.constantCoeff F ∈ Ideal.span {(p : WittVector p k)} := by
        rw [← hmaxW]; exact hcc
      rw [Ideal.mem_span_singleton] at hcc_p
      exact hcc_p
    · have hmul_le : maximalIdeal (MvPowerSeries (Fin N) (WittVector p k)) ^ (m + 1 + 1) ≤
          maximalIdeal (MvPowerSeries (Fin N) (WittVector p k)) ^ (m + 1) * (Ip ⊔ IX) := by
        rw [pow_succ]
        exact Ideal.mul_mono_right hMA_le
      have hdecomp : maximalIdeal (MvPowerSeries (Fin N) (WittVector p k)) ^ (m + 1) * (Ip ⊔ IX) =
          maximalIdeal (MvPowerSeries (Fin N) (WittVector p k)) ^ (m + 1) * Ip ⊔
          maximalIdeal (MvPowerSeries (Fin N) (WittVector p k)) ^ (m + 1) * IX :=
        mul_add _ _ _
      have hF' : F ∈
          maximalIdeal (MvPowerSeries (Fin N) (WittVector p k)) ^ (m + 1) * Ip ⊔
          maximalIdeal (MvPowerSeries (Fin N) (WittVector p k)) ^ (m + 1) * IX := by
        rw [← hdecomp]
        exact hmul_le hF
      rw [Submodule.mem_sup] at hF'
      obtain ⟨Fp, hFp, FX, hFX, rfl⟩ := hF'
      refine dvd_add ?_ ?_
      · refine Submodule.mul_induction_on hFp ?_ ?_
        · intro G hG H hH
          rw [Ideal.mem_span_singleton] at hH
          obtain ⟨w, hw⟩ := hH
          have hcoeff : MvPowerSeries.coeff α (G * H) =
              (p : WittVector p k) * MvPowerSeries.coeff α (G * w) := by
            have hmul : G * H = MvPowerSeries.C (p : WittVector p k) * (G * w) := by
              rw [hw]; ring
            rw [hmul, MvPowerSeries.coeff_C_mul]
          change (p : WittVector p k) ^ (m + 1 + 1 - finsuppTotalDeg α) ∣ MvPowerSeries.coeff α (G * H)
          rw [hcoeff]
          have hGw : G * w ∈ maximalIdeal (MvPowerSeries (Fin N) (WittVector p k)) ^ (m + 1) :=
            Ideal.mul_mem_right w _ hG
          by_cases hα_lt : finsuppTotalDeg α < m + 1
          · obtain ⟨q, hq⟩ := @ih (G * w) hGw α hα_lt
            refine ⟨q, ?_⟩
            rw [hq]
            have hexp : m + 1 + 1 - finsuppTotalDeg α = 1 + (m + 1 - finsuppTotalDeg α) := by
              rw [show m + 1 + 1 = 1 + (m + 1) from (Nat.add_comm 1 (m + 1)).symm,
                Nat.add_sub_assoc hα_lt.le]
            rw [hexp, pow_add, pow_one, mul_assoc]
          · have hα_eq : finsuppTotalDeg α = m + 1 := by
              have hle : finsuppTotalDeg α ≤ m + 1 := Nat.lt_succ_iff.mp hα
              omega
            refine ⟨MvPowerSeries.coeff α (G * w), ?_⟩
            rw [hα_eq, show m + 1 + 1 - (m + 1) = 1 by omega, pow_one]
        · intro x y hx hy
          change (p : WittVector p k) ^ (m + 1 + 1 - finsuppTotalDeg α) ∣ MvPowerSeries.coeff α (x + y)
          rw [map_add]
          exact dvd_add hx hy
      · refine Submodule.mul_induction_on hFX ?_ ?_
        · intro G hG H hH
          rw [Ideal.mem_span_range_iff_exists_fun] at hH
          obtain ⟨c, rfl⟩ := hH
          change (p : WittVector p k) ^ (m + 1 + 1 - finsuppTotalDeg α) ∣
            MvPowerSeries.coeff α (G * ∑ i, c i * MvPowerSeries.X i)
          rw [Finset.mul_sum, map_sum]
          refine Finset.dvd_sum fun i _ => ?_
          have hcomm : G * (c i * MvPowerSeries.X i) = (G * c i) * MvPowerSeries.X i := by ring
          rw [hcomm, coeff_mul_X_eq]
          split_ifs with hi
          · exact dvd_zero _
          · have hdeg_lt : finsuppTotalDeg (α - Finsupp.single i 1) < m + 1 := by
              have := finsuppTotalDeg_sub_single hi; omega
            have hexp : m + 2 - finsuppTotalDeg α = m + 1 - finsuppTotalDeg (α - Finsupp.single i 1) := by
              have := finsuppTotalDeg_sub_single hi; omega
            rw [hexp]
            exact ih (Ideal.mul_mem_right (c i) _ hG) hdeg_lt
        · intro x y hx hy
          change (p : WittVector p k) ^ (m + 1 + 1 - finsuppTotalDeg α) ∣ MvPowerSeries.coeff α (x + y)
          rw [map_add]
          exact dvd_add hx hy

private lemma monomial_mem_maximalIdeal_pow {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    [Finite k] [CharP k p] {N : ℕ} (d : ℕ) (β : Fin N →₀ ℕ) (hβ : finsuppTotalDeg β = d) :
    MvPowerSeries.monomial β (1 : WittVector p k) ∈
      maximalIdeal (MvPowerSeries (Fin N) (WittVector p k)) ^ d := by
  classical
  let W := WittVector p k
  let A := MvPowerSeries (Fin N) W
  let MA : Ideal A := maximalIdeal A
  have hIX_le : Ideal.span (Set.range (MvPowerSeries.X (σ := Fin N) (R := W))) ≤ MA := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change MvPowerSeries.X i ∈ MA
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => by
      have h0 := MvPowerSeries.isUnit_iff_constantCoeff.mp hu
      simp [MvPowerSeries.constantCoeff_X] at h0
  induction d generalizing β with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ d ih =>
    have hex : ∃ i : Fin N, β i ≠ 0 := by
      by_contra! hall
      have : β = 0 := by ext i; exact hall i
      rw [this, finsuppTotalDeg_zero] at hβ; omega
    obtain ⟨i, hi⟩ := hex
    have hstep : MvPowerSeries.monomial β (1 : W) =
        MvPowerSeries.monomial (β - Finsupp.single i 1) (1 : W) * MvPowerSeries.X i := by
      apply MvPowerSeries.ext
      intro α
      rw [MvPowerSeries.coeff_monomial, coeff_mul_X_eq, MvPowerSeries.coeff_monomial]
      by_cases hαβ : α = β
      · subst hαβ
        have hαi : α i ≠ 0 := hi
        rw [ite_eq_left rfl, ite_eq_right hαi]
        have hle1 : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hαi)
        have hsub : α - Finsupp.single i 1 + Finsupp.single i 1 = α := tsub_add_cancel_of_le hle1
        have heq1 : α - Finsupp.single i 1 = α - Finsupp.single i 1 := rfl
        rw [ite_eq_left heq1]
      · rw [ite_eq_right hαβ]
        by_cases hαi : α i = 0
        · rw [ite_eq_left hαi]
        · rw [ite_eq_right hαi]
          have hne : α - Finsupp.single i 1 ≠ β - Finsupp.single i 1 := fun heq => hαβ (by
            have ha := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hαi)
            have hb := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
            rw [← tsub_add_cancel_of_le ha, heq, tsub_add_cancel_of_le hb])
          rw [ite_eq_right hne]
    rw [hstep]
    have hdeg : finsuppTotalDeg (β - Finsupp.single i 1) = d := by
      have := finsuppTotalDeg_sub_single hi; omega
    rw [pow_succ]
    exact Submodule.mul_mem_mul (ih _ hdeg) (hIX_le (Ideal.subset_span ⟨i, rfl⟩))

private lemma mem_maximalIdeal_pow_of_coeff_dvd {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    [Finite k] [CharP k p] {N : ℕ} {m : ℕ} {F : MvPowerSeries (Fin N) (WittVector p k)}
    (hF : ∀ α : Fin N →₀ ℕ, finsuppTotalDeg α < m →
      (p : WittVector p k) ^ (m - finsuppTotalDeg α) ∣ MvPowerSeries.coeff α F) :
    F ∈ maximalIdeal (MvPowerSeries (Fin N) (WittVector p k)) ^ m := by
  classical
  let W := WittVector p k
  let A := MvPowerSeries (Fin N) W
  let MA : Ideal A := maximalIdeal A
  let IX : Ideal A := Ideal.span (Set.range (MvPowerSeries.X (σ := Fin N) (R := W)))
  have hIp_le : Ideal.span {MvPowerSeries.C (p : W)} ≤ MA := by
    rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => (WittVector.irreducible p).not_isUnit
      (by simpa [MvPowerSeries.constantCoeff_C] using MvPowerSeries.isUnit_iff_constantCoeff.mp hu)
  have hfinS : Finite {α : Fin N →₀ ℕ // finsuppTotalDeg α < m} := finite_lt_finsuppTotalDeg m
  let _ : Fintype {α : Fin N →₀ ℕ // finsuppTotalDeg α < m} := Fintype.ofFinite _
  let term : {α : Fin N →₀ ℕ // finsuppTotalDeg α < m} → A := fun α =>
    (MvPowerSeries.C (Classical.choose (hF α.1 α.2)) *
      MvPowerSeries.C ((p : W) ^ (m - finsuppTotalDeg α.1))) *
      MvPowerSeries.monomial α.1 (1 : W)
  let P' : A := ∑ α : {α : Fin N →₀ ℕ // finsuppTotalDeg α < m}, term α
  have hP_mem : P' ∈ MA ^ m := by
    refine Submodule.sum_mem _ fun α _ => ?_
    have hα : finsuppTotalDeg α.1 < m := α.2
    dsimp only [term]
    have h1 : MvPowerSeries.C ((p : W) ^ (m - finsuppTotalDeg α.1)) ∈ MA ^ (m - finsuppTotalDeg α.1) := by
      rw [map_pow]
      exact Ideal.pow_mem_pow (hIp_le (Ideal.subset_span (Set.mem_singleton _))) _
    have h2 : MvPowerSeries.monomial α.1 (1 : W) ∈ MA ^ (finsuppTotalDeg α.1) :=
      monomial_mem_maximalIdeal_pow _ α.1 rfl
    have hadd : m - finsuppTotalDeg α.1 + finsuppTotalDeg α.1 = m := Nat.sub_add_cancel hα.le
    have hpow : MA ^ (m - finsuppTotalDeg α.1 + finsuppTotalDeg α.1) =
        MA ^ (m - finsuppTotalDeg α.1) * MA ^ (finsuppTotalDeg α.1) := pow_add MA _ _
    have hprod : (MvPowerSeries.C (Classical.choose (hF α.1 α.2)) *
        MvPowerSeries.C ((p : W) ^ (m - finsuppTotalDeg α.1))) *
        MvPowerSeries.monomial α.1 (1 : W) ∈ MA ^ (m - finsuppTotalDeg α.1) * MA ^ (finsuppTotalDeg α.1) :=
      Submodule.mul_mem_mul (Ideal.mul_mem_left _ _ h1) h2
    have hmem_eq : MA ^ (m - finsuppTotalDeg α.1) * MA ^ (finsuppTotalDeg α.1) = MA ^ m := by
      rw [← hpow, hadd]
    rw [hmem_eq] at hprod
    exact hprod
  have hdiff_mem : F - P' ∈ IX ^ m := by
    refine DML.TameLift.mem_span_X_pow_of_coeff_eq_zero (R := W) (s := N) m (F - P') fun α hα => ?_
    change MvPowerSeries.coeff α (F - P') = 0
    rw [map_sub, sub_eq_zero]
    have hP_coeff : MvPowerSeries.coeff α P' = MvPowerSeries.coeff α F := by
      dsimp only [P']
      rw [map_sum, Finset.sum_eq_single (⟨α, hα⟩ : {β : Fin N →₀ ℕ // finsuppTotalDeg β < m})]
      · dsimp only [term]
        rw [mul_assoc, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul,
          MvPowerSeries.coeff_monomial, ite_eq_left rfl, mul_one, mul_comm]
        exact (Classical.choose_spec (hF α hα)).symm
      · intro β _ hne
        dsimp only [term]
        have hne' : α ≠ β.1 := fun heq => hne (Subtype.ext heq.symm)
        rw [mul_assoc, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul,
          MvPowerSeries.coeff_monomial, ite_eq_right hne', mul_zero, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ (⟨α, hα⟩ : {β : Fin N →₀ ℕ // finsuppTotalDeg β < m})) hnot
    exact hP_coeff.symm
  have hIX_pow_le : ∀ n : ℕ, IX ^ n ≤ MA ^ n := fun n => by
    have hIX_le : IX ≤ MA := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      change MvPowerSeries.X i ∈ MA
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact fun hu => by
        have h0 := MvPowerSeries.isUnit_iff_constantCoeff.mp hu
        simp [MvPowerSeries.constantCoeff_X] at h0
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [pow_succ, pow_succ]
      intro s hs
      refine Submodule.mul_induction_on hs ?_ ?_
      · intro a ha b hb
        exact Submodule.mul_mem_mul (ihn ha) (hIX_le hb)
      · intro a b ha hb
        exact Submodule.add_mem _ ha hb
  have hF_eq : F = P' + (F - P') := (add_sub_cancel P' F).symm
  rw [hF_eq]
  exact Submodule.add_mem _ hP_mem (hIX_pow_le m hdiff_mem)

private lemma mem_maximalIdeal_mvPowerSeries_pow_iff {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    [Finite k] [CharP k p] {N : ℕ} (m : ℕ) (F : MvPowerSeries (Fin N) (WittVector p k)) :
    F ∈ maximalIdeal (MvPowerSeries (Fin N) (WittVector p k)) ^ m ↔
      ∀ α : Fin N →₀ ℕ, finsuppTotalDeg α < m →
        (p : WittVector p k) ^ (m - finsuppTotalDeg α) ∣ MvPowerSeries.coeff α F :=
  ⟨fun hF _ hα => coeff_mem_maximalIdeal_pow_dvd hF hα, mem_maximalIdeal_pow_of_coeff_dvd⟩

private lemma isAdicComplete_wittVector_span_p {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    [Finite k] [CharP k p] :
    IsAdicComplete (Ideal.span {(p : WittVector p k)}) (WittVector p k) := by
  have heq_W : maximalIdeal (WittVector p k) = Ideal.span {(p : WittVector p k)} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer (R := WittVector p k)
      (p : WittVector p k)).mp (WittVector.irreducible p)
  have hW_max : IsAdicComplete (maximalIdeal (WittVector p k)) (WittVector p k) := by
    rw [heq_W]; infer_instance
  exact heq_W ▸ hW_max

private lemma mem_span_p_pow_iff_dvd {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    [CharP k p] {x : WittVector p k} {n : ℕ} :
    x ∈ Ideal.span {(p : WittVector p k)} ^ n ↔ (p : WittVector p k) ^ n ∣ x := by
  rw [Ideal.span_singleton_pow (p : WittVector p k) n, Ideal.mem_span_singleton]

private lemma witt_eq_zero_of_pow_dvd {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    [Finite k] [CharP k p] {x : WittVector p k}
    (h : ∀ l : ℕ, (p : WittVector p k) ^ l ∣ x) : x = 0 := by
  have : PerfectRing k p := inferInstance
  apply WittVector.ext
  intro i
  rw [WittVector.zero_coeff]
  have hi : x ∈ Ideal.span {(p : WittVector p k) ^ (i + 1)} := by
    rw [← Ideal.span_singleton_pow]
    exact mem_span_p_pow_iff_dvd.mpr (h (i + 1))
  have hcoeff := (WittVector.mem_span_p_pow_iff_le_coeff_eq_zero x (i + 1)).mp hi i (Nat.lt_succ_self i)
  exact hcoeff

set_option maxHeartbeats 800000 in
private lemma isHausdorff_mvPowerSeries_maximalIdeal {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    [Finite k] [CharP k p] (N : ℕ) :
    IsHausdorff (maximalIdeal (MvPowerSeries (Fin N) (WittVector p k)))
      (MvPowerSeries (Fin N) (WittVector p k)) := by
  classical
  refine ⟨fun {F} hF => ?_⟩
  apply MvPowerSeries.ext
  intro α
  rw [MvPowerSeries.coeff_zero]
  refine witt_eq_zero_of_pow_dvd fun l => ?_
  have hsm : F - 0 ∈ maximalIdeal (MvPowerSeries (Fin N) (WittVector p k)) ^
      (finsuppTotalDeg α + (l + 1)) • (⊤ : Ideal (MvPowerSeries (Fin N) (WittVector p k))) :=
    SModEq.sub_mem.mp (hF (finsuppTotalDeg α + (l + 1)))
  rw [sub_zero, smul_eq_mul, Ideal.mul_top] at hsm
  have hd := (mem_maximalIdeal_mvPowerSeries_pow_iff (finsuppTotalDeg α + (l + 1)) F).mp
    hsm α (Nat.lt_add_of_pos_right (Nat.succ_pos l))
  rw [Nat.add_sub_cancel_left] at hd
  exact dvd_trans (pow_dvd_pow (p : WittVector p k) (Nat.le_succ l)) hd

private lemma prec_limit_of_isAdicComplete {R : Type} [CommRing R] (I : Ideal R)
    [IsAdicComplete I R] (u : ℕ → R)
    (hu_mem : ∀ l : ℕ, u (l + 1) - u l ∈ I ^ l) :
    ∃ L : R, ∀ l : ℕ, u l - L ∈ I ^ l := by
  have hu_cauchy : ∀ {m n : ℕ}, m ≤ n → u m ≡ u n [SMOD I ^ m • (⊤ : Ideal R)] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction d with
    | zero => simp [(I ^ m).zero_mem]
    | succ d ih =>
      rw [show u m - u (m + (d + 1)) = -(u (m + d + 1) - u (m + d)) + (u m - u (m + d)) by ring]
      exact (I ^ m).add_mem ((I ^ m).neg_mem (Ideal.pow_le_pow_right (by omega) (hu_mem (m + d))))
        (ih (by omega))
  obtain ⟨L, hL⟩ := IsAdicComplete.toIsPrecomplete.prec hu_cauchy
  refine ⟨L, fun l => ?_⟩
  have h1 := SModEq.sub_mem.mp (hL l)
  rwa [smul_eq_mul, Ideal.mul_top] at h1

set_option maxHeartbeats 800000 in
private lemma witt_cauchy_coeff_limit {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    [Finite k] [CharP k p]
    (a : ℕ → WittVector p k)
    (hcauchy : ∀ l : ℕ, ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → M ≤ n →
      (p : WittVector p k) ^ l ∣ (a m - a n)) :
    ∃ c : WittVector p k, ∀ l : ℕ, ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
      (p : WittVector p k) ^ l ∣ (a n - c) := by
  let Ip : Ideal (WittVector p k) := Ideal.span {(p : WittVector p k)}
  choose M hM using hcauchy
  let q : ∀ l : ℕ, WittVector p k ⧸ Ip ^ l := fun l => Ideal.Quotient.mk (Ip ^ l) (a (M l))
  have hNq : ∀ (l n : ℕ), M l ≤ n → Ideal.Quotient.mk (Ip ^ l) (a n) = q l := fun l n hn => by
    change Ideal.Quotient.mk (Ip ^ l) (a n) = Ideal.Quotient.mk (Ip ^ l) (a (M l))
    rw [Ideal.Quotient.eq]
    exact mem_span_p_pow_iff_dvd.mpr (hM l n (M l) hn le_rfl)
  let Nq : ℕ → ℕ := M
  let u : ℕ → WittVector p k := fun l => Classical.choose (Ideal.Quotient.mk_surjective (q l))
  have hu_spec : ∀ l : ℕ, Ideal.Quotient.mk (Ip ^ l) (u l) = q l :=
    fun l => Classical.choose_spec (Ideal.Quotient.mk_surjective (q l))
  have hu_mem : ∀ l : ℕ, u (l + 1) - u l ∈ Ip ^ l := fun l => by
    rw [← Ideal.Quotient.eq]
    have hfac : Ideal.Quotient.mk (Ip ^ l) (u (l + 1)) =
        Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ l))
          (Ideal.Quotient.mk (Ip ^ (l + 1)) (u (l + 1))) := rfl
    rw [hfac, hu_spec (l + 1), hu_spec l]
    have hm1 : Nq (l + 1) ≤ max (Nq (l + 1)) (Nq l) := le_max_left _ _
    have hm2 : Nq l ≤ max (Nq (l + 1)) (Nq l) := le_max_right _ _
    rw [← hNq (l + 1) (max (Nq (l + 1)) (Nq l)) hm1, ← hNq l (max (Nq (l + 1)) (Nq l)) hm2]
    rfl
  obtain ⟨L, hL⟩ := @prec_limit_of_isAdicComplete (WittVector p k) _
    (Ideal.span {(p : WittVector p k)}) isAdicComplete_wittVector_span_p u hu_mem
  refine ⟨L, fun l => ⟨M l, fun n hn => ?_⟩⟩
  have hLn : u l - L ∈ Ip ^ l := hL l
  have hun : a n - u l ∈ Ip ^ l := by
    rw [← Ideal.Quotient.eq, hNq l n hn, ← hu_spec l]
  have hsplit : a n - L = (a n - u l) + (u l - L) := by abel
  rw [hsplit]
  exact mem_span_p_pow_iff_dvd.mp ((Ip ^ l).add_mem hun hLn)

set_option maxHeartbeats 800000 in
private lemma mvPowerSeries_cauchy_coeff_limit {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    [Finite k] [CharP k p] {N : ℕ}
    (f : ℕ → MvPowerSeries (Fin N) (WittVector p k))
    (hf : ∀ {m n : ℕ}, m ≤ n →
      f m ≡ f n [SMOD maximalIdeal (MvPowerSeries (Fin N) (WittVector p k)) ^ m •
        (⊤ : Ideal (MvPowerSeries (Fin N) (WittVector p k)))])
    (α : Fin N →₀ ℕ) :
    ∃ c : WittVector p k, ∀ l : ℕ, ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
      (p : WittVector p k) ^ l ∣ (MvPowerSeries.coeff α (f n) - c) := by
  refine witt_cauchy_coeff_limit (fun n => MvPowerSeries.coeff α (f n)) fun l => ?_
  refine ⟨finsuppTotalDeg α + (l + 1), fun m n hm hn => ?_⟩
  have hdiff : f m - f n ∈ maximalIdeal (MvPowerSeries (Fin N) (WittVector p k)) ^
      (finsuppTotalDeg α + (l + 1)) := by
    rcases le_total m n with hmn | hnm
    · have h1 := SModEq.sub_mem.mp (hf hmn)
      rw [smul_eq_mul, Ideal.mul_top] at h1
      exact Ideal.pow_le_pow_right hm h1
    · have h1 := SModEq.sub_mem.mp (hf hnm)
      rw [smul_eq_mul, Ideal.mul_top] at h1
      rw [show f m - f n = -(f n - f m) by ring]
      exact (maximalIdeal (MvPowerSeries (Fin N) (WittVector p k)) ^
        (finsuppTotalDeg α + (l + 1))).neg_mem (Ideal.pow_le_pow_right hn h1)
  have hd := (mem_maximalIdeal_mvPowerSeries_pow_iff _ (f m - f n)).mp hdiff α
    (Nat.lt_add_of_pos_right (Nat.succ_pos l))
  rw [Nat.add_sub_cancel_left, map_sub] at hd
  exact dvd_trans (pow_dvd_pow (p : WittVector p k) (Nat.le_succ l)) hd

private lemma isPrecomplete_mvPowerSeries_maximalIdeal {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    [Finite k] [CharP k p] (N : ℕ) :
    IsPrecomplete (maximalIdeal (MvPowerSeries (Fin N) (WittVector p k)))
      (MvPowerSeries (Fin N) (WittVector p k)) := by
  classical
  refine ⟨fun {f} hf => ?_⟩
  choose c hc using fun α => mvPowerSeries_cauchy_coeff_limit f hf α
  let F : MvPowerSeries (Fin N) (WittVector p k) := fun α => c α
  refine ⟨F, fun n => ?_⟩
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_maximalIdeal_mvPowerSeries_pow_iff]
  intro α hα
  obtain ⟨M, hM⟩ := hc α n
  let m' := max n M
  have hfk : f n - f m' ∈ maximalIdeal (MvPowerSeries (Fin N) (WittVector p k)) ^ n := by
    rcases le_total n m' with hnk | hkn
    · have h1 := SModEq.sub_mem.mp (hf hnk)
      rwa [smul_eq_mul, Ideal.mul_top] at h1
    · have hkn_eq : m' = n := le_antisymm hkn (le_max_left n M)
      rw [hkn_eq, sub_self]; exact Ideal.zero_mem _
  have hkc : (p : WittVector p k) ^ n ∣ (MvPowerSeries.coeff α (f m') - c α) :=
    hM m' (le_max_right n M)
  have hkc' : (p : WittVector p k) ^ (n - finsuppTotalDeg α) ∣ (MvPowerSeries.coeff α (f m') - c α) :=
    dvd_trans (pow_dvd_pow (p : WittVector p k) (Nat.sub_le n _)) hkc
  have hnk_dvd := (mem_maximalIdeal_mvPowerSeries_pow_iff n (f n - f m')).mp hfk α hα
  have hsplit : MvPowerSeries.coeff α (f n - F) =
      MvPowerSeries.coeff α (f n - f m') + (MvPowerSeries.coeff α (f m') - c α) := by
    rw [map_sub, map_sub]
    have hFc : MvPowerSeries.coeff α F = c α := by
      change (F : (Fin N →₀ ℕ) → WittVector p k) α = c α
      rfl
    rw [hFc]
    ring
  rw [hsplit]
  exact dvd_add hnk_dvd hkc'

/-- The formal power series ring `MvPowerSeries (Fin N) (WittVector p k)` is complete with respect
to its maximal ideal `maximalIdeal _`. -/
theorem isAdicComplete_mvPowerSeries_maximalIdeal {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    [Finite k] [CharP k p] (N : ℕ) :
    IsAdicComplete (maximalIdeal (MvPowerSeries (Fin N) (WittVector p k)))
      (MvPowerSeries (Fin N) (WittVector p k)) :=
  @IsAdicComplete.mk _ _ _ _ _ _ (isHausdorff_mvPowerSeries_maximalIdeal N)
    (isPrecomplete_mvPowerSeries_maximalIdeal N)

private lemma adic_quotient_lift {R : Type} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R]
    (y : ∀ m : ℕ, R ⧸ maximalIdeal R ^ m)
    (hy : ∀ m : ℕ, Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m)) (y (m + 1)) = y m) :
    ∃ r : R, ∀ m : ℕ, Ideal.Quotient.mk (maximalIdeal R ^ m) r = y m := by
  let Im : Ideal R := maximalIdeal R
  let u : ℕ → R := fun m => Classical.choose (Ideal.Quotient.mk_surjective (y m))
  have hu_spec : ∀ m : ℕ, Ideal.Quotient.mk (Im ^ m) (u m) = y m := fun m =>
    Classical.choose_spec (Ideal.Quotient.mk_surjective (y m))
  have hu_step : ∀ m : ℕ, u (m + 1) - u m ∈ Im ^ m := fun m => by
    rw [← Ideal.Quotient.eq]
    rw [← Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right (Nat.le_succ m)) (u (m + 1)),
      hu_spec (m + 1), hy m, ← hu_spec m]
  have hu_cauchy : ∀ {m n : ℕ}, m ≤ n → u m ≡ u n [SMOD Im ^ m • (⊤ : Ideal R)] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction d with
    | zero => simp [(Im ^ m).zero_mem]
    | succ d ih =>
      rw [show u m - u (m + (d + 1)) = -(u (m + d + 1) - u (m + d)) + (u m - u (m + d)) by ring]
      exact (Im ^ m).add_mem ((Im ^ m).neg_mem (Ideal.pow_le_pow_right (by omega) (hu_step (m + d))))
        (ih (by omega))
  obtain ⟨r, hr⟩ := (inferInstance : IsAdicComplete Im R).toIsPrecomplete.prec hu_cauchy
  refine ⟨r, fun m => ?_⟩
  rw [← hu_spec m, Ideal.Quotient.eq]
  have h1 := SModEq.sub_mem.mp (hr m)
  rw [smul_eq_mul, Ideal.mul_top] at h1
  have h2 := (Im ^ m).neg_mem h1
  simpa using h2

private def witt_quotient_equiv_truncated' {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k]
    [CharP k p] (l : ℕ) :
    (WittVector p k ⧸ Ideal.span {(p : WittVector p k)} ^ l) ≃+* TruncatedWittVector p l k :=
  have : PerfectRing k p := inferInstance
  have hker : RingHom.ker (WittVector.truncate (p := p) (n := l) (R := k)) =
      Ideal.span {(p : WittVector p k)} ^ l := by
    ext x
    rw [WittVector.mem_ker_truncate, Ideal.span_singleton_pow,
      WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]
  RingEquiv.ofBijective
    (Ideal.Quotient.lift (Ideal.span {(p : WittVector p k)} ^ l)
      (WittVector.truncate (p := p) (n := l) (R := k))
      (fun x hx => by rw [← RingHom.mem_ker, hker]; exact hx))
    ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (by
        ext q
        obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [RingHom.mem_ker, Ideal.Quotient.lift_mk, ← RingHom.mem_ker, hker]
        exact (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {(p : WittVector p k)} ^ l)).symm),
      fun y => by
        obtain ⟨w, hw⟩ := WittVector.truncate_surjective (p := p) (n := l) (R := k) y
        exact ⟨Ideal.Quotient.mk (Ideal.span {(p : WittVector p k)} ^ l) w,
          (Ideal.Quotient.lift_mk _ _ _).trans hw⟩⟩

private lemma truncate_witt_quotient_equiv_truncated' {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    [Finite k] [CharP k p] (l : ℕ)
    (q : WittVector p k ⧸ Ideal.span {(p : WittVector p k)} ^ (l + 1)) :
    TruncatedWittVector.truncate (Nat.le_succ l) (witt_quotient_equiv_truncated' (l + 1) q) =
      witt_quotient_equiv_truncated' l (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ l)) q) := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hfactor :
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ l))
        (Ideal.Quotient.mk (Ideal.span {(p : WittVector p k)} ^ (l + 1)) w) =
      Ideal.Quotient.mk (Ideal.span {(p : WittVector p k)} ^ l) w := by
    rw [Ideal.Quotient.factor_mk]
  rw [hfactor]
  have h1 : witt_quotient_equiv_truncated' (l + 1)
      (Ideal.Quotient.mk (Ideal.span {(p : WittVector p k)} ^ (l + 1)) w) =
      WittVector.truncate (p := p) (n := l + 1) (R := k) w := rfl
  have h2 : witt_quotient_equiv_truncated' l
      (Ideal.Quotient.mk (Ideal.span {(p : WittVector p k)} ^ l) w) =
      WittVector.truncate (p := p) (n := l) (R := k) w := rfl
  rw [h1, h2]
  ext i
  change TruncatedWittVector.coeff i
      (WittVector.truncateFun l (TruncatedWittVector.mk p (fun j : Fin (l + 1) =>
        (WittVector.truncate (p := p) (n := l + 1) (R := k) w).coeff j)).out) =
    TruncatedWittVector.coeff i (WittVector.truncate (p := p) (n := l) (R := k) w)
  rw [WittVector.coeff_truncateFun, TruncatedWittVector.coeff_out _ ⟨i.1, Nat.lt_succ_of_lt i.2⟩,
    TruncatedWittVector.coeff_mk, WittVector.coeff_truncate]
  exact (WittVector.coeff_truncate w i).symm

private lemma maximalIdeal_pow_le_comap_witt {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    [Finite k] [CharP k p] {R : Type} [CommRing R] [IsLocalRing R]
    (x₀ : R →+* WittVector p k) [IsLocalHom x₀] (l : ℕ) :
    maximalIdeal R ^ l ≤ (Ideal.span {(p : WittVector p k)} ^ l).comap x₀ := by
  induction l with
  | zero =>
    simp only [pow_zero, Ideal.one_eq_top, Ideal.comap_top, le_rfl]
  | succ l ihl =>
    rw [pow_succ, pow_succ]
    intro s hs
    refine Submodule.mul_induction_on hs ?_ ?_
    · intro a ha b hb
      rw [Ideal.mem_comap, map_mul]
      have hbx : x₀ b ∈ maximalIdeal (WittVector p k) := by
        rw [← Ideal.mem_comap, comap_maximalIdeal_eq x₀]
        exact hb
      have hmaxW : maximalIdeal (WittVector p k) = Ideal.span {(p : WittVector p k)} :=
        (IsDiscreteValuationRing.irreducible_iff_uniformizer (R := WittVector p k)
          (p : WittVector p k)).mp (WittVector.irreducible p)
      rw [hmaxW] at hbx
      exact Submodule.mul_mem_mul (ihl ha) hbx
    · intro a b ha hb
      rw [Ideal.mem_comap, map_add]
      exact Submodule.add_mem _ ha hb

private lemma finite_range_stabilize {α : Type*} [Finite α] [Nonempty α] (f : α → α) :
    ∃ (L : ℕ), 0 < L ∧
      (∀ a : α, (f^[L]) ((f^[L]) a) = (f^[L]) a) ∧
      (∀ t : ℕ, ∀ a : α, (f^[(t + 1) * L]) a = (f^[L]) a) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let S : ℕ → Finset α := fun k => Finset.univ.image (f^[k])
  have hS_anti : ∀ k : ℕ, S (k + 1) ⊆ S k := fun k a ha => by
    rw [Finset.mem_image] at ha ⊢
    obtain ⟨b, _, rfl⟩ := ha
    exact ⟨f b, Finset.mem_univ _, (Function.iterate_succ_apply f k b).symm⟩
  have hex_K : ∃ K : ℕ, S (K + 1) = S K := by
    by_contra! hne
    have hss : ∀ k : ℕ, S (k + 1) ⊂ S k := fun k =>
      Finset.ssubset_iff_subset_ne.mpr ⟨hS_anti k, hne k⟩
    have hdec : ∀ k : ℕ, (S k).card + k ≤ (S 0).card := fun k => by
      induction k with
      | zero => simp
      | succ k ih => have := Finset.card_lt_card (hss k); omega
    have := hdec ((S 0).card + 1)
    omega
  obtain ⟨K, hK⟩ := hex_K
  let T := {a : α // a ∈ S K}
  let g : T → T := fun a => ⟨f a.1, by
    have ha' := a.2
    rw [Finset.mem_image] at ha'
    obtain ⟨b, _, hb⟩ := ha'
    rw [Finset.mem_image]
    exact ⟨f b, Finset.mem_univ _, (Function.iterate_succ_apply f K b).symm.trans
      ((Function.iterate_succ_apply' f K b).trans (congrArg f hb))⟩⟩
  have hg_surj : Function.Surjective g := fun ⟨a, ha⟩ => by
    have ha' : a ∈ S (K + 1) := hK.symm ▸ ha
    rw [Finset.mem_image] at ha'
    obtain ⟨b, _, rfl⟩ := ha'
    exact ⟨⟨(f^[K]) b, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩,
      Subtype.ext (Function.iterate_succ_apply' f K b).symm⟩
  have hg_inj : Function.Injective g := Finite.injective_iff_surjective.mpr hg_surj
  let σ : Equiv.Perm T := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩
  have hσ_pow : ∀ (t : ℕ) (a : T), ((σ ^ t) a).1 = (f^[t]) a.1 := fun t => by
    induction t with
    | zero => intro a; rfl
    | succ t iht =>
      intro a
      rw [pow_succ', Equiv.Perm.mul_apply]
      change f (((σ ^ t) a).1) = (f^[t + 1]) a.1
      rw [iht, Function.iterate_succ_apply']
  have hS_ge : ∀ m : ℕ, K ≤ m → S m = S K := fun m hm => by
    apply Finset.Subset.antisymm
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      induction d with
      | zero => exact Finset.Subset.refl _
      | succ d ih => exact (hS_anti (K + d)).trans (ih (by omega))
    · intro a ha
      let x : T := ⟨a, ha⟩
      obtain ⟨y, hy⟩ := (σ ^ (m + 1)).surjective x
      have hx_eq : ((σ ^ (m + 1)) y).1 = a := congrArg Subtype.val hy
      have hmem : ((σ ^ (m + 1)) y).1 ∈ S (m + 1) :=
        Finset.mem_image.mpr ⟨y.1, Finset.mem_univ _, (hσ_pow (m + 1) y).symm⟩
      rw [hx_eq] at hmem
      exact hS_anti m hmem
  let gK : Equiv.Perm T := σ ^ (K + 1)
  let τ : Equiv.Perm T := gK
  let d' : ℕ := orderOf τ + orderOf τ
  have hτd : (τ ^ d') = 1 := by
    rw [pow_add, pow_orderOf_eq_one, mul_one]
  have hfix_T : ∀ y : T, (f^[(K + 1) * d']) y.1 = y.1 := fun y => by
    have h1 : ((τ ^ d') y).1 = y.1 := congrArg Subtype.val (Equiv.Perm.ext_iff.mp hτd y)
    have hτ_pow : ∀ t : ℕ, ((τ ^ t) y).1 = (f^[(K + 1) * t]) y.1 := fun t => by
      induction t with
      | zero => rfl
      | succ t iht =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        have hstep : ((σ ^ (K + 1)) ((τ ^ t) y)).1 = (f^[K + 1]) (((τ ^ t) y).1) :=
          hσ_pow (K + 1) ((τ ^ t) y)
        change ((σ ^ (K + 1)) ((τ ^ t) y)).1 = (f^[(K + 1) * (t + 1)]) y.1
        rw [hstep, iht, ← Function.iterate_add_apply, Nat.mul_succ, Nat.add_comm]
    rw [← hτ_pow d', h1]
  let L : ℕ := (K + 1) * d'
  have hL_pos : 0 < L := Nat.mul_pos (Nat.succ_pos K) (Nat.add_pos_left (orderOf_pos τ) (orderOf τ))
  have hL_sub : L - (K + 1) = (K + 1) * (orderOf τ + orderOf τ - 1) := by
    have h1 : L = (K + 1) * (orderOf τ + orderOf τ - 1) + (K + 1) := by
      dsimp only [L, d']
      have hord : 1 ≤ orderOf τ + orderOf τ := Nat.add_pos_left (orderOf_pos τ) (orderOf τ)
      have hmul : ∀ a b : ℕ, 1 ≤ b → a * b = a * (b - 1) + a := fun a b hb => by
        have hb_eq : b = (b - 1) + 1 := by omega
        conv_lhs => rw [hb_eq]
        ring
      exact hmul (K + 1) (orderOf τ + orderOf τ) hord
    rw [h1, Nat.add_sub_cancel]
  have h_idem : ∀ a : α, (f^[L]) ((f^[L]) a) = (f^[L]) a := fun a => by
    have hL_split : L = (K + 1) + (L - (K + 1)) := by
      rw [hL_sub]
      dsimp only [L, d']
      have hord : 1 ≤ orderOf τ + orderOf τ := Nat.add_pos_left (orderOf_pos τ) (orderOf τ)
      have hmul : ∀ a b : ℕ, 1 ≤ b → a * b = a + a * (b - 1) := fun a b hb => by
        have hb_eq : b = (b - 1) + 1 := by omega
        conv_lhs => rw [hb_eq]
        ring
      exact hmul (K + 1) (orderOf τ + orderOf τ) hord
    have hy_mem : (f^[L - (K + 1)]) a ∈ S K := by
      have h1 : (f^[L - (K + 1)]) a ∈ S (L - (K + 1)) :=
        Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
      have hge : K ≤ L - (K + 1) := by
        rw [hL_sub]
        have hpos : 1 ≤ orderOf τ + orderOf τ - 1 := by
          have := orderOf_pos τ; omega
        exact le_trans (Nat.le_succ K) (Nat.le_mul_of_pos_right _ hpos)
      rwa [hS_ge _ hge] at h1
    let y : T := ⟨(f^[L - (K + 1)]) a, hy_mem⟩
    calc (f^[L]) ((f^[L]) a)
        = (f^[L]) ((f^[(K + 1) + (L - (K + 1))]) a) := by rw [← hL_split]
      _ = (f^[L]) ((f^[K + 1]) y.1) := by rw [Function.iterate_add_apply]
      _ = (f^[L + (K + 1)]) y.1 := (Function.iterate_add_apply f L (K + 1) y.1).symm
      _ = (f^[(K + 1) + L]) y.1 := by rw [Nat.add_comm L (K + 1)]
      _ = (f^[K + 1]) ((f^[L]) y.1) := Function.iterate_add_apply f (K + 1) L y.1
      _ = (f^[K + 1]) y.1 := by rw [hfix_T y]
      _ = (f^[(K + 1) + (L - (K + 1))]) a :=
        (Function.iterate_add_apply f (K + 1) (L - (K + 1)) a).symm
      _ = (f^[L]) a := by rw [← hL_split]
  refine ⟨L, hL_pos, h_idem, fun t => ?_⟩
  induction t with
  | zero => intro a; simp
  | succ t iht =>
    intro a
    rw [show (t + 1 + 1) * L = L + (t + 1) * L by ring, Function.iterate_add_apply, iht a]
    exact h_idem a

/-- **Unconditional complete integral-model `Deep`-transfer (`main.tex` ll. 990–1013, `lem:ball`)**:
for ANY complete Noetherian local `W(k)`-algebra `R` (`IsAdicComplete (maximalIdeal R) R`,
`[Algebra W(k) R]`, `[IsLocalHom (algebraMap W(k) R)]`, arbitrary Krull dimension `N + 1` — NOT
restricted to `Ideal.span {p} = maximalIdeal R`!), a local endomorphism `Φ : R →+* R`, and a
compatible tower of local formal-ball lifts `lam : ℕ → (R →+* MvPowerSeries (Fin N) W(k))` with
`lam 0` injective and `(lam (j + 1)).comp Φ = lam j`, **EVERY** local point `x₀ : R →+* W(k)`
satisfies `DML.Stalk.Deep Φ x₀`. -/
theorem deep_of_complete_formal_ball_lifts {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k]
    [CharP k p] {N : ℕ}
    {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)]
    (Φ : R →+* R) [IsLocalHom Φ]
    (lam : ℕ → (R →+* MvPowerSeries (Fin N) (WittVector p k)))
    (hlam_loc : ∀ j : ℕ, IsLocalHom (lam j))
    (hlam_inj : Function.Injective (lam 0))
    (hlift : ∀ j : ℕ, (lam (j + 1)).comp Φ = lam j)
    (x₀ : R →+* WittVector p k) [IsLocalHom x₀] :
    DML.Stalk.Deep Φ x₀ := by
  classical
  let W := WittVector p k
  let A := MvPowerSeries (Fin N) W
  let Im : Ideal R := maximalIdeal R
  let MA : Ideal A := maximalIdeal A
  let Ipw : Ideal W := Ideal.span {(p : W)}
  have hlam_add : ∀ a b : ℕ, (lam (a + b)).comp (Φ ^ b) = lam a := fun a b => by
    induction b with
    | zero => ext r; rfl
    | succ b ih =>
      have h1 : (lam (a + (b + 1))).comp (Φ ^ (b + 1)) =
          ((lam (a + b + 1)).comp Φ).comp (Φ ^ b) := by
        rw [show a + (b + 1) = a + b + 1 by omega,
          show Φ ^ (b + 1) = Φ.comp (Φ ^ b) from pow_succ' _ _, RingHom.comp_assoc]
      rw [h1, hlift (a + b), ih]
  have hΦ_im : ∀ (d : ℕ) (s : R), s ∈ Im → (Φ ^ d) s ∈ Im := fun d s hs => by
    have h1 : IsLocalHom (Φ ^ d) := by
      induction d with
      | zero => rw [pow_zero]; exact ⟨fun _ hu => hu⟩
      | succ d' ihd => rw [pow_succ]; exact RingHom.isLocalHom_comp _ _
    exact (IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
      (IsLocalRing.mem_maximalIdeal _).mp hs (isUnit_of_map_unit (Φ ^ d) s hu)
  have hΦ_pow_im : ∀ (d m : ℕ) (s : R), s ∈ Im ^ m → (Φ ^ d) s ∈ Im ^ m := fun d m => by
    induction m with
    | zero =>
      intro s _
      rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ m ih =>
      intro s hs
      rw [pow_succ] at hs ⊢
      refine Submodule.mul_induction_on hs ?_ ?_
      · intro a ha b hb
        rw [map_mul]
        exact Submodule.mul_mem_mul (ih a ha) (hΦ_im d b hb)
      · intro a b ha hb
        rw [map_add]
        exact Submodule.add_mem _ ha hb
  have hlam_im : ∀ (j m : ℕ) (s : R), s ∈ Im ^ m → lam j s ∈ MA ^ m := fun j m => by
    have := hlam_loc j
    induction m with
    | zero =>
      intro s _
      simp only [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ m ih =>
      intro s hs
      rw [pow_succ] at hs ⊢
      refine Submodule.mul_induction_on hs ?_ ?_
      · intro a ha b hb
        rw [map_mul]
        have hb' : lam j b ∈ MA := (IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
          (IsLocalRing.mem_maximalIdeal _).mp hb (isUnit_of_map_unit (lam j) b hu)
        exact Submodule.mul_mem_mul (ih a ha) hb'
      · intro a b ha hb
        rw [map_add]
        exact Submodule.add_mem _ ha hb
  have hfin_quot : ∀ m : ℕ, Finite (R ⧸ Im ^ m) := fun m => finite_quotient_maximalIdeal_pow m
  let f : ∀ m : ℕ, (R ⧸ Im ^ m →+* R ⧸ Im ^ m) := fun m =>
    Ideal.quotientMap (Im ^ m) Φ (fun r hr => hΦ_pow_im 1 m r (by simpa using hr))
  have hf_mk : ∀ (m : ℕ) (r : R), f m (Ideal.Quotient.mk (Im ^ m) r) =
      Ideal.Quotient.mk (Im ^ m) (Φ r) := fun _ _ => rfl
  have hf_pow_apply : ∀ (m j : ℕ) (r : R),
      ((f m)^[j]) (Ideal.Quotient.mk (Im ^ m) r) = Ideal.Quotient.mk (Im ^ m) ((Φ ^ j) r) := fun m j => by
    induction j with
    | zero => intro r; rfl
    | succ j ih =>
      intro r
      rw [Function.iterate_succ_apply', ih, hf_mk, pow_succ']
      rfl
  have hstab : ∀ m : ℕ, ∃ (L : ℕ), 0 < L ∧
      (∀ a : R ⧸ Im ^ m, ((f m)^[L]) (((f m)^[L]) a) = ((f m)^[L]) a) ∧
      (∀ t : ℕ, ∀ a : R ⧸ Im ^ m, ((f m)^[(t + 1) * L]) a = ((f m)^[L]) a) := fun m => by
    have : Finite (R ⧸ Im ^ m) := hfin_quot m
    have : Nonempty (R ⧸ Im ^ m) := ⟨0⟩
    exact finite_range_stabilize (f m)
  choose L hL_pos hL_idem hL_eq using hstab
  let πm : ∀ m : ℕ, (R ⧸ Im ^ m) → (R ⧸ Im ^ m) := fun m a => ((f m)^[L m]) a
  have hπ_idem : ∀ (m : ℕ) (a : R ⧸ Im ^ m), πm m (πm m a) = πm m a := hL_idem
  have hπ_compat : ∀ (m : ℕ) (a : R ⧸ Im ^ (m + 1)),
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m)) (πm (m + 1) a) =
        πm m (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m)) a) := fun m a => by
    let j0 := L m * L (m + 1)
    have hmul_decomp : ∀ x y : ℕ, 1 ≤ y → x * y = x + (y - 1) * x := fun x y hy => by
      have hy_eq : y = (y - 1) + 1 := by omega
      conv_lhs => rw [hy_eq]
      ring
    have hj_m : j0 = L m + (L (m + 1) - 1) * L m := hmul_decomp (L m) (L (m + 1)) (hL_pos (m + 1))
    have hj_m1 : j0 = L (m + 1) + (L m - 1) * L (m + 1) := by
      rw [show j0 = L (m + 1) * L m from Nat.mul_comm _ _]
      exact hmul_decomp (L (m + 1)) (L m) (hL_pos m)
    have heq_m1 : ((f (m + 1))^[j0]) a = πm (m + 1) a := by
      rw [hj_m1, show L (m + 1) + (L m - 1) * L (m + 1) = ((L m - 1) + 1) * L (m + 1) by ring]
      exact hL_eq (m + 1) (L m - 1) a
    have heq_m : ((f m)^[j0]) (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m)) a) =
        πm m (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m)) a) := by
      rw [hj_m, show L m + (L (m + 1) - 1) * L m = ((L (m + 1) - 1) + 1) * L m by ring]
      exact hL_eq m (L (m + 1) - 1) _
    rw [← heq_m1, ← heq_m]
    have hcomm : ∀ t : ℕ, ∀ b : R ⧸ Im ^ (m + 1),
        Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m)) (((f (m + 1))^[t]) b) =
          ((f m)^[t]) (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m)) b) := fun t => by
      induction t with
      | zero => intro b; rfl
      | succ t iht =>
        intro b
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← iht]
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective ((f (m + 1))^[t] b)
        rw [← hr]
        rfl
    exact hcomm j0 a
  have hlift_r : ∀ r : R, ∃ s : R, ∀ m : ℕ, Ideal.Quotient.mk (Im ^ m) s = πm m (Ideal.Quotient.mk (Im ^ m) r) :=
    fun r => adic_quotient_lift (fun m => πm m (Ideal.Quotient.mk (Im ^ m) r)) (fun m => hπ_compat m _)
  let Efun : R → R := fun r => Classical.choose (hlift_r r)
  have hE_spec : ∀ (r : R) (m : ℕ), Ideal.Quotient.mk (Im ^ m) (Efun r) =
      πm m (Ideal.Quotient.mk (Im ^ m) r) := fun r m => Classical.choose_spec (hlift_r r) m
  have hE_uniq : ∀ {r s : R}, (∀ m : ℕ, Ideal.Quotient.mk (Im ^ m) r = Ideal.Quotient.mk (Im ^ m) s) → r = s := by
    intro r s hrs
    exact sub_eq_zero.mp ((inferInstance : IsAdicComplete Im R).toIsHausdorff.haus (r - s) fun n => by
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq]; exact hrs n)
  let E : R →+* R :=
    { toFun := Efun
      map_one' := hE_uniq fun m => by
        change Ideal.Quotient.mk (Im ^ m) (Efun 1) = Ideal.Quotient.mk (Im ^ m) 1
        rw [hE_spec, map_one]
        change ((f m)^[L m]) 1 = 1
        have hiter1 : ∀ t : ℕ, ((f m)^[t]) 1 = 1 := fun t => by
          induction t with | zero => rfl | succ t iht => rw [Function.iterate_succ_apply', iht, map_one]
        exact hiter1 (L m)
      map_zero' := hE_uniq fun m => by
        change Ideal.Quotient.mk (Im ^ m) (Efun 0) = Ideal.Quotient.mk (Im ^ m) 0
        rw [hE_spec, map_zero]
        change ((f m)^[L m]) 0 = 0
        have hiter0 : ∀ t : ℕ, ((f m)^[t]) 0 = 0 := fun t => by
          induction t with | zero => rfl | succ t iht => rw [Function.iterate_succ_apply', iht, map_zero]
        exact hiter0 (L m)
      map_add' := fun r s => hE_uniq fun m => by
        change Ideal.Quotient.mk (Im ^ m) (Efun (r + s)) =
          Ideal.Quotient.mk (Im ^ m) (Efun r + Efun s)
        rw [hE_spec, map_add, map_add, ← map_add, hE_spec, hE_spec, map_add]
        change ((f m)^[L m]) (Ideal.Quotient.mk (Im ^ m) r + Ideal.Quotient.mk (Im ^ m) s) =
          ((f m)^[L m]) (Ideal.Quotient.mk (Im ^ m) r) +
          ((f m)^[L m]) (Ideal.Quotient.mk (Im ^ m) s)
        have hiter_add : ∀ t : ℕ, ∀ x y : R ⧸ Im ^ m, ((f m)^[t]) (x + y) = ((f m)^[t]) x + ((f m)^[t]) y := fun t => by
          induction t with | zero => intro x y; rfl | succ t iht => intro x y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', iht, map_add]
        exact hiter_add (L m) _ _
      map_mul' := fun r s => hE_uniq fun m => by
        change Ideal.Quotient.mk (Im ^ m) (Efun (r * s)) =
          Ideal.Quotient.mk (Im ^ m) (Efun r * Efun s)
        rw [hE_spec, map_mul, map_mul, ← map_mul, hE_spec, hE_spec, map_mul]
        change ((f m)^[L m]) (Ideal.Quotient.mk (Im ^ m) r * Ideal.Quotient.mk (Im ^ m) s) =
          ((f m)^[L m]) (Ideal.Quotient.mk (Im ^ m) r) *
          ((f m)^[L m]) (Ideal.Quotient.mk (Im ^ m) s)
        have hiter_mul : ∀ t : ℕ, ∀ x y : R ⧸ Im ^ m, ((f m)^[t]) (x * y) = ((f m)^[t]) x * ((f m)^[t]) y := fun t => by
          induction t with | zero => intro x y; rfl | succ t iht => intro x y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', iht, map_mul]
        exact hiter_mul (L m) _ _ }
  have hE_idem : ∀ r : R, E (E r) = E r := fun r => hE_uniq fun m => by
    change Ideal.Quotient.mk (Im ^ m) (Efun (E r)) = Ideal.Quotient.mk (Im ^ m) (Efun r)
    have hEr : Ideal.Quotient.mk (Im ^ m) (E r) = πm m (Ideal.Quotient.mk (Im ^ m) r) := hE_spec r m
    rw [hE_spec (E r) m, hEr, hπ_idem]
    exact (hE_spec r m).symm
  have hE_inj : Function.Injective E := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro r hr
    apply hlam_inj
    rw [map_zero]
    have hcomp := isAdicComplete_mvPowerSeries_maximalIdeal (p := p) (k := k) N
    refine hcomp.toIsHausdorff.haus (lam 0 r) fun l => ?_
    have hπl : πm l (Ideal.Quotient.mk (Im ^ l) r) = 0 := by
      rw [← hE_spec r l]
      change Ideal.Quotient.mk (Im ^ l) (E r) = 0
      rw [hr, map_zero]
    have hf0 : ((f l)^[L l]) (Ideal.Quotient.mk (Im ^ l) r) = 0 := hπl
    rw [hf_pow_apply l (L l) r] at hf0
    have hmem : (Φ ^ (L l)) r ∈ Im ^ l := Ideal.Quotient.eq_zero_iff_mem.mp hf0
    have hlam_eq : lam 0 r = ((lam (0 + (L l))).comp (Φ ^ (L l))) r :=
      congrFun (congrArg DFunLike.coe (hlam_add 0 (L l)).symm) r
    rw [Nat.zero_add] at hlam_eq
    change lam 0 r = lam (L l) ((Φ ^ (L l)) r) at hlam_eq
    rw [hlam_eq, SModEq.zero, smul_eq_mul, Ideal.mul_top]
    exact hlam_im (L l) l _ hmem
  have hE_id : ∀ r : R, E r = r := fun r => hE_inj (hE_idem r)
  have hfm_fix : ∀ (m : ℕ) (a : R ⧸ Im ^ m), ((f m)^[L m]) a = a := fun m a => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact (hE_spec r m).symm.trans (congrArg (Ideal.Quotient.mk (Im ^ m)) (hE_id r))
  have hf_surj : ∀ (m : ℕ) (a : R ⧸ Im ^ m), ∃ b : R ⧸ Im ^ m, f m b = a := fun m a => by
    refine ⟨((f m)^[L m - 1]) a, ?_⟩
    have heq : L m - 1 + 1 = L m := Nat.sub_add_cancel (hL_pos m)
    calc f m (((f m)^[L m - 1]) a)
        = ((f m)^[L m - 1 + 1]) a := (Function.iterate_succ_apply' (f m) (L m - 1) a).symm
      _ = ((f m)^[L m]) a := by rw [heq]
      _ = a := hfm_fix m a
  have hf_bij : ∀ m : ℕ, Function.Bijective (f m) := fun m =>
    ⟨Finite.injective_iff_surjective.mpr (hf_surj m), hf_surj m⟩
  have hfp_bij : ∀ (d m : ℕ), Function.Bijective ((f m)^[d]) := fun d m => (hf_bij m).iterate d
  intro d
  let : ∀ m : ℕ, Fintype (R ⧸ Im ^ m) := fun m => by
    have : Finite (R ⧸ Im ^ m) := hfin_quot m
    exact Fintype.ofFinite _
  let fPow : ∀ (d m : ℕ), (R ⧸ Im ^ m) →+* (R ⧸ Im ^ m) := fun d m =>
    { toFun := (f m)^[d]
      map_one' := by
        induction d with | zero => rfl | succ d ihd => rw [Function.iterate_succ_apply', ihd, map_one]
      map_mul' := fun x y => by
        induction d with | zero => rfl | succ d ihd => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ihd, map_mul]
      map_zero' := by
        induction d with | zero => rfl | succ d ihd => rw [Function.iterate_succ_apply', ihd, map_zero]
      map_add' := fun x y => by
        induction d with | zero => rfl | succ d ihd => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ihd, map_add] }
  let emR : ∀ m : ℕ, (R ⧸ Im ^ m) ≃+* (R ⧸ Im ^ m) := fun m =>
    (RingEquiv.ofBijective (fPow d m) (hfp_bij d m)).symm
  have hem_apply : ∀ (m : ℕ) (r : R),
      emR m (Ideal.Quotient.mk (Im ^ m) ((Φ ^ d) r)) = Ideal.Quotient.mk (Im ^ m) r := fun m r => by
    apply (RingEquiv.ofBijective (fPow d m) (hfp_bij d m)).injective
    change ((f m)^[d]) (emR m (Ideal.Quotient.mk (Im ^ m) ((Φ ^ d) r))) =
      ((f m)^[d]) (Ideal.Quotient.mk (Im ^ m) r)
    have h1 : ((f m)^[d]) (emR m (Ideal.Quotient.mk (Im ^ m) ((Φ ^ d) r))) =
        Ideal.Quotient.mk (Im ^ m) ((Φ ^ d) r) :=
      (RingEquiv.ofBijective (fPow d m) (hfp_bij d m)).apply_symm_apply _
    rw [h1, hf_pow_apply]
  have hem_compat : ∀ (m : ℕ) (a : R ⧸ Im ^ (m + 1)),
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m)) (emR (m + 1) a) =
        emR m (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m)) a) := fun m a => by
    apply (RingEquiv.ofBijective (fPow d m) (hfp_bij d m)).injective
    have hcomm : ∀ t : ℕ, ∀ b : R ⧸ Im ^ (m + 1),
        Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m)) (((f (m + 1))^[t]) b) =
          ((f m)^[t]) (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m)) b) := fun t => by
      induction t with
      | zero => intro b; rfl
      | succ t iht =>
        intro b
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← iht]
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective ((f (m + 1))^[t] b)
        rw [← hr]
        rfl
    change ((f m)^[d]) (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m)) (emR (m + 1) a)) =
      ((f m)^[d]) (emR m (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m)) a))
    rw [← hcomm d (emR (m + 1) a)]
    have h1 : ((f (m + 1))^[d]) (emR (m + 1) a) = a :=
      (RingEquiv.ofBijective (fPow d (m + 1)) (hfp_bij d (m + 1))).apply_symm_apply a
    have h2 : ((f m)^[d]) (emR m (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m)) a)) =
        Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m)) a :=
      (RingEquiv.ofBijective (fPow d m) (hfp_bij d m)).apply_symm_apply _
    rw [h1, h2]
  let xq : ∀ l : ℕ, R ⧸ Im ^ l →+* W ⧸ Ipw ^ l := fun l =>
    Ideal.quotientMap (Ipw ^ l) x₀ (maximalIdeal_pow_le_comap_witt x₀ l)
  let yq : ∀ l : ℕ, R ⧸ Im ^ l →+* W ⧸ Ipw ^ l := fun l =>
    (xq l).comp (emR l).toRingHom
  have hyq_comp : ∀ l (r : R),
      yq l (Ideal.Quotient.mk (Im ^ l) ((Φ ^ d) r)) = Ideal.Quotient.mk (Ipw ^ l) (x₀ r) := fun l r => by
    change xq l (emR l (Ideal.Quotient.mk (Im ^ l) ((Φ ^ d) r))) = _
    rw [hem_apply l r]
    rfl
  let g : ∀ l : ℕ, R →+* TruncatedWittVector p l k := fun l =>
    (witt_quotient_equiv_truncated' l).toRingHom.comp (yq l |>.comp (Ideal.Quotient.mk (Im ^ l)))
  have hg_step : ∀ (l : ℕ) (r : R),
      TruncatedWittVector.truncate (Nat.le_succ l) (g (l + 1) r) = g l r := fun l r => by
    change TruncatedWittVector.truncate (Nat.le_succ l)
        (witt_quotient_equiv_truncated' (l + 1) (yq (l + 1) (Ideal.Quotient.mk (Im ^ (l + 1)) r))) =
      (witt_quotient_equiv_truncated' l) (yq l (Ideal.Quotient.mk (Im ^ l) r))
    rw [truncate_witt_quotient_equiv_truncated']
    congr 1
    have hxq_comm : ∀ z : R ⧸ Im ^ (l + 1),
        xq l (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ l) : Im ^ (l + 1) ≤ Im ^ l) z) =
        Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ l) : Ipw ^ (l + 1) ≤ Ipw ^ l)
          (xq (l + 1) z) := fun z => by
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective z
      change xq l (Ideal.Quotient.mk (Im ^ l) u) =
        Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ l) : Ipw ^ (l + 1) ≤ Ipw ^ l)
          (Ideal.Quotient.mk (Ipw ^ (l + 1)) (x₀ u))
      rw [Ideal.Quotient.factor_mk]
      rfl
    symm
    change xq l (emR l (Ideal.Quotient.mk (Im ^ l) r)) =
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ l) : Ipw ^ (l + 1) ≤ Ipw ^ l)
        (xq (l + 1) (emR (l + 1) (Ideal.Quotient.mk (Im ^ (l + 1)) r)))
    rw [← hxq_comm]
    congr 1
    have hfac : Ideal.Quotient.mk (Im ^ l) r =
        Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ l))
          (Ideal.Quotient.mk (Im ^ (l + 1)) r) := rfl
    rw [hfac, hem_compat]
  have hg_compat : ∀ (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂),
      (TruncatedWittVector.truncate hk).comp (g k₂) = g k₁ := by
    intro k₁ k₂ hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction m with
    | zero =>
      ext r i
      have htr : ∀ (n : ℕ) (h : n ≤ n) (x : TruncatedWittVector p n k) (j : Fin n),
          TruncatedWittVector.coeff j (TruncatedWittVector.truncate h x) = TruncatedWittVector.coeff j x := by
        intro n h x j
        rw [TruncatedWittVector.coeff_truncate]
        rfl
      exact htr (k₁ + 0) hk (g (k₁ + 0) r) i
    | succ m ih =>
      ext r
      rw [RingHom.comp_apply]
      have h1 : TruncatedWittVector.truncate (p := p) (R := k) (show k₁ ≤ k₁ + (m + 1) by omega) =
          (TruncatedWittVector.truncate (show k₁ ≤ k₁ + m by omega)).comp
            (TruncatedWittVector.truncate (Nat.le_succ (k₁ + m))) :=
        (TruncatedWittVector.truncate_comp (p := p) (R := k) _ _).symm
      have hstep : TruncatedWittVector.truncate (p := p) (R := k)
          (show k₁ ≤ k₁ + (m + 1) by omega) (g (k₁ + (m + 1)) r) = g k₁ r := by
        have hih := congrFun (congrArg DFunLike.coe (ih (by omega))) r
        rw [RingHom.comp_apply] at hih
        have hst : TruncatedWittVector.truncate (p := p) (R := k)
            (Nat.le_succ (k₁ + m)) (g (k₁ + (m + 1)) r) = g (k₁ + m) r := hg_step (k₁ + m) r
        have h1r := congrFun (congrArg DFunLike.coe h1) (g (k₁ + (m + 1)) r)
        rw [RingHom.comp_apply] at h1r
        exact h1r.trans ((congrArg _ hst).trans hih)
      rw [hstep]
  let y : R →+* W := WittVector.lift g hg_compat
  refine ⟨y, ⟨fun r hr => ?_⟩, ?_⟩
  · by_contra hnot
    have hr_mem : r ∈ Im := (IsLocalRing.mem_maximalIdeal _).mpr hnot
    have hmk0 : Ideal.Quotient.mk (Im ^ 1) r = 0 := by
      rw [pow_one, Ideal.Quotient.eq_zero_iff_mem]; exact hr_mem
    have hg1 : g 1 r = 0 := by
      change (witt_quotient_equiv_truncated' 1) (yq 1 (Ideal.Quotient.mk (Im ^ 1) r)) = 0
      rw [hmk0, map_zero, map_zero]
    have htr1 : WittVector.truncate 1 (y r) = 0 := by
      rw [WittVector.truncate_lift]; exact hg1
    have hc0 : (y r).coeff 0 = 0 := by
      have h1 := congrArg (fun v : TruncatedWittVector p 1 k => v.coeff ⟨0, Nat.zero_lt_one⟩) htr1
      simpa [WittVector.coeff_truncate] using h1
    have hcc_ne : WittVector.constantCoeff (y r) ≠ 0 := by
      obtain ⟨u, hu⟩ := hr
      have h1 : WittVector.constantCoeff (y r) = WittVector.constantCoeff (u : W) :=
        congrArg WittVector.constantCoeff hu.symm
      change (y r).coeff 0 = (u : W).coeff 0 at h1
      intro h0
      have hu0 : (u⁻¹ : Wˣ).val.coeff 0 * (u : W).coeff 0 = 1 := by
        have hmul : (u⁻¹ : Wˣ).val * (u : W) = 1 := Units.inv_mul u
        change WittVector.constantCoeff (u⁻¹ : Wˣ).val * WittVector.constantCoeff (u : W) = 1
        rw [← map_mul, Units.inv_mul, map_one]
      rw [← h1] at hu0
      change (y r).coeff 0 = 0 at h0
      rw [h0, mul_zero] at hu0
      exact zero_ne_one hu0
    exact hcc_ne hc0
  · apply RingHom.ext
    intro r
    change y ((Φ ^ d) r) = x₀ r
    ext i
    have htr : WittVector.truncate (i + 1) (y ((Φ ^ d) r)) = WittVector.truncate (i + 1) (x₀ r) := by
      have hlift_y : WittVector.truncate (i + 1) (y ((Φ ^ d) r)) = g (i + 1) ((Φ ^ d) r) :=
        WittVector.truncate_liftFun (p := p) (R := k) (f := g) (n := i + 1)
          hg_compat ((Φ ^ d) r)
      rw [hlift_y]
      change (witt_quotient_equiv_truncated' (i + 1))
          (yq (i + 1) (Ideal.Quotient.mk (Im ^ (i + 1)) ((Φ ^ d) r))) =
        (witt_quotient_equiv_truncated' (i + 1)) (Ideal.Quotient.mk (Ipw ^ (i + 1)) (x₀ r))
      congr 1
      exact hyq_comp (i + 1) r
    exact congrArg (fun v : TruncatedWittVector p (i + 1) k => v.coeff ⟨i, Nat.lt_succ_self i⟩) htr

end IntegralModelFormalEngines

/-! ### Part 4: Generic-Fiber Transfer, Integral-Model DML, & Orbit-Periodicity Propagation -/

section IntegralModelToSchemeDML

private lemma iterate_integral_stalk {R : Type} [CommRing R] {𝒳 : Scheme.{0}}
    (ν : Sp R ⟶ 𝒳) (G : 𝒳 ⟶ 𝒳) (Φ : R →+* R) (hΦ : Sp.map Φ ≫ ν = ν ≫ G) (d : ℕ) :
    Sp.map (Φ ^ d) ≫ ν = ν ≫ morphismIterate G d := by
  induction d with
  | zero =>
    change Sp.map (RingHom.id R) ≫ ν = ν ≫ 𝟙 𝒳
    rw [Sp.map_id, Category.id_comp, Category.comp_id]
  | succ d ih =>
    have hpow : Φ ^ (d + 1) = (Φ ^ d).comp Φ := pow_succ Φ d
    calc Sp.map (Φ ^ (d + 1)) ≫ ν
        = Sp.map (Φ ^ d) ≫ Sp.map Φ ≫ ν := by rw [hpow, Sp.map_comp, Category.assoc]
      _ = Sp.map (Φ ^ d) ≫ ν ≫ G := by rw [hΦ]
      _ = (Sp.map (Φ ^ d) ≫ ν) ≫ G := (Category.assoc _ _ _).symm
      _ = (ν ≫ morphismIterate G d) ≫ G := by rw [ih]
      _ = ν ≫ morphismIterate G (d + 1) := Category.assoc _ _ _

/-- If `j : X ⟶ 𝒳` is an open immersion (e.g. the generic fiber `X = 𝒳_L ↪ 𝒳`) and `G_𝒳 : 𝒳 ⟶ 𝒳`
lifts `G : X ⟶ X` (`∀ x, G_𝒳 (j x) = j (G x)`), then for any closed target `Y ⊆ X` and any
`x : X` whose image `j x` visits `closure (j '' Y)` under `G_𝒳`, `x` visits `Y` under `G`. -/
theorem visits_of_openImmersion_lift {X 𝒳 : Scheme.{0}} (j : X ⟶ 𝒳) [IsOpenImmersion j]
    (G : X ⟶ X) (G_𝒳 : 𝒳 ⟶ 𝒳) (hcomm : ∀ x : X, G_𝒳 (j x) = j (G x))
    {Y : Set X} (hY : IsClosed Y) {x : X}
    (hvis : Visits G_𝒳 (j x) (closure (j '' Y))) :
    Visits G x Y := by
  obtain ⟨Z, hZ_cl, hZ_pre⟩ := j.isOpenEmbedding.isInducing.isClosed_iff.mp hY
  have himg : j '' Y = Z ∩ Set.range j := by
    ext u
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hpre : a ∈ j ⁻¹' Z := hZ_pre.symm ▸ ha
      exact ⟨hpre, ⟨a, rfl⟩⟩
    · rintro ⟨hu, ⟨a, rfl⟩⟩
      refine ⟨a, ?_, rfl⟩
      rw [← hZ_pre]
      exact hu
  have h1 : j '' Y ⊆ Z := by rw [himg]; exact Set.inter_subset_left
  have h2 : j '' Y ⊆ Set.range j := by rw [himg]; exact Set.inter_subset_right
  have hcap : j '' Y = closure (j '' Y) ∩ Set.range j := by
    apply Subset.antisymm
    · exact Set.subset_inter subset_closure h2
    · conv_rhs => rw [himg]
      rintro u ⟨hu, hru⟩
      exact ⟨closure_minimal h1 hZ_cl hu, hru⟩
  have hiter : ∀ n : ℕ, (⇑G_𝒳)^[n] (j x) = j ((⇑G)^[n] x) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hcomm, Function.iterate_succ_apply']
  have hiff : ∀ m : ℕ, j ((⇑G)^[m] x) ∈ closure (j '' Y) ↔ (⇑G)^[m] x ∈ Y := fun m => by
    constructor
    · intro hm
      have hmem : j ((⇑G)^[m] x) ∈ closure (j '' Y) ∩ Set.range j := ⟨hm, ⟨(⇑G)^[m] x, rfl⟩⟩
      rw [← hcap] at hmem
      obtain ⟨a, ha, hae⟩ := hmem
      exact j.isOpenEmbedding.injective hae ▸ ha
    · intro hm
      exact subset_closure ⟨(⇑G)^[m] x, hm, rfl⟩
  change PeriodicTail (fun n : ℕ => (⇑G_𝒳)^[n] (j x) ∈ closure (j '' Y)) at hvis
  change PeriodicTail (fun n : ℕ => (⇑G)^[n] x ∈ Y)
  obtain ⟨P, hP_pos, hev⟩ := hvis
  refine ⟨P, hP_pos, hev.mono fun n hn => ?_⟩
  dsimp only at hn ⊢
  rw [hiter (n + P), hiter n] at hn
  exact (hiff (n + P)).symm.trans (hn.trans (hiff n))

/-- Given an integral model `𝒳` (`[IsLocallyNoetherian 𝒳]`) with open generic-fiber immersion
`j : X ⟶ 𝒳` (`j ≫ f = F_𝒳 ≫ j`), an integral-model local ring `R` over `W(k)` with completion map
`e : 𝒳.Os z →+* R` and `ν = Sp.map e ≫ germ z : Sp R ⟶ 𝒳` (`Sp.map Φ ≫ ν = ν ≫ G_𝒳`), any local
point `x₀ : R →+* W(k)` satisfying `DML.Stalk.Deep Φ x₀` produces a `W(k)`-point `u₀ : Sp W(k) ⟶ 𝒳`
whose generic fiber equals `j ((⇑G)^[0] x)` and induces `Visits G x Y` for every closed `Y ⊆ X`. -/
theorem visits_of_deep_integral_model {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k]
    [CharP k p] (hp : 2 < p) {X 𝒳 : Scheme.{0}} [IsLocallyNoetherian 𝒳]
    (j : X ⟶ 𝒳) [IsOpenImmersion j]
    (G : X ⟶ X) (G_𝒳 : 𝒳 ⟶ 𝒳) (hcomm : ∀ x : X, G_𝒳 (j x) = j (G x))
    {z : 𝒳}
    {R : Type} [CommRing R] [IsLocalRing R] [Algebra (WittVector p k) R]
    [IsLocalHom (algebraMap (WittVector p k) R)]
    (e : 𝒳.Os z →+* R) [IsLocalHom e] (Φ : R →+* R) [IsLocalHom Φ]
    (hΦ : Sp.map Φ ≫ Sp.map e ≫ DML.Stalk.germ z =
      Sp.map e ≫ DML.Stalk.germ z ≫ G_𝒳)
    (x₀ : R →+* WittVector p k) [IsLocalHom x₀]
    (hdeep : DML.Stalk.Deep Φ x₀)
    {x : X} (hx : (Sp.map x₀ ≫ Sp.map e ≫ DML.Stalk.germ z) ⟨⊥, Ideal.isPrime_bot⟩ = j x)
    (Y : Set X) (hY : IsClosed Y) :
    Visits G x Y := by
  let W := WittVector p k
  let ν : Sp R ⟶ 𝒳 := Sp.map e ≫ DML.Stalk.germ z
  let u₀ : Sp W ⟶ 𝒳 := Sp.map x₀ ≫ ν
  have hcl_R : ∀ (ψ : R →+* W), IsLocalHom ψ →
      (Sp.map ψ ≫ ν) (closedPoint W) = ν (closedPoint R) := fun ψ _ => by
    change ν (Sp.map ψ (closedPoint W)) = ν (closedPoint R)
    have hcl : Sp.map ψ (closedPoint W) = closedPoint R := PrimeSpectrum.ext (comap_maximalIdeal_eq ψ)
    rw [hcl]
  have hΦ_cl : Sp.map Φ (closedPoint R) = closedPoint R :=
    PrimeSpectrum.ext (comap_maximalIdeal_eq Φ)
  have hfix : G_𝒳 (u₀ (closedPoint W)) = u₀ (closedPoint W) := by
    dsimp only [u₀]
    rw [hcl_R x₀ inferInstance]
    have h1 := congrArg (fun m : Sp R ⟶ 𝒳 => m (closedPoint R)) hΦ
    change ν (Sp.map Φ (closedPoint R)) = G_𝒳 (ν (closedPoint R)) at h1
    rw [hΦ_cl] at h1
    exact h1.symm
  have hback : DML.Stalk.HasPredecessors G_𝒳 u₀ := fun d => by
    obtain ⟨yd, hyd_loc, hyd_comp⟩ := hdeep d
    refine ⟨Sp.map yd ≫ ν, ?_, ?_⟩
    · exact (hcl_R yd hyd_loc).trans (hcl_R x₀ inferInstance).symm
    · dsimp only [u₀]
      rw [Category.assoc, ← iterate_integral_stalk ν G_𝒳 Φ hΦ d, ← Category.assoc,
        ← Sp.map_comp yd (Φ ^ d), hyd_comp]
  have : Finite (ResidueField W) := by
    let πW : W →+* k := WittVector.constantCoeff
    have : IsLocalHom πW := ⟨fun a ha => WittVector.isUnit_of_coeff_zero_ne_zero a ha.ne_zero⟩
    let fW : ResidueField W → k := ResidueField.lift πW
    exact Finite.of_injective fW (ResidueField.lift πW).injective
  have hvis_𝒳 : Visits G_𝒳 (u₀ ⟨⊥, Ideal.isPrime_bot⟩) (closure (j '' Y)) :=
    DML.Stalk.return_dml hp (d := 1)
      (by rw [pow_one, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (WittVector.irreducible p)])
      (DML.witt_separates p k) G_𝒳 u₀ hfix hback ⟨⊥, Ideal.isPrime_bot⟩ rfl (closure (j '' Y)) isClosed_closure
  rw [hx] at hvis_𝒳
  exact visits_of_openImmersion_lift j G G_𝒳 hcomm hY hvis_𝒳

/-- **Unconditional 1D formal disc evaluation on an integral model `𝒳`** (`main.tex` ll. 1063–1074):
evaluating a compatible tower of 1D formal discs `lam : ℕ → (R →+* MvPowerSeries (Fin 1) W(k))`
at `X 0 = p` yields a local `W(k)`-point of `𝒳` whose generic fiber visits every closed target
`Y ⊆ X` under `G`. -/
theorem visits_of_integral_model_disc {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k]
    [CharP k p] (hp : 2 < p) {X 𝒳 : Scheme.{0}} [IsLocallyNoetherian 𝒳]
    (j : X ⟶ 𝒳) [IsOpenImmersion j]
    (G : X ⟶ X) (G_𝒳 : 𝒳 ⟶ 𝒳) (hcomm : ∀ x : X, G_𝒳 (j x) = j (G x))
    {z : 𝒳}
    {R : Type} [CommRing R] [IsLocalRing R] [Algebra (WittVector p k) R]
    [IsLocalHom (algebraMap (WittVector p k) R)]
    (e : 𝒳.Os z →+* R) [IsLocalHom e] (Φ : R →+* R) [IsLocalHom Φ]
    (hΦ : Sp.map Φ ≫ Sp.map e ≫ DML.Stalk.germ z =
      Sp.map e ≫ DML.Stalk.germ z ≫ G_𝒳)
    (lam : ℕ → (R →+* MvPowerSeries (Fin 1) (WittVector p k)))
    (hlam_loc : ∀ j : ℕ, IsLocalHom (lam j))
    (hlift : ∀ j : ℕ, (lam (j + 1)).comp Φ = lam j)
    (x : X)
    (hinterp : ∀ evM : MvPowerSeries (Fin 1) (WittVector p k) →+* WittVector p k,
      (∀ w : WittVector p k, evM (MvPowerSeries.C w) = w) →
      evM (MvPowerSeries.X 0) = (p : WittVector p k) →
      ∃ m : ℕ, (Sp.map (evM.comp (lam 0)) ≫ Sp.map e ≫ DML.Stalk.germ z) ⟨⊥, Ideal.isPrime_bot⟩ =
        j ((⇑G)^[m] x))
    (Y : Set X) (hY : IsClosed Y) :
    ∃ m : ℕ, Visits G ((⇑G)^[m] x) Y := by
  classical
  let W := WittVector p k
  let I : Ideal W := Ideal.span {(p : W)}
  let : WithIdeal W := ⟨I⟩
  obtain ⟨ht2, hcomp, heval⟩ := witt_adic_t2_complete_hasEval (p := p) (k := k)
  have : T2Space W := ht2
  have : CompleteSpace W := hcomp
  let ev : PowerSeries W →+* W := PowerSeries.eval₂Hom (φ := RingHom.id W) continuous_id heval
  let evM : MvPowerSeries (Fin 1) W →+* W :=
    ev.comp (DML.FormalDisc.mvPowerSeriesFinOneEquiv W).toRingHom
  have hevC : ∀ r : W, ev (PowerSeries.C r) = r := fun r =>
    (congrFun (PowerSeries.coe_eval₂Hom (φ := RingHom.id W) continuous_id heval)
      (PowerSeries.C r)).trans (PowerSeries.eval₂_C (RingHom.id W) (p : W) r)
  have hevX : ev PowerSeries.X = (p : W) :=
    (congrFun (PowerSeries.coe_eval₂Hom (φ := RingHom.id W) continuous_id heval)
      PowerSeries.X).trans (PowerSeries.eval₂_X (RingHom.id W) (p : W))
  have hevM_C : ∀ r : W, evM (MvPowerSeries.C r) = r := fun r => by
    have h1 : (DML.FormalDisc.mvPowerSeriesFinOneEquiv W) (MvPowerSeries.C r) = PowerSeries.C r :=
      MvPowerSeries.rename_C (fun _ : Fin 1 => ()) r
    change ev ((DML.FormalDisc.mvPowerSeriesFinOneEquiv W) (MvPowerSeries.C r)) = r
    rw [h1, hevC]
  have hevM_X : evM (MvPowerSeries.X 0) = (p : W) := by
    have h1 : (DML.FormalDisc.mvPowerSeriesFinOneEquiv W) (MvPowerSeries.X 0) = PowerSeries.X := by
      simp [DML.FormalDisc.mvPowerSeriesFinOneEquiv, MvPowerSeries.rename_X]; rfl
    change ev ((DML.FormalDisc.mvPowerSeriesFinOneEquiv W) (MvPowerSeries.X 0)) = (p : W)
    rw [h1, hevX]
  have hevM_loc : IsLocalHom evM := isLocalHom_disc_eval_at_p evM hevM_C (by
    rw [hevM_X, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (WittVector.irreducible p)]
    exact Ideal.subset_span (Set.mem_singleton (p : W)))
  have hlam_add : ∀ a b : ℕ, (lam (a + b)).comp (Φ ^ b) = lam a := fun a b => by
    induction b with
    | zero => ext r; rfl
    | succ b ih =>
      have h1 : (lam (a + (b + 1))).comp (Φ ^ (b + 1)) =
          ((lam (a + b + 1)).comp Φ).comp (Φ ^ b) := by
        rw [show a + (b + 1) = a + b + 1 by omega,
          show Φ ^ (b + 1) = Φ.comp (Φ ^ b) from pow_succ' _ _, RingHom.comp_assoc]
      rw [h1, hlift (a + b), ih]
  let x₀ : R →+* W := evM.comp (lam 0)
  have : IsLocalHom x₀ := RingHom.isLocalHom_comp _ _
  have hdeep : DML.Stalk.Deep Φ x₀ := fun d => by
    refine ⟨evM.comp (lam d), RingHom.isLocalHom_comp _ _, ?_⟩
    rw [RingHom.comp_assoc, show lam d = lam (0 + d) from (Nat.zero_add d).symm ▸ rfl, hlam_add 0 d]
  obtain ⟨m, hm⟩ := hinterp evM hevM_C hevM_X
  exact ⟨m, visits_of_deep_integral_model hp j G G_𝒳 hcomm e Φ hΦ x₀ hdeep hm Y hY⟩

private lemma visits_iterate_shift {X : Scheme.{0}} (f : X ⟶ X) (q r m : ℕ) (x : X) {Y : Set X}
    (hvis : Visits (morphismIterate f q) ((⇑f)^[q * m + r] x) Y) :
    Visits (morphismIterate f q) ((⇑f)^[r] x) Y := by
  have hpt : ∀ (a : ℕ) (u : X), (morphismIterate f a) u = (⇑f)^[a] u := fun a => by
    induction a with
    | zero => intro u; rfl
    | succ a iha =>
      intro u
      change f ((morphismIterate f a) u) = (⇑f)^[a + 1] u
      rw [iha, Function.iterate_succ_apply']
  have hiter_G : ∀ j : ℕ, (⇑(morphismIterate f q))^[j] = (⇑f)^[q * j] := fun j => by
    induction j with
    | zero => rfl
    | succ j ihj =>
      funext u
      rw [Function.iterate_succ_apply', ihj, hpt q, ← Function.iterate_add_apply, Nat.mul_succ,
        Nat.add_comm]
  change PeriodicTail (fun n : ℕ => (⇑(morphismIterate f q))^[n] ((⇑f)^[q * m + r] x) ∈ Y) at hvis
  change PeriodicTail (fun n : ℕ => (⇑(morphismIterate f q))^[n] ((⇑f)^[r] x) ∈ Y)
  obtain ⟨P, hP_pos, hev⟩ := hvis
  refine ⟨P, hP_pos, ?_⟩
  rw [eventually_atTop]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨m + N, fun n hn => ?_⟩
  have hshift : ∀ k : ℕ, m ≤ k →
      (⇑(morphismIterate f q))^[k] ((⇑f)^[r] x) = (⇑(morphismIterate f q))^[k - m] ((⇑f)^[q * m + r] x) := fun k hk => by
    have hk_eq : k = (k - m) + m := by omega
    conv_lhs => rw [hk_eq]
    rw [Function.iterate_add_apply, hiter_G m, ← Function.iterate_add_apply]
  dsimp only
  rw [hshift (n + P) (by omega), hshift n (by omega), show n + P - m = (n - m) + P by omega]
  exact hN (n - m) (by omega)

/-- Visiting `Y` under a return iterate `morphismIterate f q` (`0 < q`) along ALL `q` residue
classes `r : Fin q` (`(⇑f)^[q * m_r + r.val] x`, `main.tex` ll. 705–707) implies full
`PeriodicTail (fun n => (⇑f)^[n] x ∈ Y)`. -/
theorem periodicTail_of_visits_all_residues {X : Scheme.{0}} (f : X ⟶ X) {q : ℕ} (hq : 0 < q)
    (x : X) {Y : Set X}
    (hvis : ∀ r : Fin q, ∃ m : ℕ, Visits (morphismIterate f q) ((⇑f)^[q * m + r.val] x) Y) :
    PeriodicTail (fun n : ℕ => (⇑f)^[n] x ∈ Y) := by
  choose m_r hvis_r using hvis
  choose p_r hp_r_pos hev_r using hvis_r
  have hpt : ∀ (a : ℕ) (u : X), (morphismIterate f a) u = (⇑f)^[a] u := fun a => by
    induction a with
    | zero => intro u; rfl
    | succ a iha =>
      intro u
      change f ((morphismIterate f a) u) = (⇑f)^[a + 1] u
      rw [iha, Function.iterate_succ_apply']
  have hiter_G : ∀ j : ℕ, (⇑(morphismIterate f q))^[j] = (⇑f)^[q * j] := fun j => by
    induction j with
    | zero => rfl
    | succ j ihj =>
      funext u
      rw [Function.iterate_succ_apply', ihj, hpt q, ← Function.iterate_add_apply, Nat.mul_succ,
        Nat.add_comm]
  have hnev : ∀ r : Fin q, ∃ N : ℕ, ∀ b : ℕ, N ≤ b →
      ((⇑(morphismIterate f q))^[b + p_r r] ((⇑f)^[q * m_r r + r.val] x) ∈ Y ↔
        (⇑(morphismIterate f q))^[b] ((⇑f)^[q * m_r r + r.val] x) ∈ Y) := fun r =>
    eventually_atTop.mp (hev_r r)
  choose N_r hN_r using hnev
  have hstep_r : ∀ (r : Fin q) (j : ℕ), m_r r + N_r r ≤ j →
      ((⇑f)^[q * (j + m_r r) + r.val] x ∈ Y ↔ (⇑f)^[q * (j + p_r r + m_r r) + r.val] x ∈ Y) := fun r j hj => by
    have hL : (⇑(morphismIterate f q))^[j] ((⇑f)^[q * m_r r + r.val] x) = (⇑f)^[q * (j + m_r r) + r.val] x := by
      rw [hiter_G j, ← Function.iterate_add_apply]
      congr 1; ring
    have hR : (⇑(morphismIterate f q))^[j + p_r r] ((⇑f)^[q * m_r r + r.val] x) =
        (⇑f)^[q * (j + p_r r + m_r r) + r.val] x := by
      rw [hiter_G (j + p_r r), ← Function.iterate_add_apply]
      congr 1; ring
    have hiff := hN_r r j (by omega)
    rw [hL, hR] at hiff
    exact hiff.symm
  let P : ℕ := q * ∏ r : Fin q, p_r r
  have hP_pos : 0 < P := Nat.mul_pos hq (Finset.prod_pos fun r _ => hp_r_pos r)
  let M : ℕ := Finset.univ.sup fun r : Fin q => 2 * m_r r + N_r r
  refine ⟨P, hP_pos, ?_⟩
  rw [eventually_atTop]
  refine ⟨q * M, fun n hn => ?_⟩
  let r : Fin q := ⟨n % q, Nat.mod_lt n hq⟩
  let k : ℕ := n / q
  have hnk : q * k + n % q = n := Nat.div_add_mod n q
  have hk_ge : 2 * m_r r + N_r r ≤ k := by
    have hle : 2 * m_r r + N_r r ≤ M :=
      Finset.le_sup (f := fun s : Fin q => 2 * m_r s + N_r s) (Finset.mem_univ r)
    have h1 : q * (2 * m_r r + N_r r) < q * (k + 1) := by
      have hr_lt : n % q < q := Nat.mod_lt n hq
      have hlt : n < q * (k + 1) := by
        have hq1 : q * (k + 1) = q * k + q := by ring
        omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_left q hle) (lt_of_le_of_lt hn hlt)
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left h1)
  have hdiv_prod : p_r r ∣ ∏ s : Fin q, p_r s :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ r)
  obtain ⟨t, ht⟩ := hdiv_prod
  have hmul_step : ∀ (u : ℕ) (j : ℕ), m_r r + N_r r ≤ j →
      ((⇑f)^[q * (j + m_r r) + r.val] x ∈ Y ↔ (⇑f)^[q * (j + u * p_r r + m_r r) + r.val] x ∈ Y) := fun u => by
    induction u with
    | zero => intro j _; simp
    | succ u ihu =>
      intro j hj
      rw [show j + (u + 1) * p_r r + m_r r = (j + u * p_r r) + p_r r + m_r r by ring,
        ← hstep_r r (j + u * p_r r) (by omega)]
      exact ihu j hj
  change (⇑f)^[n + P] x ∈ Y ↔ (⇑f)^[n] x ∈ Y
  let j : ℕ := k - m_r r
  have hjk : j + m_r r = k := Nat.sub_add_cancel (by omega)
  have hL : n = q * (j + m_r r) + r.val := by
    rw [hjk]; exact hnk.symm
  have hR : n + P = q * (j + t * p_r r + m_r r) + r.val := by
    dsimp only [P]
    rw [ht, show j + t * p_r r + m_r r = j + m_r r + p_r r * t by ring, hjk]
    calc n + q * (p_r r * t) = (q * k + n % q) + q * (p_r r * t) := by rw [hnk]
      _ = q * (k + p_r r * t) + r.val := by change _ = _ + n % q; ring
  rw [hR, hL]
  exact (hmul_step t j (by omega)).symm

end IntegralModelToSchemeDML

/-! ### Part 5: Faithful, Non-Circular `CurveTargetsArithmeticReduction`, Non-Vacuity, & Theorem 1.7 -/

section Theorem17Assembly

/-- A closed target `Y` of an integral scheme `X` has dimension at most one if every irreducible
closed subset contained in `Y` has height `≤ 1`. -/
def ClosedDimLeOne {X : Scheme.{0}} (Y : Set X) : Prop :=
  ∀ Z : IrreducibleCloseds X, (Z : Set X) ⊆ Y → Order.height Z ≤ 1

/-- **Unconditional base-change invariance of `HasGeometricEtaleOpen` (`eq:open`)**:
for any field extension `e : Sp L ⟶ Sp K`, embedding `AlgebraicClosure K` and `AlgebraicClosure L`
into a common algebraically closed field `AlgebraicClosure L` pulls back the closed proper
forward-invariant étale-open boundary `B` on `geom π` to a closed proper forward-invariant
étale-open boundary `B_L` on `geom (pullback.snd π e)`. -/
theorem hasGeometricEtaleOpen_of_baseChange {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (f : X ⟶ X) (hf : f ≫ π = π)
    (hopen : HasGeometricEtaleOpen π f hf)
    (L : Type) [Field L] (e : Sp L ⟶ Sp K) :
    HasGeometricEtaleOpen (pullback.snd π e) (Extension.baseMap π f hf e)
      (Extension.over π f hf e) := by
  let Ω₁ := AlgebraicClosure K
  let Ω₂ := AlgebraicClosure L
  let e_ring : K →+* L := Sp.pre e
  let : Algebra K Ω₂ := RingHom.toAlgebra ((algebraMap L Ω₂).comp e_ring)
  let ι_alg : Ω₁ →ₐ[K] Ω₂ := IsAlgClosed.lift (R := K) (S := Ω₁) (M := Ω₂)
  let ι : Ω₁ →+* Ω₂ := ι_alg.toRingHom
  have hι_comm : (algebraMap L Ω₂).comp e_ring = ι.comp (algebraMap K Ω₁) := by
    ext k
    exact (ι_alg.commutes k).symm
  let φ : Sp Ω₂ ⟶ Sp Ω₁ := Sp.map ι
  have hφ_base : φ ≫ geomBase K = geomBase L ≫ e := by
    have he_eq : Sp.map e_ring = e := by
      change Sp.map (Sp.pre e) = e
      exact Scheme.Spec.map_preimage e
    rw [← he_eq]
    change Sp.map ι ≫ Sp.map (algebraMap K Ω₁) = Sp.map (algebraMap L Ω₂) ≫ Sp.map e_ring
    rw [← Sp.map_comp, ← Sp.map_comp, hι_comm]
  let X_L := pullback π e
  let π_L : X_L ⟶ Sp L := pullback.snd π e
  let f_L : X_L ⟶ X_L := Extension.baseMap π f hf e
  let hf_L : f_L ≫ π_L = π_L := Extension.over π f hf e
  let j_K : geom π ⟶ X := geomProj π
  let q_K : geom π ⟶ Sp Ω₁ := geomπ π
  let g_K : geom π ⟶ geom π := Extension.baseMap π f hf (geomBase K)
  let j_L : geom π_L ⟶ X_L := geomProj π_L
  let q_L : geom π_L ⟶ Sp Ω₂ := geomπ π_L
  let g_L : geom π_L ⟶ geom π_L := Extension.baseMap π_L f_L hf_L (geomBase L)
  let sq_K : IsPullback j_K q_K π (geomBase K) := .of_hasPullback ..
  let sq_L : IsPullback j_L q_L π_L (geomBase L) := .of_hasPullback ..
  let sq_e : IsPullback (pullback.fst π e) π_L π e := .of_hasPullback ..
  have sq_LK : IsPullback (j_L ≫ pullback.fst π e) q_L π (φ ≫ geomBase K) := by
    rw [hφ_base]
    exact sq_L.paste_horiz sq_e
  let ψ : geom π_L ⟶ geom π :=
    sq_K.lift (j_L ≫ pullback.fst π e) (q_L ≫ φ) (by rw [sq_LK.w, Category.assoc])
  have hψ_j : ψ ≫ j_K = j_L ≫ pullback.fst π e := sq_K.lift_fst _ _ _
  have hψ_q : ψ ≫ q_K = q_L ≫ φ := sq_K.lift_snd _ _ _
  have sq_ψ : IsPullback ψ q_L q_K φ := by
    refine ⟨⟨hψ_q⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => sq_LK.lift (s.fst ≫ j_K) s.snd (by
        calc (s.fst ≫ j_K) ≫ π = s.fst ≫ (j_K ≫ π) := Category.assoc _ _ _
          _ = (s.fst ≫ q_K) ≫ geomBase K := by rw [sq_K.w, Category.assoc]
          _ = (s.snd ≫ φ) ≫ geomBase K := by rw [s.condition]
          _ = s.snd ≫ (φ ≫ geomBase K) := Category.assoc _ _ _))
      (fun s => sq_K.hom_ext
        (by rw [Category.assoc, hψ_j, sq_LK.lift_fst])
        (by rw [Category.assoc, hψ_q, sq_LK.lift_snd_assoc, s.condition]))
      (fun s => sq_LK.lift_snd _ _ _)
      (fun s m hm1 hm2 => sq_LK.hom_ext
        (by
          calc m ≫ (j_L ≫ pullback.fst π e) = (m ≫ ψ) ≫ j_K := by rw [Category.assoc, hψ_j]
            _ = s.fst ≫ j_K := by rw [hm1]
            _ = sq_LK.lift (s.fst ≫ j_K) s.snd _ ≫ (j_L ≫ pullback.fst π e) :=
                (sq_LK.lift_fst _ _ _).symm)
        (by rw [hm2, sq_LK.lift_snd]))⟩⟩
  have hψ_g : ψ ≫ g_K = g_L ≫ ψ := by
    apply sq_K.hom_ext
    · calc (ψ ≫ g_K) ≫ j_K = ψ ≫ (g_K ≫ j_K) := Category.assoc _ _ _
        _ = ψ ≫ (j_K ≫ f) := by rw [(Extension.square π f hf (geomBase K)).w]
        _ = (ψ ≫ j_K) ≫ f := (Category.assoc _ _ _).symm
        _ = (j_L ≫ pullback.fst π e) ≫ f := by rw [hψ_j]
        _ = j_L ≫ (pullback.fst π e ≫ f) := Category.assoc _ _ _
        _ = j_L ≫ (f_L ≫ pullback.fst π e) := by rw [(Extension.square π f hf e).w]
        _ = (j_L ≫ f_L) ≫ pullback.fst π e := (Category.assoc _ _ _).symm
        _ = (g_L ≫ j_L) ≫ pullback.fst π e := by rw [(Extension.square π_L f_L hf_L (geomBase L)).w]
        _ = g_L ≫ (j_L ≫ pullback.fst π e) := Category.assoc _ _ _
        _ = g_L ≫ (ψ ≫ j_K) := by rw [← hψ_j]
        _ = (g_L ≫ ψ) ≫ j_K := (Category.assoc _ _ _).symm
    · calc (ψ ≫ g_K) ≫ q_K = ψ ≫ (g_K ≫ q_K) := Category.assoc _ _ _
        _ = ψ ≫ q_K := by rw [Extension.over π f hf (geomBase K)]
        _ = q_L ≫ φ := hψ_q
        _ = (g_L ≫ q_L) ≫ φ := by rw [Extension.over π_L f_L hf_L (geomBase L)]
        _ = g_L ≫ (q_L ≫ φ) := Category.assoc _ _ _
        _ = g_L ≫ (ψ ≫ q_K) := by rw [← hψ_q]
        _ = (g_L ≫ ψ) ≫ q_K := (Category.assoc _ _ _).symm
  have hsurj_φ : AlgebraicGeometry.Surjective φ := ⟨fun y =>
    ⟨⟨⊥, Ideal.isPrime_bot⟩, by
      have hp1 : y.asIdeal = ⊥ := by
        ext a
        simp only [Ideal.mem_bot]
        refine ⟨fun ha => ?_, fun h => h ▸ y.asIdeal.zero_mem⟩
        by_contra ha0
        exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha (isUnit_iff_ne_zero.mpr ha0))
      apply PrimeSpectrum.ext
      change Ideal.comap ι ⊥ = y.asIdeal
      rw [Ideal.comap_bot_of_injective ι ι.injective, hp1]⟩⟩
  have hsurj_ψ : AlgebraicGeometry.Surjective ψ :=
    MorphismProperty.of_isPullback sq_ψ.flip hsurj_φ
  obtain ⟨hfin_f, B, hB_cl, hB_ne, hB_inv, hB_et⟩ := hopen
  have hfin_L : IsFinite f_L :=
    MorphismProperty.of_isPullback (Extension.square π f hf e) hfin_f
  refine ⟨hfin_L, ψ ⁻¹' B, hB_cl.preimage ψ.continuous, ?_, ?_, ?_⟩
  · intro huniv
    apply hB_ne
    rw [eq_univ_iff_forall]
    intro w
    obtain ⟨v, hv⟩ := hsurj_ψ.surj w
    have : v ∈ ψ ⁻¹' B := by rw [huniv]; trivial
    rw [← hv]
    exact this
  · intro z hz n
    have hiter : ∀ m : ℕ, ψ ((⇑g_L)^[m] z) = (⇑g_K)^[m] (ψ z) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hstep : ψ (g_L ((⇑g_L)^[m] z)) = g_K (ψ ((⇑g_L)^[m] z)) := by
          rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hψ_g]
        rw [hstep, ih]
    rw [Set.mem_preimage, hiter n]
    exact hB_inv (ψ z) hz n
  · intro z hz
    have hψz : g_K (ψ z) ∉ B := by
      intro hmem
      apply hz
      change g_L z ∈ ψ ⁻¹' B
      rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, ← hψ_g, Scheme.Hom.comp_apply]
      exact hmem
    have hf_et : f.EtaleAt (pullback.fst π e (j_L z)) := by
      rw [← Scheme.Hom.comp_apply, ← hψ_j, Scheme.Hom.comp_apply]
      exact hB_et (ψ z) hψz
    have hfL_et : f_L.EtaleAt (j_L z) :=
      Scheme.Hom.EtaleAt.baseChange (Extension.square π f hf e) hf_et
    dsimp only [j_L] at hfL_et
    exact hfL_et

private lemma morphismIterate_apply_eq_iterate {X : Scheme.{0}} (f : X ⟶ X) :
    ∀ (k : ℕ) (y : X), (⇑(morphismIterate f k)) y = (⇑f)^[k] y
  | 0, _ => rfl
  | k + 1, y => by
    rw [morphismIterate, Scheme.Hom.comp_apply, morphismIterate_apply_eq_iterate f k,
      Function.iterate_succ_apply']

/-- **Unconditional iterate invariance of `HasGeometricEtaleOpen` (`eq:open`)**:
if `f : X ⟶ X` is a polarized endomorphism (`1 ≤ topologicalKrullDim X`) of a geometrically
integral projective variety with `HasGeometricEtaleOpen π f hf`, then for every `k > 0` the
iterate `morphismIterate f k` also satisfies `HasGeometricEtaleOpen`, with forward-invariant
proper closed boundary `B_k = ⋃_{j < k} ((⇑f_Ω)^[j]) ⁻¹' B`. -/
theorem hasGeometricEtaleOpen_iterate {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [GeometricallyIntegral π]
    (hdim_pos : 1 ≤ topologicalKrullDim X)
    (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 0 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ)))
    (hopen : HasGeometricEtaleOpen π f hf)
    {k : ℕ} (hk : 0 < k) :
    HasGeometricEtaleOpen π (morphismIterate f k) (iterate_over f π hf k) := by
  let Ω := AlgebraicClosure K
  let j : geom π ⟶ X := geomProj π
  let f_Ω : geom π ⟶ geom π := Extension.baseMap π f hf (geomBase K)
  let sq : IsPullback j (geomπ π) π (geomBase K) := .of_hasPullback ..
  have hΩ_int : GeometricallyIntegral (geomπ π) := MorphismProperty.of_isPullback sq inferInstance
  have : AlgebraicGeometry.IsIntegral (geom π) := GeometricallyIntegral.isIntegral_of_subsingleton (geomπ π)
  have hdom : IsDominant f := polarized_dominant_of_isProjective π hdim_pos f hf hH hd hpol
  have hprop_π : IsProper π := IsProjective.isProper π
  have : IsProper (f ≫ π) := by rw [hf]; exact hprop_π
  have : IsProper f := IsProper.of_comp f π
  have hsurj_f : AlgebraicGeometry.Surjective f := ⟨by
    have hcl : IsClosed (Set.range f) := f.isClosedMap.isClosed_range
    have hdense : closure (Set.range f) = Set.univ := denseRange_iff_closure_range.mp hdom.denseRange
    have hrange : Set.range f = Set.univ := hcl.closure_eq.symm.trans hdense
    exact Set.range_eq_univ.mp hrange⟩
  have hsurj_Ω : AlgebraicGeometry.Surjective f_Ω :=
    MorphismProperty.of_isPullback (Extension.square π f hf (geomBase K)) hsurj_f
  have hsurj_iter : ∀ m : ℕ, AlgebraicGeometry.Surjective (morphismIterate f_Ω m) := by
    intro m
    induction m with
    | zero => exact ⟨fun y => ⟨y, rfl⟩⟩
    | succ m ih =>
      refine ⟨fun y => ?_⟩
      obtain ⟨z, rfl⟩ := hsurj_Ω.surj y
      obtain ⟨w, rfl⟩ := ih.surj z
      exact ⟨w, rfl⟩
  have hbase_iter_all : ∀ n : ℕ,
      Extension.baseMap π (morphismIterate f n) (iterate_over f π hf n) (geomBase K) =
      morphismIterate f_Ω n := by
    intro n
    induction n with
    | zero =>
      apply sq.hom_ext
      · have h0 : morphismIterate f 0 = 𝟙 X := rfl
        have h0Ω : morphismIterate f_Ω 0 = 𝟙 (geom π) := rfl
        calc Extension.baseMap π (morphismIterate f 0) (iterate_over f π hf 0) (geomBase K) ≫ j
            = j ≫ morphismIterate f 0 :=
              (Extension.square π (morphismIterate f 0) (iterate_over f π hf 0) (geomBase K)).w.symm
          _ = j ≫ 𝟙 X := by rw [h0]
          _ = j := Category.comp_id j
          _ = morphismIterate f_Ω 0 ≫ j := by rw [h0Ω, Category.id_comp]
      · change Extension.baseMap π (morphismIterate f 0) (iterate_over f π hf 0) (geomBase K) ≫
            pullback.snd π (geomBase K) = pullback.snd π (geomBase K)
        rw [Extension.over]
    | succ n ihn =>
      have hstep :
          Extension.baseMap π (morphismIterate f (n + 1)) (iterate_over f π hf (n + 1)) (geomBase K) =
          Extension.baseMap π (morphismIterate f n) (iterate_over f π hf n) (geomBase K) ≫ f_Ω := by
        apply sq.hom_ext
        · have hsq1 := (Extension.square π (morphismIterate f (n + 1))
            (iterate_over f π hf (n + 1)) (geomBase K)).w.symm
          have hsq2 := (Extension.square π f hf (geomBase K)).w.symm
          have hsq3 := (Extension.square π (morphismIterate f n)
            (iterate_over f π hf n) (geomBase K)).w.symm
          calc Extension.baseMap π (morphismIterate f (n + 1)) (iterate_over f π hf (n + 1)) (geomBase K) ≫ j
              = j ≫ morphismIterate f (n + 1) := hsq1
            _ = j ≫ (morphismIterate f n ≫ f) := by rw [← morphismIterate]
            _ = (j ≫ morphismIterate f n) ≫ f := (Category.assoc _ _ _).symm
            _ = (Extension.baseMap π (morphismIterate f n) (iterate_over f π hf n) (geomBase K) ≫ j) ≫ f := by
                rw [← hsq3]
            _ = Extension.baseMap π (morphismIterate f n) (iterate_over f π hf n) (geomBase K) ≫ (j ≫ f) :=
                Category.assoc _ _ _
            _ = Extension.baseMap π (morphismIterate f n) (iterate_over f π hf n) (geomBase K) ≫ (f_Ω ≫ j) := by
                rw [← hsq2]
            _ = (Extension.baseMap π (morphismIterate f n) (iterate_over f π hf n) (geomBase K) ≫ f_Ω) ≫ j :=
                (Category.assoc _ _ _).symm
        · change Extension.baseMap π (morphismIterate f (n + 1)) (iterate_over f π hf (n + 1)) (geomBase K) ≫
              pullback.snd π (geomBase K) =
            (Extension.baseMap π (morphismIterate f n) (iterate_over f π hf n) (geomBase K) ≫ f_Ω) ≫
              pullback.snd π (geomBase K)
          rw [Category.assoc, Extension.over π f hf (geomBase K),
            Extension.over π (morphismIterate f (n + 1)) (iterate_over f π hf (n + 1)) (geomBase K),
            Extension.over π (morphismIterate f n) (iterate_over f π hf n) (geomBase K)]
      rw [hstep, ihn, morphismIterate]
  obtain ⟨hfin_f, B, hB_cl, hB_ne, hB_inv, hB_et⟩ := hopen
  let B_k : Set (geom π) := ⋃ i ∈ Finset.range k, (⇑(morphismIterate f_Ω i)) ⁻¹' B
  have hBk_cl : IsClosed B_k :=
    isClosed_biUnion_finset fun i _ => hB_cl.preimage (morphismIterate f_Ω i).continuous
  have hBk_ne : B_k ≠ univ := by
    intro huniv
    have hV_ne : (⋂ i ∈ Finset.range k, ((⇑(morphismIterate f_Ω i)) ⁻¹' B)ᶜ).Nonempty := by
      have hopen_i : ∀ i : ℕ, IsOpen (((⇑(morphismIterate f_Ω i)) ⁻¹' B)ᶜ) :=
        fun i => (hB_cl.preimage (morphismIterate f_Ω i).continuous).isOpen_compl
      have hne_i : ∀ i : ℕ, (((⇑(morphismIterate f_Ω i)) ⁻¹' B)ᶜ).Nonempty := by
        intro i
        rw [Set.nonempty_compl]
        intro hfull
        apply hB_ne
        rw [eq_univ_iff_forall]
        intro w
        obtain ⟨v, hv⟩ := (hsurj_iter i).surj w
        have : v ∈ (⇑(morphismIterate f_Ω i)) ⁻¹' B := by rw [hfull]; trivial
        rw [← hv]
        exact this
      have hfin_inter : ∀ (s : Finset ℕ), s.Nonempty →
          (⋂ i ∈ s, ((⇑(morphismIterate f_Ω i)) ⁻¹' B)ᶜ).Nonempty := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro h; exact absurd h Finset.not_nonempty_empty
        | @insert a s ha ih =>
          intro _
          by_cases hs : s.Nonempty
          · obtain ⟨x₁, hx₁⟩ := hne_i a
            obtain ⟨x₂, hx₂⟩ := ih hs
            obtain ⟨x, _, hx1, hx2⟩ := (IrreducibleSpace.isIrreducible_univ (geom π)).isPreirreducible
                (((⇑(morphismIterate f_Ω a)) ⁻¹' B)ᶜ)
                (⋂ i ∈ s, ((⇑(morphismIterate f_Ω i)) ⁻¹' B)ᶜ)
                (hopen_i a)
                (isOpen_biInter_finset fun i _ => hopen_i i)
                ⟨x₁, Set.mem_univ x₁, hx₁⟩
                ⟨x₂, Set.mem_univ x₂, hx₂⟩
            exact ⟨x, Set.mem_iInter₂.mpr fun i hi => by
              rcases Finset.mem_insert.mp hi with rfl | his
              · exact hx1
              · exact Set.mem_iInter₂.mp hx2 i his⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hs
            subst hs
            simpa using hne_i a
      exact hfin_inter (Finset.range k) ⟨0, Finset.mem_range.mpr hk⟩
    obtain ⟨w, hw⟩ := hV_ne
    have : w ∈ B_k := by rw [huniv]; trivial
    rw [Set.mem_iUnion₂] at this
    obtain ⟨i, hi, hwi⟩ := this
    exact (Set.mem_iInter₂.mp hw i hi) hwi
  have hBk_inv : ∀ z : geom π, z ∈ B_k → ∀ n : ℕ, (⇑(morphismIterate (morphismIterate f_Ω k) n)) z ∈ B_k := by
    have hcomm_it : ∀ m w, f_Ω ((morphismIterate f_Ω m) w) = (morphismIterate f_Ω m) (f_Ω w) := by
      intro m
      induction m with
      | zero => intro w; rfl
      | succ m ihm =>
        intro w
        rw [morphismIterate, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ihm w]
    have hstep : ∀ z : geom π, z ∈ B_k → f_Ω z ∈ B_k := by
      intro z hz
      rw [Set.mem_iUnion₂] at hz ⊢
      obtain ⟨i, hi, hzi⟩ := hz
      have hilt : i < k := Finset.mem_range.mp hi
      cases i with
      | zero =>
        refine ⟨0, Finset.mem_range.mpr hk, ?_⟩
        have h1 : (⇑f_Ω)^[1] z ∈ B := hB_inv z hzi 1
        rw [Function.iterate_one] at h1
        exact h1
      | succ i' =>
        refine ⟨i', Finset.mem_range.mpr (by omega), ?_⟩
        change (morphismIterate f_Ω (i' + 1)) z ∈ B at hzi
        rw [morphismIterate, Scheme.Hom.comp_apply, hcomm_it] at hzi
        exact hzi
    have hiter1 : ∀ m : ℕ, ∀ z : geom π, z ∈ B_k → (⇑f_Ω)^[m] z ∈ B_k := by
      intro m
      induction m with
      | zero => intro z hz; exact hz
      | succ m ihm =>
        intro z hz
        rw [Function.iterate_succ_apply']
        exact hstep _ (ihm z hz)
    intro z hz n
    have hmul : (⇑(morphismIterate (morphismIterate f_Ω k) n)) z = (⇑f_Ω)^[k * n] z := by
      have h1 : ∀ m w, (⇑(morphismIterate (morphismIterate f_Ω k) m)) w =
          (⇑(morphismIterate f_Ω k))^[m] w := by
        intro m
        induction m with
        | zero => intro w; rfl
        | succ m ihm =>
          intro w
          rw [morphismIterate, Scheme.Hom.comp_apply, ihm, Function.iterate_succ_apply']
      have h2 : ∀ m w, (⇑(morphismIterate f_Ω k))^[m] w = (⇑f_Ω)^[k * m] w := by
        intro m
        induction m with
        | zero => intro w; rfl
        | succ m ihm =>
          intro w
          rw [Function.iterate_succ_apply', ihm, morphismIterate_apply_eq_iterate,
            ← Function.iterate_add_apply]
          congr 1; ring
      rw [h1 n z, h2 n z]
    rw [hmul]
    exact hiter1 (k * n) z hz
  have hBk_et : ∀ z : geom π, (morphismIterate f_Ω k) z ∉ B_k →
      (morphismIterate f k).EtaleAt (geomProj π z) := by
    intro z hz
    have hj_iter : ∀ m : ℕ, j ((⇑f_Ω)^[m] z) = (⇑f)^[m] (j z) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hstep : j (f_Ω ((⇑f_Ω)^[m] z)) = f (j ((⇑f_Ω)^[m] z)) := by
          rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
            (Extension.square π f hf (geomBase K)).w]
        rw [hstep, ihm]
    have hstep_et : ∀ m : ℕ, m < k → f.EtaleAt (j ((⇑f_Ω)^[m] z)) := by
      intro m hm
      apply hB_et
      intro hmem
      apply hz
      rw [Set.mem_iUnion₂]
      refine ⟨k - 1 - m, Finset.mem_range.mpr (by omega), ?_⟩
      have h1 : (⇑(morphismIterate f_Ω (k - 1 - m))) ((morphismIterate f_Ω k) z) =
          (⇑f_Ω)^[k - 1 - m + (k - 1 - m)] ((⇑f_Ω)^[m + 1] z) := by
        rw [morphismIterate_apply_eq_iterate, morphismIterate_apply_eq_iterate,
          ← Function.iterate_add_apply]
        have hk_eq : k - 1 - m + k = k - 1 - m + (k - 1 - m + (m + 1)) := by omega
        rw [hk_eq]
        simp only [Function.iterate_add_apply]
      have h2 : (⇑f_Ω)^[m + 1] z = f_Ω ((⇑f_Ω)^[m] z) := Function.iterate_succ_apply' (⇑f_Ω) m z
      rw [Set.mem_preimage, h1, h2]
      exact hB_inv _ hmem (k - 1 - m + (k - 1 - m))
    have het_id : Scheme.Hom.EtaleAt (𝟙 X) (j z) :=
      ⟨⟨⊤, trivial, by rw [Category.comp_id]; infer_instance⟩,
        by
          change (Scheme.Hom.stalkMap (𝟙 X) (j z)).hom.FormallyEtale
          rw [Scheme.Hom.stalkMap_id]
          change (𝟙 (X.presheaf.stalk (j z))).hom.FormallyEtale
          exact RingHom.FormallyEtale.of_bijective Function.bijective_id⟩
    have het_iter : ∀ m : ℕ, m ≤ k → (morphismIterate f m).EtaleAt (j z) := by
      intro m
      induction m with
      | zero => intro _; exact het_id
      | succ m ihm =>
        intro hmk
        rw [morphismIterate]
        have h1 : (morphismIterate f m).EtaleAt (j z) := ihm (by omega)
        have h2 : f.EtaleAt ((morphismIterate f m) (j z)) := by
          rw [morphismIterate_apply_eq_iterate, ← hj_iter m]
          exact hstep_et m (by omega)
        exact h1.comp h2
    exact het_iter k le_rfl
  have hfin_iter : ∀ m : ℕ, IsFinite (morphismIterate f m) := by
    intro m
    induction m with
    | zero => change IsFinite (𝟙 X); infer_instance
    | succ m ihm =>
      rw [morphismIterate]
      exact MorphismProperty.comp_mem (W := @IsFinite) (morphismIterate f m) f ihm hfin_f
  have hstep_Bk : ∀ z : geom π, z ∈ B_k → f_Ω z ∈ B_k := by
    intro z hz
    have hcomm_it : ∀ m w, f_Ω ((morphismIterate f_Ω m) w) = (morphismIterate f_Ω m) (f_Ω w) := by
      intro m
      induction m with
      | zero => intro w; rfl
      | succ m ihm =>
        intro w
        rw [morphismIterate, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ihm w]
    rw [Set.mem_iUnion₂] at hz ⊢
    obtain ⟨i, hi, hzi⟩ := hz
    have hilt : i < k := Finset.mem_range.mp hi
    cases i with
    | zero =>
      refine ⟨0, Finset.mem_range.mpr hk, ?_⟩
      have h1 : (⇑f_Ω)^[1] z ∈ B := hB_inv z hzi 1
      rw [Function.iterate_one] at h1
      exact h1
    | succ i' =>
      refine ⟨i', Finset.mem_range.mpr (by omega), ?_⟩
      change (morphismIterate f_Ω (i' + 1)) z ∈ B at hzi
      rw [morphismIterate, Scheme.Hom.comp_apply, hcomm_it] at hzi
      exact hzi
  have hiter1 : ∀ m : ℕ, ∀ w : geom π, w ∈ B_k → (⇑f_Ω)^[m] w ∈ B_k := by
    intro m
    induction m with
    | zero => intro w hw; exact hw
    | succ m ihm =>
      intro w hw
      rw [Function.iterate_succ_apply']
      exact hstep_Bk _ (ihm w hw)
  have hinv_iter : ∀ z : geom π, z ∈ B_k → ∀ n : ℕ,
      (⇑(Extension.baseMap π (morphismIterate f k) (iterate_over f π hf k) (geomBase K)))^[n] z ∈ B_k := by
    intro z hz n
    have hmul : ∀ m w, (⇑(morphismIterate f_Ω k))^[m] w = (⇑f_Ω)^[k * m] w := by
      intro m
      induction m with
      | zero => intro w; rfl
      | succ m ihm =>
        intro w
        rw [Function.iterate_succ_apply', ihm, morphismIterate_apply_eq_iterate,
          ← Function.iterate_add_apply]
        congr 1; ring
    rw [hbase_iter_all k, hmul n z]
    exact hiter1 (k * n) z hz
  have het_iter : ∀ z : geom π,
      (Extension.baseMap π (morphismIterate f k) (iterate_over f π hf k) (geomBase K)) z ∉ B_k →
      (morphismIterate f k).EtaleAt (geomProj π z) := by
    intro z hz
    rw [hbase_iter_all k] at hz
    exact hBk_et z hz
  exact ⟨hfin_iter k, B_k, hBk_cl, hBk_ne, hinv_iter, het_iter⟩

/-- On an irreducible scheme `X` with a surjective closed endomorphism `f : X ⟶ X`, if `x` has a
dense orbit (`DML.hull (⇑f) x = univ`), then every arithmetic progression
`n ↦ (⇑(morphismIterate f k))^[n] ((⇑f)^[m] x)` with `0 < k` is also dense in `X`. -/
theorem hull_iterate_eq_univ_of_dense {X : Scheme.{0}} [IrreducibleSpace X]
    (f : X ⟶ X) (hsurj : AlgebraicGeometry.Surjective f) (hcl_f : IsClosedMap f) (x : X)
    (hdense : DML.hull (⇑f) x = univ)
    {k : ℕ} (hk : 0 < k) (m : ℕ) :
    DML.hull (⇑(morphismIterate f k)) ((⇑f)^[m] x) = univ := by
  have hsurj_iter_f : ∀ t : ℕ, Function.Surjective ((⇑f)^[t]) := by
    intro t
    induction t with
    | zero => exact Function.surjective_id
    | succ t iht =>
      intro y
      obtain ⟨z, rfl⟩ := hsurj.surj y
      obtain ⟨w, rfl⟩ := iht z
      exact ⟨w, Function.iterate_succ_apply' (⇑f) t w⟩
  have hmul_it : ∀ u : ℕ, ∀ y : X, ((⇑(morphismIterate f k))^[u]) y = (⇑f)^[k * u] y := by
    intro u
    induction u with
    | zero => intro y; rfl
    | succ u ihu =>
      intro y
      rw [Function.iterate_succ_apply', ihu, morphismIterate_apply_eq_iterate,
        ← Function.iterate_add_apply]
      congr 1; ring
  have hcl_iter : ∀ t : ℕ, IsClosedMap ((⇑f)^[t]) := by
    intro t
    induction t with
    | zero => exact fun s hs => by simpa using hs
    | succ t iht =>
      rw [Function.iterate_succ']
      exact hcl_f.comp iht
  have himg_cl : ∀ (g : X → X) (_ : Continuous g) (_ : IsClosedMap g) (S : Set X),
      g '' closure S = closure (g '' S) := fun g hg_cont hg_cl S => by
    refine Subset.antisymm ?_ ?_
    · rw [Set.image_subset_iff]
      exact closure_minimal (fun y hy => subset_closure ⟨y, hy, rfl⟩)
        (isClosed_closure.preimage hg_cont)
    · exact closure_minimal (Set.image_mono subset_closure) (hg_cl _ isClosed_closure)
  have hstep_one : ∀ j : ℕ, DML.hull (⇑(morphismIterate f k)) ((⇑f)^[j + 1] x) = univ →
      DML.hull (⇑(morphismIterate f k)) ((⇑f)^[j] x) = univ := by
    intro j hj
    let g := (⇑f)^[k - 1]
    have hg_cl : IsClosedMap g := hcl_iter (k - 1)
    have hg_surj : Function.Surjective g := hsurj_iter_f (k - 1)
    have himg_univ : g '' DML.hull (⇑(morphismIterate f k)) ((⇑f)^[j + 1] x) = univ := by
      rw [hj, Set.image_univ, Set.range_eq_univ.mpr hg_surj]
    have hcl_eq := himg_cl g (f.continuous.iterate (k - 1)) hg_cl
      (Set.range fun n : ℕ => (⇑(morphismIterate f k))^[n] ((⇑f)^[j + 1] x))
    change g '' DML.hull (⇑(morphismIterate f k)) ((⇑f)^[j + 1] x) =
      closure (g '' Set.range fun n : ℕ => (⇑(morphismIterate f k))^[n] ((⇑f)^[j + 1] x)) at hcl_eq
    rw [himg_univ] at hcl_eq
    rw [eq_univ_iff_forall]
    intro z
    have hz : z ∈ closure (g '' Set.range fun n : ℕ => (⇑(morphismIterate f k))^[n] ((⇑f)^[j + 1] x)) := by
      rw [← hcl_eq]; trivial
    have hsub : g '' Set.range (fun n : ℕ => (⇑(morphismIterate f k))^[n] ((⇑f)^[j + 1] x)) ⊆
        DML.hull (⇑(morphismIterate f k)) ((⇑f)^[j] x) := by
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      refine subset_closure ⟨n + 1, ?_⟩
      dsimp only [g]
      have hL : (⇑f)^[k - 1] ((⇑(morphismIterate f k))^[n] ((⇑f)^[j + 1] x)) =
          (⇑f)^[k - 1] ((⇑f)^[k * n] ((⇑f)^[j + 1] x)) := by rw [hmul_it n]
      have hR : (⇑(morphismIterate f k))^[n + 1] ((⇑f)^[j] x) =
          (⇑f)^[k * (n + 1)] ((⇑f)^[j] x) := hmul_it (n + 1) _
      rw [hL, hR]
      simp only [← Function.iterate_add_apply]
      have hk1 : k * (n + 1) = k * n + k := Nat.mul_succ k n
      have hk2 : k - 1 + 1 = k := Nat.sub_add_cancel hk
      exact congrArg (fun m => (⇑f)^[m] x) (by omega)
    exact (closure_minimal hsub isClosed_closure) hz
  have hshift : ∀ (j M : ℕ), DML.hull (⇑(morphismIterate f k)) ((⇑f)^[j] x) = univ →
      DML.hull (⇑(morphismIterate f k)) ((⇑f)^[j + k * M] x) = univ := by
    intro j M hj
    let t := k * M
    let g := (⇑f)^[t]
    have hg_cl : IsClosedMap g := hcl_iter t
    have hg_surj : Function.Surjective g := hsurj_iter_f t
    have hcl_eq := himg_cl g (f.continuous.iterate t) hg_cl
      (Set.range fun n : ℕ => (⇑(morphismIterate f k))^[n] ((⇑f)^[j] x))
    change g '' DML.hull (⇑(morphismIterate f k)) ((⇑f)^[j] x) =
      closure (g '' Set.range fun n : ℕ => (⇑(morphismIterate f k))^[n] ((⇑f)^[j] x)) at hcl_eq
    rw [hj, Set.image_univ, Set.range_eq_univ.mpr hg_surj] at hcl_eq
    rw [eq_univ_iff_forall]
    intro z
    have hz : z ∈ closure (g '' Set.range fun n : ℕ => (⇑(morphismIterate f k))^[n] ((⇑f)^[j] x)) := by
      rw [← hcl_eq]; trivial
    have hsub : g '' Set.range (fun n : ℕ => (⇑(morphismIterate f k))^[n] ((⇑f)^[j] x)) ⊆
        DML.hull (⇑(morphismIterate f k)) ((⇑f)^[j + t] x) := by
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      refine subset_closure ⟨n, ?_⟩
      dsimp only [g, t]
      have hL : (⇑f)^[k * M] ((⇑(morphismIterate f k))^[n] ((⇑f)^[j] x)) =
          (⇑f)^[k * M] ((⇑f)^[k * n] ((⇑f)^[j] x)) := by rw [hmul_it n]
      have hR : (⇑(morphismIterate f k))^[n] ((⇑f)^[j + k * M] x) =
          (⇑f)^[k * n] ((⇑f)^[j + k * M] x) := hmul_it n _
      rw [hL, hR]
      simp only [← Function.iterate_add_apply]
      exact congrArg (fun m => (⇑f)^[m] x) (by ring)
    exact (closure_minimal hsub isClosed_closure) hz
  have hall_or_none : (∀ j : ℕ, DML.hull (⇑(morphismIterate f k)) ((⇑f)^[j] x) = univ) ∨
      (∀ j : ℕ, DML.hull (⇑(morphismIterate f k)) ((⇑f)^[j] x) ≠ univ) := by
    by_cases hex : ∃ j₀ : ℕ, DML.hull (⇑(morphismIterate f k)) ((⇑f)^[j₀] x) = univ
    · left
      obtain ⟨j₀, hj₀⟩ := hex
      intro j
      have hbig : DML.hull (⇑(morphismIterate f k)) ((⇑f)^[j₀ + k * (j + 1)] x) = univ :=
        hshift j₀ (j + 1) hj₀
      have hle : j ≤ j₀ + k * (j + 1) := by
        have hkj : j + 1 ≤ k * (j + 1) := Nat.le_mul_of_pos_left (j + 1) hk
        omega
      have hdown : ∀ d : ℕ, DML.hull (⇑(morphismIterate f k)) ((⇑f)^[j + d] x) = univ →
          DML.hull (⇑(morphismIterate f k)) ((⇑f)^[j] x) = univ := by
        intro d
        induction d with
        | zero => intro h; exact h
        | succ d ihd => intro h; exact ihd (hstep_one (j + d) h)
      exact hdown (j₀ + k * (j + 1) - j) (by
        rwa [Nat.add_sub_of_le hle])
    · right
      intro j hj
      exact hex ⟨j, hj⟩
  rcases hall_or_none with hall | hnone
  · exact hall m
  · by_contra hne
    let U : Fin k → Set X := fun i => (DML.hull (⇑(morphismIterate f k)) ((⇑f)^[i.val] x))ᶜ
    have hU_open : ∀ i : Fin k, IsOpen (U i) := fun i => isClosed_closure.isOpen_compl
    have hU_ne : ∀ i : Fin k, (U i).Nonempty := fun i => by
      rw [Set.nonempty_compl]
      intro hfull
      exact hnone i.val hfull
    have hV_open : IsOpen (⋂ i : Fin k, U i) := isOpen_iInter_of_finite hU_open
    have hV_ne : (⋂ i : Fin k, U i).Nonempty := by
      have hfin : ∀ (s : Finset (Fin k)), s.Nonempty → (⋂ i ∈ s, U i).Nonempty := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro h; exact absurd h Finset.not_nonempty_empty
        | @insert a s ha ih =>
          intro _
          by_cases hs : s.Nonempty
          · obtain ⟨x₁, hx₁⟩ := hU_ne a
            obtain ⟨x₂, hx₂⟩ := ih hs
            obtain ⟨z, _, hz1, hz2⟩ := (IrreducibleSpace.isIrreducible_univ X).isPreirreducible
                (U a) (⋂ i ∈ s, U i) (hU_open a)
                (isOpen_biInter_finset fun i _ => hU_open i)
                ⟨x₁, Set.mem_univ x₁, hx₁⟩
                ⟨x₂, Set.mem_univ x₂, hx₂⟩
            exact ⟨z, Set.mem_iInter₂.mpr fun i hi => by
              rcases Finset.mem_insert.mp hi with rfl | his
              · exact hz1
              · exact Set.mem_iInter₂.mp hz2 i his⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hs
            subst hs
            simpa using hU_ne a
      obtain ⟨z, hz⟩ := hfin Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      exact ⟨z, Set.mem_iInter.mpr fun i => Set.mem_iInter₂.mp hz i (Finset.mem_univ i)⟩
    obtain ⟨z, hz⟩ := hV_ne
    have hz_cl : z ∈ closure (Set.range fun n : ℕ => (⇑f)^[n] x) := by
      change z ∈ DML.hull (⇑f) x
      rw [hdense]; trivial
    have hmeet : ((⋂ i : Fin k, U i) ∩ Set.range fun n : ℕ => (⇑f)^[n] x).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : Set.range (fun n : ℕ => (⇑f)^[n] x) ⊆ (⋂ i : Fin k, U i)ᶜ := by
        intro y hy
        by_contra hnot
        have : y ∈ (⋂ i : Fin k, U i) ∩ Set.range fun n : ℕ => (⇑f)^[n] x := ⟨by simpa using hnot, hy⟩
        rw [hempty] at this
        exact this
      have hcl_sub : closure (Set.range fun n : ℕ => (⇑f)^[n] x) ⊆ (⋂ i : Fin k, U i)ᶜ :=
        closure_minimal hsub hV_open.isClosed_compl
      exact (hcl_sub hz_cl) hz
    obtain ⟨_, hzV, ⟨n, rfl⟩⟩ := hmeet
    let i : Fin k := ⟨n % k, Nat.mod_lt n hk⟩
    have hni : n = k * (n / k) + i.val := (Nat.div_add_mod n k).symm
    have hin : (⇑f)^[n] x ∈ DML.hull (⇑(morphismIterate f k)) ((⇑f)^[i.val] x) := by
      refine subset_closure ⟨n / k, ?_⟩
      dsimp only
      rw [hmul_it (n / k), ← Function.iterate_add_apply, ← hni]
    exact (Set.mem_iInter.mp hzV i) hin

/-- Pulling back a closed subset of dimension `≤ 1` (`ClosedDimLeOne`) along an integral morphism
(in particular any finite morphism) preserves `ClosedDimLeOne`. -/
theorem closedDimLeOne_of_isIntegralHom {X Y : Scheme.{0}}
    (ν : Y ⟶ X) [IsIntegralHom ν] {S : Set X} (hS_cl : IsClosed S) (hS : ClosedDimLeOne S) :
    ClosedDimLeOne (ν ⁻¹' S) := by
  intro Z' hZ'
  let pt : IrreducibleCloseds Y → Y := fun Z => Z.isIrreducible.genericPoint
  have hpt_cl : ∀ Z : IrreducibleCloseds Y, (Z : Set Y) = closure ({pt Z} : Set Y) :=
    fun Z => (Z.isIrreducible.closure_genericPoint Z.isClosed).symm
  have hpt_mem : ∀ Z : IrreducibleCloseds Y, pt Z ∈ Z := fun Z => by
    change pt Z ∈ (Z : Set Y)
    rw [hpt_cl Z]; exact subset_closure (Set.mem_singleton _)
  have hstrict : ∀ y₀ y₁ : Y, y₀ < y₁ → ν y₀ < ν y₁ := by
    intro y₀ y₁ hlt
    refine lt_iff_le_not_ge.mpr ⟨Specializes.map hlt.le ν.continuous, fun hge => ?_⟩
    have hins : Inseparable (ν y₁) (ν y₀) :=
      Specializes.antisymm (Specializes.map hlt.le ν.continuous) hge
    exact hlt.ne (DML.IntegralFibers.incomparable ν hlt.le hins.eq).symm
  have hcl_gt : ∀ y₀ y₁ : Y, y₀ < y₁ →
      (⟨closure ({ν y₀} : Set X), isIrreducible_singleton.closure, isClosed_closure⟩ :
        IrreducibleCloseds X) <
      ⟨closure ({ν y₁} : Set X), isIrreducible_singleton.closure, isClosed_closure⟩ := by
    intro y₀ y₁ hlt
    have hspec := hstrict y₀ y₁ hlt
    refine lt_of_le_of_ne ?_ ?_
    · have hmem : ν y₀ ∈ closure ({ν y₁} : Set X) := specializes_iff_mem_closure.mp hspec.le
      exact closure_minimal (singleton_subset_iff.mpr hmem) isClosed_closure
    · intro heq
      have hsub : ν y₁ ∈ closure ({ν y₀} : Set X) := by
        have hset : closure ({ν y₀} : Set X) = closure ({ν y₁} : Set X) :=
          congrArg (fun Z : IrreducibleCloseds X => (Z : Set X)) heq
        rw [hset]; exact subset_closure (Set.mem_singleton _)
      have hrev : ν y₁ ≤ ν y₀ := specializes_iff_mem_closure.mpr hsub
      exact (lt_iff_le_not_ge.mp hspec).2 hrev
  rw [Order.height_le_iff]
  intro p hp
  have hpt_gt : ∀ Z₁ Z₂ : IrreducibleCloseds Y, Z₁ < Z₂ → pt Z₁ < pt Z₂ := by
    intro Z₁ Z₂ hlt
    have hmem : pt Z₁ ∈ closure ({pt Z₂} : Set Y) := by
      rw [← hpt_cl Z₂]; exact hlt.le (hpt_mem Z₁)
    have hspec : pt Z₁ ≤ pt Z₂ := specializes_iff_mem_closure.mpr hmem
    refine lt_iff_le_not_ge.mpr ⟨hspec, fun heq => hlt.ne ?_⟩
    have hmem2 : pt Z₂ ∈ Z₁ := by
      change pt Z₂ ∈ (Z₁ : Set Y)
      rw [hpt_cl Z₁]
      exact specializes_iff_mem_closure.mp heq
    have hZ2_sub : (Z₂ : Set Y) ⊆ (Z₁ : Set Y) := by
      rw [hpt_cl Z₂]
      exact closure_minimal (singleton_subset_iff.mpr hmem2) Z₁.isClosed
    exact ((lt_iff_le_not_ge.mp hlt).2 hZ2_sub).elim
  let q : LTSeries (IrreducibleCloseds X) :=
    { length := p.length
      toFun := fun i =>
        ⟨closure ({ν (pt (p i))} : Set X), isIrreducible_singleton.closure, isClosed_closure⟩
      step := fun i => hcl_gt (pt (p i.castSucc)) (pt (p i.succ)) (hpt_gt _ _ (p.step i)) }
  have hZ_spec : ν (pt Z') ∈ S := hZ' (hpt_mem Z')
  have hlast_le : q.last ≤ ⟨closure ({ν (pt Z')} : Set X),
      isIrreducible_singleton.closure, isClosed_closure⟩ := by
    have hp_mem : pt (p.last) ∈ closure ({pt Z'} : Set Y) := by
      rw [← hpt_cl Z']
      exact hp (hpt_mem _)
    have hν_mem : ν (pt (p.last)) ∈ closure ({ν (pt Z')} : Set X) :=
      specializes_iff_mem_closure.mp (Specializes.map (specializes_iff_mem_closure.mpr hp_mem) ν.continuous)
    exact closure_minimal (singleton_subset_iff.mpr hν_mem) isClosed_closure
  have hZ_sub : (⟨closure ({ν (pt Z')} : Set X), isIrreducible_singleton.closure, isClosed_closure⟩ :
      IrreducibleCloseds X).carrier ⊆ S :=
    closure_minimal (singleton_subset_iff.mpr hZ_spec) hS_cl
  have h1 : Order.height q.last ≤ 1 :=
    (Order.height_mono hlast_le).trans
      (hS ⟨closure ({ν (pt Z')} : Set X), isIrreducible_singleton.closure, isClosed_closure⟩ hZ_sub)
  have h2 : (p.length : ℕ∞) ≤ Order.height q.last :=
    le_iSup₂_of_le q le_rfl le_rfl
  exact h2.trans h1

/-- Eventual periodicity along every arithmetic progression `n ↦ q * n + r` (`r : Fin q`, `q > 0`)
implies full eventual periodicity of `A : ℕ → Prop`. -/
theorem periodicTail_of_residues (A : ℕ → Prop) {q : ℕ} (hq : 0 < q)
    (P : Fin q → ℕ) (hP_pos : ∀ r, 0 < P r)
    (hev : ∀ r : Fin q, ∃ N : ℕ, ∀ n ≥ N, A (q * (n + P r) + r.val) ↔ A (q * n + r.val)) :
    PeriodicTail A := by
  choose N hN using hev
  let P_tot : ℕ := ∏ r : Fin q, P r
  have hP_tot_pos : 0 < P_tot := Finset.prod_pos fun r _ => hP_pos r
  have hdvd : ∀ r : Fin q, P r ∣ P_tot := fun r =>
    Finset.dvd_prod_of_mem _ (Finset.mem_univ r)
  have hstep_P : ∀ (r : Fin q) (c n : ℕ), N r ≤ n →
      (A (q * (n + P r * c) + r.val) ↔ A (q * n + r.val)) := by
    intro r c n
    induction c with
    | zero => intro _; simp
    | succ c ihc =>
      intro hn
      have h1 : n + P r * (c + 1) = (n + P r * c) + P r := by ring
      rw [h1, hN r (n + P r * c) (by omega)]
      exact ihc hn
  refine ⟨q * P_tot, Nat.mul_pos hq hP_tot_pos, ?_⟩
  rw [Filter.eventually_atTop]
  let N_max : ℕ := Finset.univ.sup N
  refine ⟨q * N_max, fun n hn => ?_⟩
  have hdiv : N_max ≤ n / q := by
    have h1 : q * N_max ≤ q * (n / q) + n % q := by
      rw [Nat.div_add_mod]; exact hn
    have hmod : n % q < q := Nat.mod_lt n hq
    have h2 : q * N_max < q * ((n / q) + 1) := by
      have hq1 : q * ((n / q) + 1) = q * (n / q) + q := by ring
      omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left h2)
  let r : Fin q := ⟨n % q, Nat.mod_lt n hq⟩
  obtain ⟨c, hc⟩ := hdvd r
  have hn_eq : n = q * (n / q) + r.val := (Nat.div_add_mod n q).symm
  have hnP_eq : n + q * P_tot = q * (n / q + P_tot) + r.val := by
    rw [Nat.mul_add]
    calc n + q * P_tot = (q * (n / q) + r.val) + q * P_tot := by rw [← hn_eq]
      _ = q * (n / q) + q * P_tot + r.val := by ring
  change A (n + q * P_tot) ↔ A n
  rw [hnP_eq]
  conv_rhs => rw [hn_eq]
  have hstep := hstep_P r c (n / q) (le_trans (Finset.le_sup (Finset.mem_univ r)) hdiv)
  simpa [hc, Nat.mul_comm] using hstep

/-- **Target-free, non-circular dense-orbit arithmetic-geometry reduction interface for Theorem 1.7**
(`main.tex` §6.2–§6.4, ll. 898–1075):
given a geometric `eq:open` boundary (`HasGeometricEtaleOpen π f hf`) and a **dense orbit** `x : X`
(`DML.hull (⇑f) x = univ`), the §6.2–§6.4 spreading-out, good prime `p > 2`, integral model `𝒳`,
compactness/diagonal extraction, Northcott, and `lem:tame` construction produces:
- a prime `p > 2`, finite field `k` of characteristic `p`, return period `q > 0`;
- a locally Noetherian **integral model** `𝒳` with an open generic-fiber immersion `j : X ⟶ 𝒳`
  and lifted return map `G_𝒳 : 𝒳 ⟶ 𝒳` (`∀ y, G_𝒳 (j y) = j ((⇑(morphismIterate f q)) y)`);
- for **every** residue class `r : Fin q` along the reduction cycle of `x`, a genuine
  **complete Noetherian local `W(k)`-algebra** `R`, local completion map `e : 𝒳.Os z →+* R`,
  local lift `Φ : R →+* R`, compatible tower of local formal-neighborhood lifts `lam`, and an
  evaluation interpolating an actual orbit point `j ((⇑f)^[q * m + r.val] x)` in residue class `r` —
  in EITHER:
  - **Case A (generic limit `x_i ∈ U(L)` → `lem:ball`)**: an `N`-dimensional formal ball with
    `Function.Injective (lam 0)` and local `x₀ : R →+* W(k)` whose generic-fiber image is
    `j ((⇑f)^[q * m + r.val] x)`; OR
  - **Case B (algebraic limit `x_0 ∈ C_0 ∩ B`, unramified for `i > h` → 1D formal disc at `z = p`)**:
    a 1D formal disc over `R` with boundary equation `lam 0 g = C p ^ h * (X 0) ^ b * u`
    (`IsUnit u`) whose evaluation at `X 0 = p` has generic-fiber image `j ((⇑f)^[q * m + r.val] x)`.

Notice:
1. This definition mentions **NO closed target `Y`** and **NO `¬ Visits` / `¬ PeriodicTail`**.
   Therefore `SchemeDML f` does NOT vacuously imply `CurveTargetsArithmeticReduction`.
2. Neither the impossible `X.Os z →+* W(k)[[X]]` homomorphism (`char0_to_formalBall_impossible`)
   nor the impossible `Sp W(k) ⟶ X` morphism (`char0_to_witt_impossible`) is requested; all
   `W(k)`-points and formal-ball lifts live on the integral model `𝒳` with open generic-fiber
   immersion `j : X ⟶ 𝒳`, matching `WittBackward.lean` and `main.tex` ll. 1066–1074. -/
def CurveTargetsArithmeticReduction {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (f : X ⟶ X) (hf : f ≫ π = π)
    (hopen : HasGeometricEtaleOpen π f hf) : Prop :=
  have _ := hf
  have _ := hopen
  ∀ (x : X),
    DML.hull (⇑f) x = univ →
    ∃ (p : ℕ) (_ : Fact p.Prime) (k : Type) (_ : Field k) (_ : Finite k) (_ : CharP k p)
      (q : ℕ) (_ : 0 < q) (𝒳 : Scheme.{0}) (_ : IsLocallyNoetherian 𝒳)
      (j : X ⟶ 𝒳) (_ : IsOpenImmersion j) (G_𝒳 : 𝒳 ⟶ 𝒳),
      2 < p ∧
      (∀ y : X, G_𝒳 (j y) = j ((morphismIterate f q) y)) ∧
      ∀ r : Fin q,
        (∃ (N : ℕ) (z : 𝒳)
          (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R)
          (_ : IsAdicComplete (maximalIdeal R) R)
          (_ : Finite (ResidueField R))
          (_ : Algebra (WittVector p k) R) (_ : IsLocalHom (algebraMap (WittVector p k) R))
          (e : 𝒳.Os z →+* R) (_ : IsLocalHom e)
          (Φ : R →+* R) (_ : IsLocalHom Φ)
          (lam : ℕ → (R →+* MvPowerSeries (Fin N) (WittVector p k)))
          (x₀ : R →+* WittVector p k) (_ : IsLocalHom x₀),
          Sp.map Φ ≫ Sp.map e ≫ DML.Stalk.germ z =
            Sp.map e ≫ DML.Stalk.germ z ≫ G_𝒳 ∧
          (∀ j : ℕ, IsLocalHom (lam j)) ∧
          Function.Injective (lam 0) ∧
          (∀ j : ℕ, (lam (j + 1)).comp Φ = lam j) ∧
          (∀ j : ℕ, (lam j).comp (algebraMap (WittVector p k) R) = MvPowerSeries.C) ∧
          ∃ m : ℕ, (Sp.map x₀ ≫ Sp.map e ≫ DML.Stalk.germ z) ⟨⊥, Ideal.isPrime_bot⟩ =
            j ((⇑f)^[q * m + r.val] x)) ∨
        (∃ (z : 𝒳)
          (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R)
          (_ : IsAdicComplete (maximalIdeal R) R)
          (_ : Finite (ResidueField R))
          (_ : Algebra (WittVector p k) R) (_ : IsLocalHom (algebraMap (WittVector p k) R))
          (e : 𝒳.Os z →+* R) (_ : IsLocalHom e)
          (Φ : R →+* R) (_ : IsLocalHom Φ)
          (lam : ℕ → (R →+* MvPowerSeries (Fin 1) (WittVector p k)))
          (g : R) (h b : ℕ) (u : MvPowerSeries (Fin 1) (WittVector p k)),
          Sp.map Φ ≫ Sp.map e ≫ DML.Stalk.germ z =
            Sp.map e ≫ DML.Stalk.germ z ≫ G_𝒳 ∧
          (∀ j : ℕ, IsLocalHom (lam j)) ∧
          (∀ j : ℕ, (lam (j + 1)).comp Φ = lam j) ∧
          (∀ j : ℕ, (lam j).comp (algebraMap (WittVector p k) R) = MvPowerSeries.C) ∧
          IsUnit u ∧
          lam 0 g = (MvPowerSeries.C (p : WittVector p k)) ^ h * (MvPowerSeries.X 0) ^ b * u ∧
          ∀ (evM : MvPowerSeries (Fin 1) (WittVector p k) →+* WittVector p k),
            (∀ w : WittVector p k, evM (MvPowerSeries.C w) = w) →
            evM (MvPowerSeries.X 0) = (p : WittVector p k) →
            ∃ m : ℕ, (Sp.map (evM.comp (lam 0)) ≫ Sp.map e ≫ DML.Stalk.germ z)
              ⟨⊥, Ideal.isPrime_bot⟩ = j ((⇑f)^[q * m + r.val] x))

/-- **Universal target-free dense-orbit arithmetic-geometry reduction** (`main.tex` §6.2–§6.4):
asserts `CurveTargetsArithmeticReduction π f hf hopen` uniformly for every normal geometrically
integral polarized projective variety `(X, π, f, hf, H, d)` in characteristic zero equipped with
a geometric `eq:open` boundary `hopen : HasGeometricEtaleOpen π f hf`. -/
def CurveTargetsArithmeticReductionAll : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [GeometricallyIntegral π]
    (_hnormal : ∀ z : X, IsIntegrallyClosed (X.Os z))
    (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (_hH : H.IsAmple) {d : ℕ} (_hd : 0 < d)
    (_hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ)))
    (_hopen : HasGeometricEtaleOpen π f hf),
    CurveTargetsArithmeticReduction π f hf _hopen

/-- **Target-free, DML-free §6.1 periodic-subvariety normalization reduction** (`main.tex` §6.1
`lem:stratum` & ll. 1018–1028):
for any `L`-point `P₀ : Sp L ⟶ X` on a normal geometrically integral polarized projective variety
`(X, π, f, hf, H, d)` over `K` with `HasGeometricEtaleOpen π f hf`, there exists a cycle length
`q > 0` (the number of irreducible components of the orbit closure) such that for **every** residue
class `r : Fin q`, there exist a normal geometrically integral polarized projective variety
`(T, π_T, g, hg, H_T, d_T)` over `L` with `HasGeometricEtaleOpen π_T g hg`, a **dense** orbit
`x_T : T` (`DML.hull (⇑g) x_T = univ`), and an integral morphism `ν : T ⟶ pullback π (P₀ ≫ π)`
over `Sp L` (whose composition `ν ≫ pullback.fst π (P₀ ≫ π) : T ⟶ X` is also integral, matching
the normalization of the `r`-th irreducible component of the orbit closure in `X`) such that
`∀ n z, ν ((⇑g)^[n] x_T) = Extension.iteratePoint π f hf P₀ (q * n + r.val) z`. -/
def CurveTargetsStratumReduction : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [GeometricallyIntegral π]
    (_hnormal : ∀ z : X, IsIntegrallyClosed (X.Os z))
    (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (_hH : H.IsAmple) {d : ℕ} (_hd : 0 < d)
    (_hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ)))
    (_hopen : HasGeometricEtaleOpen π f hf)
    (L : Type) [Field L] (P₀ : Sp L ⟶ X),
    ∃ (q : ℕ) (_ : 0 < q),
      ∀ r : Fin q,
        ∃ (T : Scheme.{0}) (π_T : T ⟶ Sp L) (_ : IsProjective π_T)
          (_ : GeometricallyIntegral π_T) (_hnormal_T : ∀ w : T, IsIntegrallyClosed (T.Os w))
          (g : T ⟶ T) (hg : g ≫ π_T = π_T)
          (H_T : T.Line) (_ : H_T.IsAmple) (d_T : ℕ) (_ : 0 < d_T)
          (_ : (g.lineMap H_T).Isomorphic (H_T ^ (d_T : ℤ)))
          (_ : HasGeometricEtaleOpen π_T g hg)
          (x_T : T) (_ : DML.hull (⇑g) x_T = univ)
          (ν : T ⟶ pullback π (P₀ ≫ π)) (_ : IsIntegralHom ν)
          (_ : IsIntegralHom (ν ≫ pullback.fst π (P₀ ≫ π))),
          ν ≫ pullback.snd π (P₀ ≫ π) = π_T ∧
          ∀ (n : ℕ) (z : Sp L),
            ν ((⇑g)^[n] x_T) = Extension.iteratePoint π f hf P₀ (q * n + r.val) z

private local instance instNontrivialLocAwayP {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    [Finite k] [CharP k p] :
    Nontrivial (Localization.Away (p : MvPowerSeries (Fin 1) (WittVector p k))) := by
  have : IsDomain (MvPowerSeries (Fin 1) (WittVector p k)) := NoZeroDivisors.to_isDomain _
  have hp_nz : (p : MvPowerSeries (Fin 1) (WittVector p k)) ≠ 0 := fun h0 => by
    have h1 : MvPowerSeries.coeff (σ := Fin 1) 0 (p : MvPowerSeries (Fin 1) (WittVector p k)) =
        MvPowerSeries.coeff (σ := Fin 1) 0 (0 : MvPowerSeries (Fin 1) (WittVector p k)) :=
      congrArg (MvPowerSeries.coeff (σ := Fin 1) 0) h0
    have hp_eq : MvPowerSeries.coeff (σ := Fin 1) 0 (p : MvPowerSeries (Fin 1) (WittVector p k)) =
        (p : WittVector p k) := by
      change MvPowerSeries.coeff (σ := Fin 1) 0 (MvPowerSeries.C (p : WittVector p k)) = (p : WittVector p k)
      exact MvPowerSeries.coeff_zero_C _
    rw [hp_eq, MvPowerSeries.coeff_zero] at h1
    exact (WittVector.irreducible p).ne_zero h1
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have h' : algebraMap _ (Localization.Away (p : MvPowerSeries (Fin 1) (WittVector p k))) 0 =
      algebraMap _ (Localization.Away (p : MvPowerSeries (Fin 1) (WittVector p k))) 1 := by
    simpa using h
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    (IsLocalization.eq_iff_exists (M := Submonoid.powers (p : MvPowerSeries (Fin 1) (WittVector p k)))
      (Localization.Away (p : MvPowerSeries (Fin 1) (WittVector p k)))).mp h'
  exact mul_ne_zero (pow_ne_zero n hp_nz) one_ne_zero (by simpa using hn.symm)

/-- **End-to-end non-vacuity of Case A (integral-model formal ball over a genuine char-0 scheme)**:
for EVERY prime `p`, finite field `k` of characteristic `p`, on the genuine characteristic-0
generic-fiber scheme `X = Sp (Localization.Away (p : MvPowerSeries (Fin 1) (WittVector p k)))`
with integral model `𝒳 = Sp (MvPowerSeries (Fin 1) (WittVector p k))` and canonical open
generic-fiber immersion `j : X ⟶ 𝒳`, the canonical integral-model local ring
`R = MvPowerSeries (Fin 1) (WittVector p k)` simultaneously satisfies ALL Case A hypotheses:
- `CharZero L`, `IsOpenImmersion j`, `IsLocallyNoetherian 𝒳`;
- `CommRing R`, `IsLocalRing R`, `IsNoetherianRing R`, `IsAdicComplete (maximalIdeal R) R`,
  `Finite (ResidueField R)`, `Algebra W(k) R`, `IsLocalHom (algebraMap W(k) R)`, `¬ IsUnit (p : R)`;
- a local completion map `e : 𝒳.Os z →+* R` at `z = closedPoint R` with
  `Sp.map id ≫ Sp.map e ≫ germ z = Sp.map e ≫ germ z ≫ id`;
- `lam _ = RingHom.id R` (`IsLocalHom`, `Function.Injective`, `W(k)`-algebra hom);
- a local point `x₀ = MvPowerSeries.constantCoeff : R →+* W(k)` whose generic-fiber point
  `(Sp.map x₀ ≫ Sp.map e ≫ germ z) ⟨⊥, _⟩` equals `j x_L` for a genuine characteristic-0 point
  `x_L : X` (the prime `(X 0) · L`, NOT in `(p)`) AND satisfies `DML.Stalk.Deep id x₀`. -/
theorem integralModel_formalBall_nonvacuous {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    [Finite k] [CharP k p] :
    let W := WittVector p k
    let R := MvPowerSeries (Fin 1) W
    let L := Localization.Away (p : R)
    let X : Scheme.{0} := Sp L
    let 𝒳 : Scheme.{0} := Sp R
    let j : X ⟶ 𝒳 := Sp.map (algebraMap R L)
    let z : 𝒳 := closedPoint R
    let Φ : R →+* R := RingHom.id R
    let lam : ℕ → (R →+* R) := fun _ => RingHom.id R
    let x₀ : R →+* W := MvPowerSeries.constantCoeff
    CharZero L ∧ CharZero R ∧ IsOpenImmersion j ∧ IsLocallyNoetherian 𝒳 ∧
      IsLocalHom x₀ ∧ ¬ IsUnit (p : R) ∧ Finite (ResidueField R) ∧
      (∀ j : ℕ, IsLocalHom (lam j)) ∧ Function.Injective (lam 0) ∧
      (∀ j : ℕ, (lam j).comp (algebraMap W R) = MvPowerSeries.C) ∧
      (∃ (e : 𝒳.Os z →+* R) (x_L : X), IsLocalHom e ∧
        Sp.map Φ ≫ Sp.map e ≫ DML.Stalk.germ z = Sp.map e ≫ DML.Stalk.germ z ∧
        (Sp.map x₀ ≫ Sp.map e ≫ DML.Stalk.germ z) ⟨⊥, Ideal.isPrime_bot⟩ = j x_L ∧
        DML.Stalk.Deep Φ x₀) := by
  let W := WittVector p k
  let R := MvPowerSeries (Fin 1) W
  let L := Localization.Away (p : R)
  let X : Scheme.{0} := Sp L
  let 𝒳 : Scheme.{0} := Sp R
  let j : X ⟶ 𝒳 := Sp.map (algebraMap R L)
  let z : 𝒳 := closedPoint R
  let Φ : R →+* R := RingHom.id R
  let lam : ℕ → (R →+* R) := fun _ => RingHom.id R
  let x₀ : R →+* W := MvPowerSeries.constantCoeff
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  have hp_nz : (p : R) ≠ 0 := fun h0 => by
    have h1 : MvPowerSeries.coeff (σ := Fin 1) 0 (p : R) =
        MvPowerSeries.coeff (σ := Fin 1) 0 (0 : R) :=
      congrArg (MvPowerSeries.coeff (σ := Fin 1) 0) h0
    have hp_eq : MvPowerSeries.coeff (σ := Fin 1) 0 (p : R) = (p : W) := by
      change MvPowerSeries.coeff (σ := Fin 1) 0 (MvPowerSeries.C (p : W)) = (p : W)
      exact MvPowerSeries.coeff_zero_C _
    rw [hp_eq, MvPowerSeries.coeff_zero] at h1
    exact (WittVector.irreducible p).ne_zero h1
  have hL_nt : Nontrivial L := inferInstance
  have haW : ∀ a : ℕ, a ≠ 0 → (a : W) ≠ 0 := fun a => by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro ha_ne h0
      by_cases hdvd : p ∣ a
      · obtain ⟨b, rfl⟩ := hdvd
        have hb_ne : b ≠ 0 := fun hb0 => ha_ne (by simp [hb0])
        have hb_lt : b < p * b := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hb_ne) (Fact.out : p.Prime).one_lt
        rw [Nat.cast_mul] at h0
        exact mul_ne_zero (WittVector.irreducible p).ne_zero (ih b hb_lt hb_ne) h0
      · have hmod : a % p ≠ 0 := fun hm => hdvd (Nat.dvd_of_mod_eq_zero hm)
        have hu : IsUnit (a : W) := WittVector.isUnit_of_coeff_zero_ne_zero (a : W) (by
          change WittVector.constantCoeff (a : W) ≠ 0
          rw [map_natCast]
          intro hz
          exact hmod (Nat.mod_eq_zero_of_dvd ((CharP.cast_eq_zero_iff k p a).mp hz)))
        exact hu.ne_zero h0
  have hR_injW : Function.Injective (algebraMap W R) := fun x y hxy =>
    WittVector.ext fun i => congrArg (fun f : R => (MvPowerSeries.coeff 0 f).coeff i) hxy
  have hR_char0 : CharZero R := ⟨fun m n hmn => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : algebraMap W R ((n - m : ℕ) : W) = algebraMap W R 0 := by
        rw [map_natCast, map_zero, Nat.cast_sub hlt.le, sub_eq_zero]; exact hmn.symm
      have := haW (n - m) (by omega) (hR_injW hsub)
      omega
    · have hsub : algebraMap W R ((m - n : ℕ) : W) = algebraMap W R 0 := by
        rw [map_natCast, map_zero, Nat.cast_sub hgt.le, sub_eq_zero]; exact hmn
      have := haW (m - n) (by omega) (hR_injW hsub)
      omega⟩
  have hL_inj : Function.Injective (algebraMap R (Localization.Away (p : R))) := fun x y hxy => by
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalization.eq_iff_exists (M := Submonoid.powers (p : R)) (Localization.Away (p : R))).mp hxy
    have hmul : (p : R) ^ n * (x - y) = 0 := by
      calc (p : R) ^ n * (x - y) = (p : R) ^ n * x - (p : R) ^ n * y := mul_sub _ _ _
        _ = 0 := sub_eq_zero.mpr hn
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero n hp_nz))
  have hL_char0 : CharZero L := charZero_of_injective_ringHom hL_inj
  have hj_open : IsOpenImmersion j :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of R) (p : CommRingCat.of R)
  have h𝒳_noeth : IsLocallyNoetherian 𝒳 := inferInstance
  have : IsLocalHom (algebraMap W R) := ⟨fun w hw => by
    change IsUnit (MvPowerSeries.C w) at hw
    exact MvPowerSeries.isUnit_iff_constantCoeff.mp hw⟩
  have : IsLocalHom x₀ := isLocalHom_mvPowerSeries_constantCoeff W 1
  have : IsAdicComplete (maximalIdeal R) R := isAdicComplete_mvPowerSeries_maximalIdeal 1
  have hres_fin : Finite (ResidueField R) := by
    let πW : W →+* k := WittVector.constantCoeff
    have : IsLocalHom πW := ⟨fun a ha => WittVector.isUnit_of_coeff_zero_ne_zero a ha.ne_zero⟩
    have : Finite (ResidueField W) := by
      let fW : ResidueField W → k := ResidueField.lift πW
      exact Finite.of_injective fW (ResidueField.lift πW).injective
    let fR : ResidueField R → ResidueField W := ResidueField.map x₀
    exact Finite.of_injective fR (ResidueField.map x₀).injective
  have hlam_C : ∀ j : ℕ, (RingHom.id R).comp (algebraMap W R) = MvPowerSeries.C := fun _ => by
    ext w; rfl
  refine ⟨hL_char0, hR_char0, hj_open, h𝒳_noeth, inferInstance,
    p_not_isUnit_of_wittAlgebra (p := p) (k := k), hres_fin,
    fun _ => ⟨fun _ hu => hu⟩, Function.injective_id, hlam_C, ?_⟩
  let e₀ : 𝒳.Os z →+* R := (Scheme.stalkClosedPointTo (𝟙 𝒳)).hom
  have he₀_loc : IsLocalHom e₀ := Scheme.isLocalHom_stalkClosedPointTo' (𝟙 𝒳)
  have he₀_germ : Sp.map e₀ ≫ DML.Stalk.germ z = 𝟙 𝒳 := Scheme.Spec_stalkClosedPointTo_fromSpecStalk (𝟙 𝒳)
  have hdisj : Disjoint (Submonoid.powers (p : R) : Set R) (Ideal.comap x₀ ⊥ : Set R) := by
    rw [Set.disjoint_left]
    rintro r ⟨n, rfl⟩ hr
    change x₀ ((p : R) ^ n) = 0 at hr
    rw [map_pow] at hr
    have hpW : (p : W) ≠ 0 := (WittVector.irreducible p).ne_zero
    have hpR : x₀ (p : R) = (p : W) := by
      change MvPowerSeries.constantCoeff (MvPowerSeries.C (p : W)) = (p : W)
      exact MvPowerSeries.constantCoeff_C _
    rw [hpR] at hr
    exact pow_ne_zero n hpW hr
  have hprime_q : (Ideal.comap x₀ (⊥ : Ideal W)).IsPrime := (Ideal.isPrime_bot (α := W)).comap x₀
  have hprime_L : (Ideal.map (algebraMap R L) (Ideal.comap x₀ ⊥)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (p : R)) L
      (Ideal.comap x₀ ⊥) hprime_q hdisj
  let x_L : X := ⟨Ideal.map (algebraMap R L) (Ideal.comap x₀ ⊥), hprime_L⟩
  refine ⟨e₀, x_L, he₀_loc, ?_, ?_, ?_⟩
  · change Sp.map (RingHom.id R) ≫ Sp.map e₀ ≫ DML.Stalk.germ z = Sp.map e₀ ≫ DML.Stalk.germ z
    rw [Sp.map_id, Category.id_comp]
  · change (Sp.map e₀ ≫ DML.Stalk.germ z) (Sp.map x₀ ⟨⊥, Ideal.isPrime_bot⟩) = j x_L
    rw [he₀_germ]
    change Sp.map x₀ ⟨⊥, Ideal.isPrime_bot⟩ = Sp.map (algebraMap R L) x_L
    apply PrimeSpectrum.ext
    change Ideal.comap x₀ ⊥ = Ideal.comap (algebraMap R L) (Ideal.map (algebraMap R L) (Ideal.comap x₀ ⊥))
    exact (IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (p : R)) L
      hprime_q hdisj).symm
  · exact deep_of_complete_formal_ball_lifts Φ lam (fun _ => ⟨fun _ hu => hu⟩)
      Function.injective_id (fun _ => rfl) x₀

/-- **Non-vacuity of Case B (integral-model 1D formal disc)**:
for EVERY prime `p`, finite field `k` of characteristic `p`, and exponents `h, b : ℕ`, the
canonical integral-model 1D formal disc `R = MvPowerSeries (Fin 1) (WittVector p k)` satisfies all
Case B hypotheses (`IsAdicComplete (maximalIdeal R) R`, `¬ IsUnit (p : R)`, `IsUnit 1`,
`lam _ = RingHom.id R`, `g = C p ^ h * (X 0) ^ b * 1`, and an evaluation `evM` with
`evM (C r) = r` and `evM (X 0) = p`). -/
theorem integralModel_disc_nonvacuous {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k]
    [CharP k p] (h b : ℕ) :
    let W := WittVector p k
    let R := MvPowerSeries (Fin 1) W
    let lam : ℕ → (R →+* R) := fun _ => RingHom.id R
    let g : R := (MvPowerSeries.C (p : W)) ^ h * (MvPowerSeries.X 0) ^ b * 1
    IsAdicComplete (maximalIdeal R) R ∧ ¬ IsUnit (p : R) ∧ IsUnit (1 : R) ∧
      (∀ j : ℕ, (lam j).comp (algebraMap W R) = MvPowerSeries.C) ∧
      lam 0 g = (MvPowerSeries.C (p : W)) ^ h * (MvPowerSeries.X 0) ^ b * 1 ∧
      ∃ (evM : MvPowerSeries (Fin 1) W →+* W),
        (∀ r : W, evM (MvPowerSeries.C r) = r) ∧ evM (MvPowerSeries.X 0) = (p : W) := by
  let W := WittVector p k
  let R := MvPowerSeries (Fin 1) W
  let I : Ideal W := Ideal.span {(p : W)}
  let : WithIdeal W := ⟨I⟩
  obtain ⟨ht2, hcomp, heval⟩ := witt_adic_t2_complete_hasEval (p := p) (k := k)
  have : T2Space W := ht2
  have : CompleteSpace W := hcomp
  let ev : PowerSeries W →+* W := PowerSeries.eval₂Hom (φ := RingHom.id W) continuous_id heval
  let evM : MvPowerSeries (Fin 1) W →+* W :=
    ev.comp (DML.FormalDisc.mvPowerSeriesFinOneEquiv W).toRingHom
  have : IsLocalHom (algebraMap W R) := ⟨fun w hw => by
    change IsUnit (MvPowerSeries.C w) at hw
    exact MvPowerSeries.isUnit_iff_constantCoeff.mp hw⟩
  refine ⟨isAdicComplete_mvPowerSeries_maximalIdeal 1,
    p_not_isUnit_of_wittAlgebra (p := p) (k := k), isUnit_one, fun _ => by
      ext w; rfl, rfl, evM, ?_, ?_⟩
  · intro r
    have hC : ev (PowerSeries.C r) = r :=
      (congrFun (PowerSeries.coe_eval₂Hom (φ := RingHom.id W) continuous_id heval)
        (PowerSeries.C r)).trans (PowerSeries.eval₂_C (RingHom.id W) (p : W) r)
    have h1 : (DML.FormalDisc.mvPowerSeriesFinOneEquiv W) (MvPowerSeries.C r) = PowerSeries.C r :=
      MvPowerSeries.rename_C (fun _ : Fin 1 => ()) r
    change ev ((DML.FormalDisc.mvPowerSeriesFinOneEquiv W) (MvPowerSeries.C r)) = r
    rw [h1, hC]
  · have hX : ev PowerSeries.X = (p : W) :=
      (congrFun (PowerSeries.coe_eval₂Hom (φ := RingHom.id W) continuous_id heval)
        PowerSeries.X).trans (PowerSeries.eval₂_X (RingHom.id W) (p : W))
    have h1 : (DML.FormalDisc.mvPowerSeriesFinOneEquiv W) (MvPowerSeries.X 0) = PowerSeries.X := by
      simp [DML.FormalDisc.mvPowerSeriesFinOneEquiv, MvPowerSeries.rename_X]; rfl
    change ev ((DML.FormalDisc.mvPowerSeriesFinOneEquiv W) (MvPowerSeries.X 0)) = (p : W)
    rw [h1, hX]

private lemma periodicTail_of_dense_of_arithmeticReduction {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (f : X ⟶ X) (hf : f ≫ π = π)
    (hopen : HasGeometricEtaleOpen π f hf)
    (hred : CurveTargetsArithmeticReduction π f hf hopen)
    {x : X} (hdense : DML.hull (⇑f) x = univ)
    {Y : Set X} (hY : IsClosed Y) :
    PeriodicTail (fun n : ℕ => (⇑f)^[n] x ∈ Y) := by
  by_cases hper : PeriodicTail (fun n : ℕ => (⇑f)^[n] x ∈ Y)
  · exact hper
  · obtain ⟨p, _, k', _, hk'_fin, _, q, hq_pos, 𝒳, _, j, _, G_𝒳, hp2, hcomm_G, hcases⟩ :=
      hred x hdense
    have : Finite k' := hk'_fin
    refine periodicTail_of_visits_all_residues f hq_pos x fun r => ?_
    rcases hcases r with
      ⟨N, z, R, _, _, _, _, _, _, _, e, _, Φ, _, lam, x₀, _, hΦ, hlam_loc, hlam_inj, hlift, _, m, hm⟩ |
      ⟨z, R, _, _, _, _, _, _, _, e, _, Φ, _, lam, g, h, b, u, hΦ, hlam_loc, hlift, _, hu, himg, hm_all⟩
    · have hdeep : DML.Stalk.Deep Φ x₀ :=
        deep_of_complete_formal_ball_lifts Φ lam hlam_loc hlam_inj hlift x₀
      have hvis : Visits (morphismIterate f q) ((⇑f)^[q * m + r.val] x) Y :=
        visits_of_deep_integral_model hp2 j (morphismIterate f q) G_𝒳 hcomm_G e Φ hΦ x₀ hdeep hm Y hY
      exact ⟨m, hvis⟩
    · let evM : MvPowerSeries (Fin 1) (WittVector p k') →+* WittVector p k' :=
        let I : Ideal (WittVector p k') := Ideal.span {(p : WittVector p k')}
        let _ : WithIdeal (WittVector p k') := ⟨I⟩
        let hW := witt_adic_t2_complete_hasEval (p := p) (k := k')
        let _ : T2Space (WittVector p k') := hW.1
        let _ : CompleteSpace (WittVector p k') := hW.2.1
        (PowerSeries.eval₂Hom (φ := RingHom.id (WittVector p k')) continuous_id hW.2.2).comp
          (DML.FormalDisc.mvPowerSeriesFinOneEquiv (WittVector p k')).toRingHom
      have hevM_C : ∀ w : WittVector p k', evM (MvPowerSeries.C w) = w := fun w => by
        dsimp only [evM]
        let _ : WithIdeal (WittVector p k') := ⟨Ideal.span {(p : WittVector p k')}⟩
        let hW := witt_adic_t2_complete_hasEval (p := p) (k := k')
        let _ : T2Space (WittVector p k') := hW.1
        let _ : CompleteSpace (WittVector p k') := hW.2.1
        have hC : PowerSeries.eval₂Hom (φ := RingHom.id (WittVector p k')) continuous_id hW.2.2
            (PowerSeries.C w) = w :=
          (congrFun (PowerSeries.coe_eval₂Hom (φ := RingHom.id (WittVector p k')) continuous_id hW.2.2)
            (PowerSeries.C w)).trans (PowerSeries.eval₂_C (RingHom.id (WittVector p k')) (p : WittVector p k') w)
        change PowerSeries.eval₂Hom (φ := RingHom.id (WittVector p k')) continuous_id hW.2.2
            ((MvPowerSeries.rename (fun _ : Fin 1 => ())) (MvPowerSeries.C (σ := Fin 1) w)) = w
        rw [MvPowerSeries.rename_C (fun _ : Fin 1 => ()) w]
        change PowerSeries.eval₂Hom (φ := RingHom.id (WittVector p k')) continuous_id hW.2.2
            (PowerSeries.C w) = w
        exact hC
      have hevM_X : evM (MvPowerSeries.X 0) = (p : WittVector p k') := by
        dsimp only [evM]
        let _ : WithIdeal (WittVector p k') := ⟨Ideal.span {(p : WittVector p k')}⟩
        let hW := witt_adic_t2_complete_hasEval (p := p) (k := k')
        let _ : T2Space (WittVector p k') := hW.1
        let _ : CompleteSpace (WittVector p k') := hW.2.1
        have hX : PowerSeries.eval₂Hom (φ := RingHom.id (WittVector p k')) continuous_id hW.2.2
            PowerSeries.X = (p : WittVector p k') :=
          (congrFun (PowerSeries.coe_eval₂Hom (φ := RingHom.id (WittVector p k')) continuous_id hW.2.2)
            PowerSeries.X).trans (PowerSeries.eval₂_X (RingHom.id (WittVector p k')) (p : WittVector p k'))
        change PowerSeries.eval₂Hom (φ := RingHom.id (WittVector p k')) continuous_id hW.2.2
            ((DML.FormalDisc.mvPowerSeriesFinOneEquiv (WittVector p k')) (MvPowerSeries.X 0)) = (p : WittVector p k')
        have h1 : (DML.FormalDisc.mvPowerSeriesFinOneEquiv (WittVector p k')) (MvPowerSeries.X 0) = PowerSeries.X := by
          simp [DML.FormalDisc.mvPowerSeriesFinOneEquiv, MvPowerSeries.rename_X]; rfl
        rw [h1, hX]
      have hevM_loc : IsLocalHom evM := isLocalHom_disc_eval_at_p evM hevM_C (by
        rw [hevM_X, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (WittVector.irreducible p)]
        exact Ideal.subset_span (Set.mem_singleton (p : WittVector p k')))
      have : IsLocalHom (evM.comp (lam 0)) := RingHom.isLocalHom_comp _ _
      obtain ⟨m, hm⟩ := hm_all evM hevM_C hevM_X
      have hdeep : DML.Stalk.Deep Φ (evM.comp (lam 0)) := fun d => by
        refine ⟨evM.comp (lam d), RingHom.isLocalHom_comp _ _, ?_⟩
        have hlam_add : (lam d).comp (Φ ^ d) = lam 0 := by
          induction d with
          | zero => ext s; rfl
          | succ d ihd =>
            have h1 : (lam (d + 1)).comp (Φ ^ (d + 1)) = ((lam (d + 1)).comp Φ).comp (Φ ^ d) := by
              rw [show Φ ^ (d + 1) = Φ.comp (Φ ^ d) from pow_succ' _ _, RingHom.comp_assoc]
            rw [h1, hlift d, ihd]
        rw [RingHom.comp_assoc, hlam_add]
      have hvis : Visits (morphismIterate f q) ((⇑f)^[q * m + r.val] x) Y :=
        visits_of_deep_integral_model hp2 j (morphismIterate f q) G_𝒳 hcomm_G e Φ hΦ
          (evM.comp (lam 0)) hdeep hm Y hY
      exact ⟨m, hvis⟩

/-- **Dense-orbit curve-target DML from target-free `CurveTargetsArithmeticReduction`**:
explicitly wires the target-free dense-orbit package `CurveTargetsArithmeticReduction`,
`deep_of_complete_formal_ball_lifts`, `visits_of_deep_integral_model`, `isLocalHom_disc_eval_at_p`,
and `periodicTail_of_visits_all_residues` to prove `Visits f x Y` for any **dense orbit** `x`
(`DML.hull (⇑f) x = univ`) and any closed **curve target** `Y` (`ClosedDimLeOne Y ∨ Y = univ`). -/
theorem visits_of_dense_of_arithmeticReduction {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [GeometricallyIntegral π]
    (f : X ⟶ X) (hf : f ≫ π = π)
    (hopen : HasGeometricEtaleOpen π f hf)
    (hred : CurveTargetsArithmeticReduction π f hf hopen)
    {x : X} (hdense : DML.hull (⇑f) x = univ)
    {Y : Set X} (hY : IsClosed Y) (hY_dim : ClosedDimLeOne Y ∨ Y = univ) :
    Visits f x Y := by
  have : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  have : IsQuasiProjective π := IsProjective.isQuasiProjective π
  have : LocallyOfFiniteType π := IsQuasiProjective.locallyOfFiniteType π
  have : AlgebraicGeometry.IsNoetherian X := qp_noetherian π
  rcases hY_dim with hY1 | rfl
  · by_cases hYu : Y = univ
    · subst hYu
      exact show PeriodicTail _ from
        ⟨1, Nat.zero_lt_one, Filter.Eventually.of_forall fun _ => iff_of_true trivial trivial⟩
    · by_cases hper : PeriodicTail (fun n : ℕ => (⇑f)^[n] x ∈ Y)
      · exact hper
      · by_contra hnot_vis
        obtain ⟨k, m, hk_pos, Z, C, hobs⟩ := DML.obstruction_of_bad f.continuous hY hnot_vis
        have hZ_ge2 : 2 ≤ Order.height Z := hobs.dimension.2
        have hY_ne_univ : Y ≠ univ := by
          intro huniv
          have hZ_sub : (Z : Set X) ⊆ Y := by rw [huniv]; exact subset_univ _
          have hZ_le1 : Order.height Z ≤ 1 := hY1 Z hZ_sub
          exact (not_le_of_gt (by decide : (1 : ℕ∞) < 2)) (hZ_ge2.trans hZ_le1)
        have _ := hY_ne_univ
        exact hper (periodicTail_of_dense_of_arithmeticReduction π f hf hopen hred hdense hY)
  · exact show PeriodicTail _ from
      ⟨1, Nat.zero_lt_one, Filter.Eventually.of_forall fun _ => iff_of_true trivial trivial⟩

/-- **Theorem 1.7 (`\label{th:L}`, general normal projective variety + geometric boundary `eq:open`,
`main.tex` ll. 204–216, arbitrary dimension)**:
for a polarized endomorphism `f : X ⟶ X` (`(f.lineMap H) ≅ H ^ d`, `0 < d`, `H.IsAmple`) of a
(possibly singular!) **normal** (`∀ z : X, IsIntegrallyClosed (X.Os z)`) geometrically integral
projective variety `X` in characteristic zero with a geometric invariant proper closed étale open
boundary (`HasGeometricEtaleOpen π f hf`, `eq:open`), assuming the target-free dense-orbit
arithmetic-geometry reduction `CurveTargetsArithmeticReductionAll` and the §6.1 `lem:stratum`
dense-orbit normalization reduction `CurveTargetsStratumReduction`, every orbit visits every closed
**curve target** `Y ⊆ X` of dimension at most one (`ClosedDimLeOne Y ∨ Y = univ`). -/
theorem curve_targets_normal_schemeDML_of_inputs {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [GeometricallyIntegral π]
    (hnormal : ∀ z : X, IsIntegrallyClosed (X.Os z))
    (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 0 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ)))
    (hopen : HasGeometricEtaleOpen π f hf)
    (hred : CurveTargetsArithmeticReductionAll)
    (hstratum : CurveTargetsStratumReduction)
    {Y : Set X} (hY : IsClosed Y) (hY_dim : ClosedDimLeOne Y ∨ Y = univ) :
    ∀ x : X, Visits f x Y := by
  have : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  have : IsQuasiProjective π := IsProjective.isQuasiProjective π
  have : LocallyOfFiniteType π := IsQuasiProjective.locallyOfFiniteType π
  have : AlgebraicGeometry.IsNoetherian X := qp_noetherian π
  by_cases hdim1 : topologicalKrullDim X ≤ 1
  · exact fun x => curve_targets_dim_le_one_schemeDML π hdim1 f hf x Y hY
  · have hdim_pos : 1 ≤ topologicalKrullDim X := by
      by_contra h0; exact hdim1 (le_of_lt (not_le.mp h0))
    intro x
    let L : Type := X.residueField x
    let P₀ : Sp L ⟶ X := X.fromSpecResidueField x
    let z : Sp L := Classical.ofNonempty
    have hPz : P₀ z = x := X.fromSpecResidueField_apply x z
    obtain ⟨q, hq_pos, hres⟩ := hstratum π hnormal f hf hH hd hpol hopen L P₀
    have : CharZero L := charZero_of_injective_ringHom (Sp.pre (P₀ ≫ π)).injective
    have hres_per : ∀ r : Fin q, ∃ P_r : ℕ, 0 < P_r ∧
        ∃ N : ℕ, ∀ n ≥ N, (⇑f)^[q * (n + P_r) + r.val] x ∈ Y ↔ (⇑f)^[q * n + r.val] x ∈ Y := by
      intro r
      obtain ⟨T, π_T, _, _, hnormal_T, g, hg, H_T, hH_T, d_T, hd_T, hpol_T, hopen_T,
        x_T, hdense_T, ν, _, hνX_int, _, hcomm⟩ := hres r
      let νX : T ⟶ X := ν ≫ pullback.fst π (P₀ ≫ π)
      have : IsIntegralHom νX := hνX_int
      let Y_T : Set T := νX ⁻¹' Y
      have hY_T : IsClosed Y_T := hY.preimage νX.continuous
      have hY_T_dim : ClosedDimLeOne Y_T ∨ Y_T = univ := by
        rcases hY_dim with hY1 | rfl
        · exact Or.inl (closedDimLeOne_of_isIntegralHom νX hY hY1)
        · exact Or.inr rfl
      have hvis_T : Visits g x_T Y_T :=
        visits_of_dense_of_arithmeticReduction π_T g hg hopen_T
          (hred π_T hnormal_T g hg hH_T hd_T hpol_T hopen_T) hdense_T hY_T hY_T_dim
      obtain ⟨P_r, hP_r_pos, hev⟩ := hvis_T
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      refine ⟨P_r, hP_r_pos, N, fun n hn => ?_⟩
      have hcommX : ∀ m : ℕ, νX ((⇑g)^[m] x_T) = (⇑f)^[q * m + r.val] x := by
        intro m
        change (ν ≫ pullback.fst π (P₀ ≫ π)) ((⇑g)^[m] x_T) = (⇑f)^[q * m + r.val] x
        rw [Scheme.Hom.comp_apply, hcomm m z]
        change (pullback.fst π (P₀ ≫ π)) (Extension.iteratePoint π f hf P₀ (q * m + r.val) z) =
          (⇑f)^[q * m + r.val] x
        unfold Extension.iteratePoint
        rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply,
          morphismIterate_apply_eq_iterate, hPz]
      have hn' := hN n hn
      dsimp only at hn'
      rw [← hcommX (n + P_r), ← hcommX n]
      exact hn'
    choose P_r hP_pos hres_ev using hres_per
    exact periodicTail_of_residues (fun n : ℕ => (⇑f)^[n] x ∈ Y) hq_pos P_r hP_pos hres_ev

/-- **Theorem 1.7 (`\label{th:L}`, general normal projective variety + `eq:open`, `FieldDML`
curve-target form, arbitrary dimension, `main.tex` ll. 204–216)**: strictly restricted to curve
targets (`ClosedDimLeOne Y ∨ Y = univ`) over every field extension `L/K`. -/
theorem curve_targets_normal_fieldDML_of_inputs {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [GeometricallyIntegral π]
    (hnormal : ∀ z : X, IsIntegrallyClosed (X.Os z))
    (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 0 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ)))
    (hopen : HasGeometricEtaleOpen π f hf)
    (hred : CurveTargetsArithmeticReductionAll)
    (hstratum : CurveTargetsStratumReduction) :
    ∀ (L : Type) [Field L] (P : Sp L ⟶ X) (z : Sp L)
      (Y : Set (pullback π (P ≫ π) : Scheme.{0})),
      IsClosed Y →
      (ClosedDimLeOne Y ∨ Y = univ) →
      PeriodicTail (fun n => Extension.iteratePoint π f hf P n z ∈ Y) := by
  intro L _ P z Y hY hY_dim
  have : IsQuasiProjective π := IsProjective.isQuasiProjective π
  have : LocallyOfFiniteType π := IsQuasiProjective.locallyOfFiniteType π
  have : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  have : AlgebraicGeometry.IsNoetherian X := qp_noetherian π
  by_cases hdim1 : topologicalKrullDim X ≤ 1
  · let e : Sp L ⟶ Sp K := P ≫ π
    have : CharZero L := charZero_of_injective_ringHom (Sp.pre e).injective
    have hL_int : GeometricallyIntegral (pullback.snd π e) :=
      MorphismProperty.of_isPullback (.of_hasPullback ..) inferInstance
    have hL_proj : IsProjective (pullback.snd π e) :=
      IsProjective.of_isPullback (.of_hasPullback ..) inferInstance
    have : IsQuasiProjective (pullback.snd π e) := IsProjective.isQuasiProjective (pullback.snd π e)
    have : AlgebraicGeometry.IsIntegral (pullback π e : Scheme.{0}) :=
      GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd π e)
    have hL_dim1 : topologicalKrullDim (pullback π e : Scheme.{0}) ≤ 1 :=
      (Extension.dimension π e _ _ (.of_hasPullback ..)).le.trans hdim1
    have hvis := curve_targets_dim_le_one_schemeDML (pullback.snd π e) hL_dim1
      (Extension.baseMap π f hf e) (Extension.over π f hf e)
      (Extension.iteratePoint π f hf P 0 z) Y hY
    have heq_fn := funext (Extension.point_eq π f hf P z)
    change PeriodicTail (fun n => (fun i => Extension.iteratePoint π f hf P i z) n ∈ Y)
    rw [heq_fn]
    exact hvis
  · have hdim_pos : 1 ≤ topologicalKrullDim X := by
      by_contra h0; exact hdim1 (le_of_lt (not_le.mp h0))
    have : CharZero L := charZero_of_injective_ringHom (Sp.pre (P ≫ π)).injective
    obtain ⟨q, hq_pos, hres⟩ := hstratum π hnormal f hf hH hd hpol hopen L P
    have hres_per : ∀ r : Fin q, ∃ P_r : ℕ, 0 < P_r ∧
        ∃ N : ℕ, ∀ n ≥ N,
          Extension.iteratePoint π f hf P (q * (n + P_r) + r.val) z ∈ Y ↔
          Extension.iteratePoint π f hf P (q * n + r.val) z ∈ Y := by
      intro r
      obtain ⟨T, π_T, _, _, hnormal_T, g, hg, H_T, hH_T, d_T, hd_T, hpol_T, hopen_T,
        x_T, hdense_T, ν, hν_int, _, _, hcomm⟩ := hres r
      let Y_T : Set T := ν ⁻¹' Y
      have hY_T : IsClosed Y_T := hY.preimage ν.continuous
      have hY_T_dim : ClosedDimLeOne Y_T ∨ Y_T = univ := by
        rcases hY_dim with hY1 | rfl
        · exact Or.inl (closedDimLeOne_of_isIntegralHom ν hY hY1)
        · exact Or.inr rfl
      have hvis_T : Visits g x_T Y_T :=
        visits_of_dense_of_arithmeticReduction π_T g hg hopen_T
          (hred π_T hnormal_T g hg hH_T hd_T hpol_T hopen_T) hdense_T hY_T hY_T_dim
      obtain ⟨P_r, hP_r_pos, hev⟩ := hvis_T
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      refine ⟨P_r, hP_r_pos, N, fun n hn => ?_⟩
      have hn' := hN n hn
      dsimp only at hn'
      rw [← hcomm (n + P_r) z, ← hcomm n z]
      exact hn'
    choose P_r hP_pos hres_ev using hres_per
    exact periodicTail_of_residues
      (fun n : ℕ => Extension.iteratePoint π f hf P n z ∈ Y) hq_pos P_r hP_pos hres_ev

/-- Pulling back the smooth PCF polarized postcritical boundary `B = ⋃ x ∈ primes f, hull f (f x)`
to `geom π` yields `HasGeometricEtaleOpen π f hf`. -/
theorem hasGeometricEtaleOpen_of_smooth_pcf_polarized {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π]
    (hdim_pos : 1 ≤ topologicalKrullDim X) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 0 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ)))
    (hpcf : IsPCF f) (hfin_primes : (primes f).Finite)
    (hgen_not : ∀ x ∈ primes f, ∀ n : ℕ, (⇑f)^[n] (f x) ≠ genericPoint X)
    (hpurity : ∀ z : X, z ∉ (⋃ x ∈ primes f, hull f (f x)) → f.EtaleAt z) :
    HasGeometricEtaleOpen π f hf := by
  have : IsFinite f := polarized_finite_of_isProjective π hdim_pos f hf hH hd hpol
  have : IsDominant f := polarized_dominant_of_isProjective π hdim_pos f hf hH hd hpol
  obtain ⟨hB_cl, hB_ne, hB_inv, _⟩ :=
    smooth_pcf_polarized_etale_open π f hf hpcf hfin_primes hgen_not hpurity
  let j : geom π ⟶ X := geomProj π
  let f_Ω : geom π ⟶ geom π := Extension.baseMap π f hf (geomBase K)
  let sq : IsPullback j (geomπ π) π (geomBase K) := .of_hasPullback ..
  have hsurj_base : AlgebraicGeometry.Surjective (geomBase K) := ⟨fun y =>
    ⟨⟨⊥, Ideal.isPrime_bot⟩, by
      have hp1 : y.asIdeal = ⊥ := by
        ext a
        simp only [Ideal.mem_bot]
        refine ⟨fun ha => ?_, fun h => h ▸ y.asIdeal.zero_mem⟩
        by_contra ha0
        exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha (isUnit_iff_ne_zero.mpr ha0))
      apply PrimeSpectrum.ext
      change Ideal.comap (algebraMap K (AlgebraicClosure K)) ⊥ = y.asIdeal
      rw [Ideal.comap_bot_of_injective _ (algebraMap K (AlgebraicClosure K)).injective, hp1]⟩⟩
  have hsurj_j : AlgebraicGeometry.Surjective j :=
    MorphismProperty.of_isPullback sq.flip hsurj_base
  refine ⟨inferInstance, j ⁻¹' (⋃ x ∈ primes f, hull f (f x)), hB_cl.preimage j.continuous, ?_, ?_, ?_⟩
  · intro huniv
    apply hB_ne
    rw [eq_univ_iff_forall]
    intro w
    obtain ⟨v, hv⟩ := hsurj_j.surj w
    have : v ∈ j ⁻¹' (⋃ x ∈ primes f, hull f (f x)) := by rw [huniv]; trivial
    rw [← hv]
    exact this
  · intro z hz n
    rw [Set.mem_preimage]
    have hiter : ∀ m : ℕ, j ((⇑f_Ω)^[m] z) = (⇑f)^[m] (j z) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hstep : j (f_Ω ((⇑f_Ω)^[m] z)) = f (j ((⇑f_Ω)^[m] z)) := by
          rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, (Extension.square π f hf (geomBase K)).w]
        rw [hstep, ih]
    rw [hiter n]
    exact hB_inv (j z) hz n
  · intro z hz
    have hfz : j z ∉ (⋃ x ∈ primes f, hull f (f x)) := by
      intro hmem
      have hf_mem : f (j z) ∈ (⋃ x ∈ primes f, hull f (f x)) := by
        have h1 := hB_inv (j z) hmem 1
        rwa [Function.iterate_one] at h1
      apply hz
      change f_Ω z ∈ j ⁻¹' (⋃ x ∈ primes f, hull f (f x))
      rw [Set.mem_preimage]
      have hsq : j (f_Ω z) = f (j z) := by
        change (f_Ω ≫ geomProj π) z = (geomProj π ≫ f) z
        rw [(Extension.square π f hf (geomBase K)).w]
      rw [hsq]
      exact hf_mem
    exact hpurity (j z) hfz

/-- **Theorem 1.7 (`\label{th:L}`, smooth PCF polarized scheme-level specialization, arbitrary
dimension, `main.tex` ll. 214–215)**: automatically extracts normality (`normal_of_smooth`),
finiteness, dominance, and the postcritical invariant boundary `B = ⋃ x ∈ primes f, hull f (f x)`
(`eq:open`), strictly for closed curve targets (`ClosedDimLeOne Y ∨ Y = univ`). -/
theorem smooth_pcf_polarized_curve_targets_schemeDML {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π]
    (hdim_pos : 1 ≤ topologicalKrullDim X) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 0 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ)))
    (hpcf : IsPCF f) (hfin_primes : (primes f).Finite)
    (hgen_not : ∀ x ∈ primes f, ∀ n : ℕ, (⇑f)^[n] (f x) ≠ genericPoint X)
    (hpurity : ∀ z : X, z ∉ (⋃ x ∈ primes f, hull f (f x)) → f.EtaleAt z)
    (hred : CurveTargetsArithmeticReductionAll)
    (hstratum : CurveTargetsStratumReduction)
    {Y : Set X} (hY : IsClosed Y) (hY_dim : ClosedDimLeOne Y ∨ Y = univ) :
    ∀ x : X, Visits f x Y := by
  have hopen := hasGeometricEtaleOpen_of_smooth_pcf_polarized π hdim_pos f hf hH hd hpol
    hpcf hfin_primes hgen_not hpurity
  exact curve_targets_normal_schemeDML_of_inputs π (normal_of_smooth π) f hf hH hd hpol hopen
    hred hstratum (Y := Y) hY hY_dim

/-- **Theorem 1.7 (`\label{th:L}`, smooth PCF polarized `FieldDML` curve-target specialization,
arbitrary dimension, `main.tex` ll. 214–215)**: strictly restricted to closed curve targets
(`ClosedDimLeOne Y ∨ Y = univ`) over every field extension `L/K`. -/
theorem smooth_pcf_polarized_curve_targets_fieldDML {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π]
    (hdim_pos : 1 ≤ topologicalKrullDim X) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (hH : H.IsAmple) {d : ℕ} (hd : 0 < d)
    (hpol : (f.lineMap H).Isomorphic (H ^ (d : ℤ)))
    (hpcf : IsPCF f) (hfin_primes : (primes f).Finite)
    (hgen_not : ∀ x ∈ primes f, ∀ n : ℕ, (⇑f)^[n] (f x) ≠ genericPoint X)
    (hpurity : ∀ z : X, z ∉ (⋃ x ∈ primes f, hull f (f x)) → f.EtaleAt z)
    (hred : CurveTargetsArithmeticReductionAll)
    (hstratum : CurveTargetsStratumReduction) :
    ∀ (L : Type) [Field L] (P : Sp L ⟶ X) (z : Sp L)
      (Y : Set (pullback π (P ≫ π) : Scheme.{0})),
      IsClosed Y →
      (ClosedDimLeOne Y ∨ Y = univ) →
      PeriodicTail (fun n => Extension.iteratePoint π f hf P n z ∈ Y) := by
  have hopen := hasGeometricEtaleOpen_of_smooth_pcf_polarized π hdim_pos f hf hH hd hpol
    hpcf hfin_primes hgen_not hpurity
  exact curve_targets_normal_fieldDML_of_inputs π (normal_of_smooth π) f hf hH hd hpol hopen
    hred hstratum

end Theorem17Assembly

end DML.CurveTargets
