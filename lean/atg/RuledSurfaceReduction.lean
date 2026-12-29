import MinimalSurfaceReduction
import SmoothProjectiveSurfaceDML
import RulingTwoIterates
import RelativeNumericalBasis
import RelativeCanonicalCoordinates
import RelativeCanonicalAction
import RuledPolarizationCanonical
import UnequalDegreeProductAll
import EtaleP1ProductAll
import ProductPCFCriterion
import P1PairFieldAll
import RuledProductFieldDML
import RuledPCFFiniteZero
import RuledP1InfiniteZero
import RuledP1Alternative
import EllipticRuledFiniteDML
import ZeroCanonicalTrivialization
import TrivialCoverRefinement
import EllipticRuledLiftDML
import EllipticRuledUnequalLift
import CanonicalCurveEtale
import RuledFibreDegreeOne
import NegativeSectionUnique
import NegativeRuling
import NegativeSectionNumeric
import NegativeSectionP1
import RelativeTwistClass
import RelativeAmpleGap
import CurveP1EtaleModel
import P1FieldChangeDegree
import P1GeometricIntegral
import ProductGeometricIntegral

/-! # §10 Ruled Surfaces and Products of Curves (`RuledSurfaceReduction`) -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace DML.Ruled

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order TopologicalSpace
open Filter IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification DML.Extension DML.Numeric DML.Picard DML.Product DML.ProjectivePlane

attribute [local instance] Line.integral_source

/-! ## Part 1: Base endomorphisms, iterates, ampleness, and weight invariance -/

theorem curve_endomorphism_finite_dominant {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {B : Scheme.{0}} [AlgebraicGeometry.IsIntegral B]
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (b : B ⟶ B) (hb : b ≫ ρ = ρ) (hsurj : AlgebraicGeometry.Surjective b) :
    IsFinite b ∧ IsDominant b := by
  have := IsProjective.isProper ρ
  have : IsProper (b ≫ ρ) := by rw [hb]; exact IsProjective.isProper ρ
  have : IsProper b := IsProper.of_comp b ρ
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType ρ
  have := LocallyOfFiniteType.jacobsonSpace ρ
  exact ⟨dominant_curve_finite ρ (dim_curve w) ρ (dim_curve w) b hb, ⟨hsurj.surj.denseRange⟩⟩
theorem schemeDML_of_iterate {X : Scheme.{0}} (g : X ⟶ X) {k : ℕ} (hk : 0 < k)
    (h : SchemeDML (morphismIterate g k)) : SchemeDML g := by
  intro x Y hY
  refine PeriodicTail.of_classes hk (fun i => ?_)
  obtain ⟨p, hp, hper⟩ := h ((fun u => g u)^[i.val] x) Y hY
  refine ⟨p, hp, ?_⟩
  filter_upwards [hper] with n hn
  have hshift (q : ℕ) : (fun u => morphismIterate g k u)^[q] ((fun u => g u)^[i.val] x) =
      (fun u => g u)^[k * q + i.val] x := by
    induction q with
    | zero => simp
    | succ q ihq =>
      rw [Function.iterate_succ_apply', ihq, iterate_apply, Nat.mul_succ, Nat.add_right_comm,
        Nat.add_comm (k * q + i.val) k]
      exact (Function.iterate_add_apply (fun u => g u) k (k * q + i.val) x).symm
  simpa only [hshift] using hn
theorem fieldDML_of_iterate {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (f : X ⟶ X) (hf : f ≫ π = π) {k : ℕ} (hk : 0 < k)
    (h : FieldDML π (morphismIterate f k) (iterate_over f π hf k)) : FieldDML π f hf := by
  apply FieldDML.of_extension
  intro L _ e
  have h1 := FieldDML.scheme_change (.of_hasPullback π e)
    (Extension.over π (morphismIterate f k) (iterate_over f π hf k) e)
    (Extension.square π (morphismIterate f k) (iterate_over f π hf k) e).w.symm h
  rw [baseMap_iterate π f hf e k] at h1
  exact schemeDML_of_iterate (Extension.baseMap π f hf e) hk h1
theorem ruled_positive_genus_no_expanding_base {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {B : Scheme.{0}} [AlgebraicGeometry.IsIntegral B]
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1) (hpos : 0 < degree (canonical ρ))
    (b : B ⟶ B) [IsFinite b] [IsDominant b] (hb : b ≫ ρ = ρ) : coverDegree b ≤ 1 ∧ IsIso b := by
  have := w.smooth
  have hle : coverDegree b ≤ 1 := by
    by_contra hgt
    have hineq := curve_canonical_inequality ρ w ρ w b hb
    have hmul : (2 : ℤ) * degree (canonical ρ) ≤ (coverDegree b : ℤ) * degree (canonical ρ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ coverDegree b by omega)) hpos.le
    linarith
  exact ⟨hle, degree_one_iso (normal_of_smooth ρ) b hle⟩
theorem ruled_degree_zero_twist_ampleness {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral B]
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) {H : X.Line} (hH : H.IsAmple) {M : B.Line} (hM : degree M = 0) :
    (H * p.lineMap M).IsAmple := by
  obtain ⟨B₀, hB₀⟩ := IsProjective.exists_isAmple ρ
  obtain ⟨m, hm, hL⟩ := ((eventually_gt_atTop 0).and
    (hH.eventually_isAmple_mul ((p.lineMap B₀)⁻¹))).exists
  let L := H ^ m * (p.lineMap B₀)⁻¹
  have hdeg : degree (B₀ * M ^ m) = degree B₀ := by
    rw [degree_mul ρ (dim_curve w), Numeric.power_degree ρ (dim_curve w), hM, mul_zero, add_zero]
  have hQ := positive_curve_line_ample ρ w (hdeg.symm ▸ ample_degree_pos w hB₀)
  have heq : (H * p.lineMap M) ^ m = L * p.lineMap (B₀ * M ^ m) := by
    dsimp only [L]; rw [mul_pow, ← map_pow, mul_assoc]; congr 1; rw [map_mul, inv_mul_cancel_left]
  exact (isAmple_pow_iff hm).mp (heq ▸ ample_mul_pull_ample p hL hQ)
theorem ruled_weight_mul_pull_zero_degree {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) (L : X.Line) {M : B.Line} (hM : degree M = 0) {z : X} (hz : Order.height z = 1) :
    weight (L * p.lineMap M) z = weight L z := by
  have := IsProjective.isProper ρ; have := QuasiCompact.compactSpace_of_compactSpace ρ
  obtain ⟨b, _, hb⟩ := isClosed_univ.exists_closed_singleton
    (Set.univ_nonempty : (Set.univ : Set B).Nonempty)
  rw [weight_mul_prime π hz, pulled_degree_multiple π ρ w p hb M hz, hM, zero_mul, add_zero]

/-! ## Part 2: §10.1 The two degrees (`lem:degrees`) and negative section invariants -/

section TwoDegrees

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
  {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
  (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
  (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
  (p : X ⟶ B) [Smooth p] [IsProjective p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
  (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 B)
  (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅ ProjectiveLine (Sp B.Fn))
  (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))

include dim w hp hs he in
theorem ruled_factor_after_one_or_two (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π) :
    (∃ (b : B ⟶ B) (_ : IsFinite b) (_ : IsDominant b), b ≫ ρ = ρ ∧ f ≫ p = p ≫ b) ∨
    (∃ (b : B ⟶ B) (_ : IsFinite b) (_ : IsDominant b), b ≫ ρ = ρ ∧ (f ≫ f) ≫ p = p ≫ b) := by
  have := IsProjective.isProper p; have := IsProjective.isProper π
  have : IsProper (f ≫ π) := by rw [hf]; exact IsProjective.isProper π
  have : IsProper f := IsProper.of_comp f π
  have hsurj_f : AlgebraicGeometry.Surjective f :=
    ⟨range_eq_univ.mp (f.isClosedMap.isClosed_range.closure_eq.symm.trans ‹IsDominant f›.denseRange.closure_eq)⟩
  have hsurj_p : AlgebraicGeometry.Surjective p := geometrically_integral_surjective p
  have hbase_surj (g : X ⟶ X) (hg : AlgebraicGeometry.Surjective g) (b : B ⟶ B) (hgb : g ≫ p = p ≫ b) :
      AlgebraicGeometry.Surjective b :=
    ⟨fun y => let ⟨x, hx⟩ := hsurj_p.surj y; let ⟨x', hx'⟩ := hg.surj x
              ⟨p x', by have h1 := congrArg (fun φ : X ⟶ B => φ x') hgb
                        simp only [Scheme.Hom.comp_apply, hx', hx] at h1; exact h1.symm⟩⟩
  rcases ruling_factor_after_one_or_two π dim ρ w p hp s hs e he f hf with ⟨b, hb, hfb⟩ | ⟨b, hb, hfb⟩
  · obtain ⟨hfin, hdom⟩ := curve_endomorphism_finite_dominant ρ w b hb (hbase_surj f hsurj_f b hfb)
    exact Or.inl ⟨b, hfin, hdom, hb, hfb⟩
  · have hsurj_ff : AlgebraicGeometry.Surjective (f ≫ f) :=
      ⟨fun x => let ⟨y, hy⟩ := hsurj_f.surj x; let ⟨z, hz⟩ := hsurj_f.surj y
                ⟨z, by simp only [Scheme.Hom.comp_apply, hz, hy]⟩⟩
    obtain ⟨hfin, hdom⟩ := curve_endomorphism_finite_dominant ρ w b hb (hbase_surj (f ≫ f) hsurj_ff b hfb)
    exact Or.inr ⟨b, hfin, hdom, hb, hfb⟩

set_option maxHeartbeats 800000 in
omit [CharZero K] [Smooth p] [IsProjective p] [GeometricallyIntegral p] hp [IsClosedImmersion s] hs he in
include dim w in
private theorem ruled_two_degrees_can_scale {y : B} (hy : IsClosed {y})
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (b : B ⟶ B) [IsFinite b] [IsDominant b] [Flat b] (hb : b ≫ ρ = ρ) (hc : f ≫ p = p ≫ b)
    [AlgebraicGeometry.IsIntegral (pullback p b : Scheme)]
    [IsDominant (fibrationLift p f b hc)]
    (ha : 0 < coverDegree b)
    (hprod : coverDegree f = coverDegree b * coverDegree (fibrationLift p f b hc))
    (hLF : intersection π dim (canonical p) (p.lineMap (cartierLine (incl y).ker)) = -2)
    {b_act : ℤ} (hact : ∀ z : X, Order.height z = 1 →
      weight (f.lineMap (canonical p)) z = b_act * weight (canonical p) z) :
    (b_act : ℤ) = (coverDegree (fibrationLift p f b hc) : ℤ) := by
  have := IsProjective.isProper ρ; have := QuasiCompact.compactSpace_of_compactSpace ρ
  let F := p.lineMap (cartierLine (incl y).ker)
  have hFn (z : X) (hz : Order.height z = 1) :
      weight (f.lineMap F) z = (coverDegree b : ℤ) * weight F z := by
    have hcomp : f.lineMap (p.lineMap (cartierLine (incl y).ker)) =
        p.lineMap (b.lineMap (cartierLine (incl y).ker)) := by
      change (f.lineMap.comp p.lineMap) _ = (p.lineMap.comp b.lineMap) _
      rw [← Scheme.Hom.comp_lineMap, ← Scheme.Hom.comp_lineMap, hc]
    have hdg : degree (b.lineMap (cartierLine (incl y).ker)) = (coverDegree b : ℤ) := by
      rw [flat_projection ρ (dim_curve w) ρ (dim_curve w) b hb,
        closed_point_degree ρ w (dim_curve w) y hy, mul_one]
    dsimp only [F]; rw [hcomp, pulled_degree_multiple π ρ w p hy _ hz, hdg]
  have hproj := intersection_projection_formula π dim f hf (canonical p) F
  have hh : intersection π dim (f.lineMap (canonical p)) (f.lineMap F) =
      (coverDegree b : ℤ) * intersection π dim (f.lineMap (canonical p)) F := by
    rw [intersection_numeric π dim (f.lineMap F) (F ^ (coverDegree b : ℤ)) (f.lineMap (canonical p))
      (fun z hz => by rw [weight_zpow_prime π hz, hFn z hz]),
      intersection_zpow π dim (f.lineMap (canonical p)) F]
  have hactF : intersection π dim (f.lineMap (canonical p)) F =
      (b_act : ℤ) * intersection π dim (canonical p) F := by
    rw [intersection_comm π dim (f.lineMap (canonical p)) F,
      intersection_numeric π dim (f.lineMap (canonical p)) ((canonical p) ^ b_act) F
        (fun z hz => by rw [weight_zpow_prime π hz, hact z hz]),
      intersection_zpow π dim F (canonical p) b_act, intersection_comm π dim F (canonical p)]
  rw [hh, hactF, hLF, hprod, Nat.cast_mul, mul_assoc] at hproj
  exact mul_right_cancel₀ (by norm_num : (-2 : ℤ) ≠ 0)
    (mul_left_cancel₀ (by exact_mod_cast ha.ne' : (coverDegree b : ℤ) ≠ 0) hproj)

set_option maxHeartbeats 800000 in
include dim w hp hs he in
theorem ruled_two_degrees {y : B} (hy : IsClosed {y})
    (hF : ∀ i : Sp K ⟶ B, i ≫ ρ = 𝟙 _ →
      ∃ e : (pullback p i : Scheme) ≅ source K, e.hom ≫ lineBase K = pullback.snd p i)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (b : B ⟶ B) [IsFinite b] [IsDominant b] (hb : b ≫ ρ = ρ) (hc : f ≫ p = p ≫ b) :
    0 < coverDegree b ∧
    (∃ b_rel : ℕ, 0 < b_rel ∧ coverDegree f = coverDegree b * b_rel ∧
      (∀ z : X, Order.height z = 1 →
        weight (f.lineMap (p.lineMap (cartierLine (incl y).ker))) z =
          (coverDegree b : ℤ) * weight (p.lineMap (cartierLine (incl y).ker)) z) ∧
      (∀ z : X, Order.height z = 1 →
        weight (f.lineMap (canonical p)) z = (b_rel : ℤ) * weight (canonical p) z)) := by
  classical
  have := IsProjective.isProper ρ; have := LocallyOfFiniteType.isLocallyNoetherian ρ
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := QuasiCompact.compactSpace_of_compactSpace ρ; have := w.smooth
  have : IsDominant p := ⟨(show Function.Surjective (⇑p) from fun u =>
    ⟨s u, by rw [← Scheme.Hom.comp_apply, hs]; rfl⟩).denseRange⟩
  have : IsDominant (fibrationLift p f b hc) :=
    ⟨(fibration_lift_surjective π dim ρ w p hp f b hc).surj.denseRange⟩
  have : AlgebraicGeometry.IsIntegral (pullback p b : Scheme) := inferInstance
  have : AlgebraicGeometry.IsIntegral (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) := inferInstance
  obtain ⟨hx, hr⟩ := section_prime_data ρ w s
  let i := pointOfClosedPoint ρ y hy
  have hi : i ≫ ρ = 𝟙 _ := pointOfClosedPoint_comp ..
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  obtain ⟨ei, hei⟩ := hF i hi
  have hrel (L : X.Line) : ∃ (m : ℤ) (N : B.Line),
      ((primeLine (s (genericPoint B))) ^ m * p.lineMap N).Isomorphic L := by
    obtain ⟨N, m, hL⟩ := relative_picard_of_p1 π dim ρ w p hp s hs hx hr e he L; exact ⟨m, N, hL⟩
  have ha : 0 < coverDegree b := finite_cover_degree_pos b
  have hprod : coverDegree f = coverDegree b * coverDegree (fibrationLift p f b hc) :=
    (actual_degree_product π dim ρ w p hp f b hc).trans (Nat.mul_comm _ _)
  have hb_rel : 0 < coverDegree (fibrationLift p f b hc) :=
    Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hprod; have := finite_cover_degree_pos f; omega)
  have hLF : intersection π dim (canonical p) (p.lineMap (cartierLine (incl y).ker)) = -2 :=
    (relative_canonical_coordinates π dim ρ w p hp s hs hx hr hy i ei hei hrel).2.2
  obtain ⟨b_act, _, hact⟩ :=
    relative_canonical_action π dim ρ w p hp s hs hx hr hy i ei hei f hf b hb hc hrel
  have : Flat b := b.flat_of_smooth_lqf ρ ρ (fun _ => by rw [w.rdim, w.rdim])
  have hb_eq := ruled_two_degrees_can_scale (K := K) π dim ρ w p hy f hf b hb hc ha hprod hLF hact
  have hFn (z : X) (hz : Order.height z = 1) :
      weight (f.lineMap (p.lineMap (cartierLine (incl y).ker))) z =
        (coverDegree b : ℤ) * weight (p.lineMap (cartierLine (incl y).ker)) z := by
    have hcomp : f.lineMap (p.lineMap (cartierLine (incl y).ker)) =
        p.lineMap (b.lineMap (cartierLine (incl y).ker)) := by
      change (f.lineMap.comp p.lineMap) _ = (p.lineMap.comp b.lineMap) _
      rw [← Scheme.Hom.comp_lineMap, ← Scheme.Hom.comp_lineMap, hc]
    have hdg : degree (b.lineMap (cartierLine (incl y).ker)) = (coverDegree b : ℤ) := by
      rw [flat_projection ρ (dim_curve w) ρ (dim_curve w) b hb,
        closed_point_degree ρ w (dim_curve w) y hy, mul_one]
    rw [hcomp, pulled_degree_multiple π ρ w p hy _ hz, hdg]
  exact ⟨ha, ⟨coverDegree (fibrationLift p f b hc), hb_rel, hprod, hFn, fun z hz => by rw [hact z hz, hb_eq]⟩⟩
include dim w hp hs he in
theorem ruled_numerically_polarized_degrees
    (hF : ∀ i : Sp K ⟶ B, i ≫ ρ = 𝟙 _ →
      ∃ e : (pullback p i : Scheme) ≅ source K, e.hom ≫ lineBase K = pullback.snd p i)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (b : B ⟶ B) [IsFinite b] [IsDominant b] (hb : b ≫ ρ = ρ) (hc : f ≫ p = p ≫ b)
    {d : ℕ} (hd : 0 < d)
    (hnum : ∀ L : X.Line, numClass (f.lineMap L) = (d : ℝ) • numClass L) :
    coverDegree b = d ∧ coverDegree f = d ^ 2 ∧
      (∃ b_rel : ℕ, b_rel = d ∧ coverDegree f = coverDegree b * b_rel) := by
  classical
  have := IsProjective.isProper ρ; have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian ρ; have := QuasiCompact.compactSpace_of_compactSpace ρ
  obtain ⟨y, _, hy⟩ := isClosed_univ.exists_closed_singleton
    (Set.univ_nonempty : (Set.univ : Set B).Nonempty)
  obtain ⟨_, ⟨b_rel, _, hprod, hFn, _⟩⟩ :=
    ruled_two_degrees π dim ρ w p hp s hs e he hy hF f hf b hb hc
  have : IsDominant p := ⟨(show Function.Surjective (⇑p) from fun u =>
    ⟨s u, by rw [← Scheme.Hom.comp_apply, hs]; rfl⟩).denseRange⟩
  obtain ⟨hx, hr⟩ := section_prime_data ρ w s
  let S := primeLine (s (genericPoint B)); let F := p.lineMap (cartierLine (incl y).ker)
  have hFS : intersection π dim F S = 1 :=
    (intersection_comm π dim F S).trans
      (fibre_section_intersection π dim ρ w (dim_curve w) p hp s hs hx hr y hy)
  have hFS_fF : intersection π dim (f.lineMap F) S = (coverDegree b : ℤ) := by
    rw [intersection_comm π dim (f.lineMap F) S,
      intersection_numeric π dim (f.lineMap F) (F ^ (coverDegree b : ℤ)) S
        (fun z hz => by rw [weight_zpow_prime π hz, hFn z hz]),
      intersection_zpow π dim S F, intersection_comm π dim S F, hFS, mul_one]
  have hFS_real : (intersection π dim (f.lineMap F) S : ℝ) = (d : ℝ) * (intersection π dim F S : ℝ) := by
    rw [← DML.HodgeIndex.intersectionBilinear_numClass π dim (f.lineMap F) S, hnum F,
      map_smul, LinearMap.smul_apply, smul_eq_mul, DML.HodgeIndex.intersectionBilinear_numClass π dim F S]
  have ha_eq : coverDegree b = d := by
    rw [hFS_fF, hFS, Int.cast_natCast, Int.cast_one, mul_one] at hFS_real; exact_mod_cast hFS_real
  obtain ⟨H, hH⟩ := IsProjective.exists_isAmple π
  have hSS_pos : (0 : ℤ) < intersection π dim H H := ample_intersection_pos π dim hH
  have hHH_proj := intersection_projection_formula π dim f hf H H
  have hHH_real : (intersection π dim (f.lineMap H) (f.lineMap H) : ℝ) =
      ((d : ℝ) ^ 2) * (intersection π dim H H : ℝ) := by
    rw [← DML.HodgeIndex.intersectionBilinear_numClass π dim (f.lineMap H) (f.lineMap H),
      hnum H, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      DML.HodgeIndex.intersectionBilinear_numClass π dim H H]; ring
  rw [hHH_proj, Int.cast_mul, Int.cast_natCast] at hHH_real
  have hf_real : (coverDegree f : ℝ) = (d : ℝ) ^ 2 := mul_right_cancel₀
    (by exact_mod_cast hSS_pos.ne' : (intersection π dim H H : ℝ) ≠ 0)
    (show (coverDegree f : ℝ) * (intersection π dim H H : ℝ) =
      (d : ℝ) ^ 2 * (intersection π dim H H : ℝ) by linarith)
  have hf_eq : coverDegree f = d ^ 2 := by exact_mod_cast hf_real
  exact ⟨ha_eq, hf_eq, b_rel, by rw [ha_eq, hf_eq] at hprod; exact Nat.eq_of_mul_eq_mul_left hd (by linarith), hprod⟩

omit s hs in
include dim w hp he in
theorem ruled_negative_section_invariants (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (hdeg : 1 < coverDegree f) {z : X} (hz : z ∈ NegativePrime X) :
    (∃ s' : B ⟶ X, IsClosedImmersion s' ∧ s' ≫ p = 𝟙 B ∧ s' (genericPoint B) = z) ∧
    (∀ z' : X, z' ∈ NegativePrime X → z' = z) ∧ f z = z ∧ (⇑f) ⁻¹' {z} = {z} ∧
    (∃ (b : B ⟶ B) (_ : IsFinite b) (hbdom : IsDominant b), b ≫ ρ = ρ ∧ f ≫ p = p ≫ b ∧
      ∃ d : ℕ, 1 < d ∧ coverDegree f = d ^ 2 ∧ @coverDegree B B _ _ b hbdom = d ∧
        (f.lineMap (primeLine z)).Isomorphic ((primeLine z) ^ d) ∧
        ∀ L : X.Line, ∃ N : B.Line, degree N = 0 ∧
          (f.lineMap L).Isomorphic (L ^ d * p.lineMap N)) := by
  have := IsProjective.isProper π; have := IsProjective.isProper ρ
  have := IsProjective.isProper p; have := LocallyOfFiniteType.isLocallyNoetherian ρ
  obtain ⟨s', hs'ci, hs'sec, hs'z⟩ := negative_prime_is_section π dim ρ w p hp e he hz.1 hz.2
  have : IsClosedImmersion s' := hs'ci
  obtain ⟨hfix, hpre⟩ := negative_prime_total_invariant_on_ruling π dim ρ w p hp e he f hf hz
  obtain ⟨b, hbfin, hbdom, hb, hc⟩ :=
    negative_ruling_preserved π dim ρ w p hp s' hs'sec e he f hf (hs'z.symm ▸ hz.2)
  have : IsFinite b := hbfin; have : IsDominant b := hbdom
  obtain ⟨d, hd, hdf, hdb, htwist⟩ :=
    negative_section_numeric_twist π dim ρ w p hp s' hs'sec e he f hf b hc hb hdeg
      (by rw [hs'z]; exact hpre) (by rw [hs'z]; exact hz.2)
  obtain ⟨_, _, _, hS0, hbn⟩ :=
    negative_section_degree π ρ w dim p s' hs'sec hp f b hc hb
      (by rw [hs'z]; exact hpre) (by rw [hs'z]; exact hz.2)
  rw [hs'z] at hS0; subst hbn; rw [hdb] at hS0
  exact ⟨⟨s', hs'ci, hs'sec, hs'z⟩,
    fun z' hz' => negative_prime_unique_on_ruling π dim ρ w p hp e he hz' hz,
    hfix, hpre, b, hbfin, hbdom, hb, hc, d, hd, hdf, hdb, hS0, htwist⟩

end TwoDegrees

/-! ## Part 3: §10.1 Numerical polarization to line-bundle polarization (`lem:pic`) -/

/-- External input for `lem:pic` over an elliptic base (`main.tex` lines 1856–1863). -/
def EllipticPic0DifferenceSurjective : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (B : Scheme.{0}) [AlgebraicGeometry.IsIntegral B]
    (ρ : B ⟶ Sp K) [IsProjective ρ] (_ : SmoothN ρ 1), degree (canonical ρ) = 0 →
    ∀ (b : B ⟶ B) [IsFinite b] [IsDominant b] (_ : b ≫ ρ = ρ) {d : ℕ}, 1 < d → coverDegree b = d →
      ∀ N : B.Line, degree N = 0 →
        ∃ M : B.Line, degree M = 0 ∧ (M ^ d * (b.lineMap M)⁻¹).Isomorphic N

/-- **§10.1 (`lem:pic`, elliptic base)**. -/
theorem ruled_elliptic_polarization_of_pic0 (hpic0 : EllipticPic0DifferenceSurjective)
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (hcan : degree (canonical ρ) = 0) (p : X ⟶ B)
    (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (b : B ⟶ B) [IsFinite b] [IsDominant b] (hb : b ≫ ρ = ρ) (hc : f ≫ p = p ≫ b)
    {d : ℕ} (hd : 1 < d) (hdb : coverDegree b = d)
    (htwist : ∀ L : X.Line, ∃ N : B.Line, degree N = 0 ∧
      (f.lineMap L).Isomorphic (L ^ d * p.lineMap N)) {H : X.Line} (hH : H.IsAmple) :
    ∃ M : B.Line, degree M = 0 ∧ ((H * p.lineMap M).IsAmple) ∧
      (∀ z : X, Order.height z = 1 → weight (H * p.lineMap M) z = weight H z) ∧
      (f.lineMap (H * p.lineMap M)).Isomorphic ((H * p.lineMap M) ^ d) := by
  obtain ⟨N, hNdeg, hNiso⟩ := htwist H
  obtain ⟨M, hMdeg, hMiso⟩ := hpic0 K B ρ w hcan b hb hd hdb N hNdeg
  have hcomm : f.lineMap (p.lineMap M) = p.lineMap (b.lineMap M) := by
    change (f.lineMap.comp p.lineMap) M = (p.lineMap.comp b.lineMap) M
    rw [← Scheme.Hom.comp_lineMap, ← Scheme.Hom.comp_lineMap, hc]
  have hNM : (N * b.lineMap M).Isomorphic (M ^ d) := by
    have h := (hMiso.mul (LineBundle.Isomorphic.refl (b.lineMap M))).symm
    rwa [mul_assoc, inv_mul_cancel, mul_one] at h
  have hpol : (f.lineMap (H * p.lineMap M)).Isomorphic ((H * p.lineMap M) ^ d) := by
    have h1 : (f.lineMap (H * p.lineMap M)).Isomorphic
        ((H ^ d * p.lineMap N) * p.lineMap (b.lineMap M)) := by
      rw [map_mul, hcomm]; exact hNiso.mul (LineBundle.Isomorphic.refl _)
    have h2 : ((H ^ d * p.lineMap N) * p.lineMap (b.lineMap M)).Isomorphic
        (H ^ d * p.lineMap (N * b.lineMap M)) := by rw [mul_assoc, ← map_mul]
    have h3 := (LineBundle.Isomorphic.refl (H ^ d)).mul (hNM.pull p)
    have h4 : (H ^ d * p.lineMap (M ^ d)).Isomorphic ((H * p.lineMap M) ^ d) := by
      rw [mul_pow, ← map_pow]
    exact ((h1.trans h2).trans h3).trans h4
  exact ⟨M, hMdeg, ruled_degree_zero_twist_ampleness ρ w p hH hMdeg,
    fun z hz => ruled_weight_mul_pull_zero_degree π ρ w p H hMdeg hz, hpol⟩

/-! ## Part 4: §10.2 Products of curves (`lem:unequal`, Xie–Yang, `cor:prod`, `B = ℙ¹`) -/

/-- **§10.2 (`lem:unequal`, Xie–Yang, unconditional over any char-0 field `K`)**. -/
theorem unequal_degree_product_dml {K : Type} [Field K] [CharZero K]
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) [IsProjective π] [IsProjective ρ]
    [Smooth π] [Smooth ρ] [GeometricallyIntegral π] [GeometricallyIntegral ρ]
    (w : SmoothN π 1) (w' : SmoothN ρ 1)
    (u : X ⟶ X) [IsFinite u] [IsDominant u] (v : Y ⟶ Y) [IsFinite v] [IsDominant v]
    (hu : u ≫ π = π) (hv : v ≫ ρ = ρ) (hab : coverDegree u ≠ coverDegree v) :
    FieldDML (pullback.fst π ρ ≫ π) (productMap π ρ u v hu hv) (by
      dsimp [productMap]; rw [Category.assoc, ← Category.assoc (rightMap π ρ v hv), right_fst,
        ← Category.assoc, left_fst, Category.assoc, hu]) :=
  unequal_degree_product_field_dml_ne π ρ w w' u v hu hv hab

/-- **§10.2 (`cor:prod`, étale curve × `ℙ¹` and `ℙ¹ × ℙ¹`, unconditional)**. -/
theorem etale_p1_product_dml {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [GeometricallyIntegral π] (w : SmoothN π 1)
    (u : X ⟶ X) [IsFinite u] [IsDominant u] [Etale u]
    (v : source K ⟶ source K) [IsFinite v] [IsDominant v]
    (hu : u ≫ π = π) (hv : v ≫ lineBase K = lineBase K) :
    FieldDML (pullback.fst π (lineBase K) ≫ π) (productMap π (lineBase K) u v hu hv) (by
      dsimp [productMap]; rw [Category.assoc, ← Category.assoc (rightMap π (lineBase K) v hv),
        right_fst, ← Category.assoc, left_fst, Category.assoc, hu]) :=
  etale_p1_product_field_dml π w u v hu hv

theorem p1_product_dml {K : Type} [Field K] [CharZero K]
    (u v : source K ⟶ source K) [IsFinite u] [IsFinite v] [IsDominant u] [IsDominant v]
    (hu : u ≫ lineBase K = lineBase K) (hv : v ≫ lineBase K = lineBase K) :
    FieldDML (pullback.fst (lineBase K) (lineBase K) ≫ lineBase K)
      (productMap (lineBase K) (lineBase K) u v hu hv) (by
        dsimp [productMap]; rw [Category.assoc, ← Category.assoc (rightMap (lineBase K) (lineBase K) v hv),
          right_fst, ← Category.assoc, left_fst, Category.assoc, hu]) :=
  p1_product_field_dml u v hu hv

section P1BaseNoNegative

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
  {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
  (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
  (p : X ⟶ source K) [IsProjective p] [Smooth p] [GeometricallyIntegral p]
  (hp : p ≫ lineBase K = π) (s : source K ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
  (e : (pullback p ((source K).fromSpecStalk (genericPoint (source K))) : Scheme) ≅
    ProjectiveLine (Sp (source K).Fn))
  (he : e.hom ≫ ProjectiveLine.π _ =
    pullback.snd p ((source K).fromSpecStalk (genericPoint (source K))))
  (hF : ∀ i : Sp K ⟶ source K, i ≫ lineBase K = 𝟙 _ →
    ∃ e : (pullback p i : Scheme) ≅ source K, e.hom ≫ lineBase K = pullback.snd p i)

include dim hp s hs e he hF in
theorem ruled_p1_no_negative_infinite_zero_dml
    (hinf : (ZeroPrime (canonical p)).Infinite)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : source K ⟶ source K) [IsFinite g] [IsDominant g]
    (hg : g ≫ lineBase K = lineBase K) (hc : f ≫ p = p ≫ g) : FieldDML π f hf :=
  ruled_p1_infinite_zero_field_dml π dim p hp s hs e he hF hinf f hf g hg hc

include dim hp s hs e he hF in
theorem ruled_p1_no_negative_alternative
    (hself : ∀ z : X, Order.height z = 1 → 0 ≤ weight (primeLine z) z)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : source K ⟶ source K) [IsFinite g] [IsDominant g]
    (hg : g ≫ lineBase K = lineBase K) (hc : f ≫ p = p ≫ g)
    {d : ℕ} (hd : 1 < d) (hgd : coverDegree g = d) (hfd : coverDegree f = d ^ 2)
    {H : X.Line} (hH : H.IsAmple) : FieldDML π f hf ∨ ¬ GrowingPrimeChain π f H :=
  ruled_p1_nonegative_alternative π dim p hp s hs e he hF hself f hf g hg hc hd hgd hfd hH

include dim hp s hs e he hF in
theorem ruled_p1_no_negative_pcf_dml
    (hself : ∀ z : X, Order.height z = 1 → 0 ≤ weight (primeLine z) z)
    (hfin : (ZeroPrime (canonical p)).Finite)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : source K ⟶ source K) [IsFinite g] [IsDominant g]
    (hg : g ≫ lineBase K = lineBase K) (hc : f ≫ p = p ≫ g) (hpcf : LinePCF g) :
    FieldDML π f hf := by
  classical
  have hρ := Line.source_smooth K
  obtain ⟨hx, hr⟩ := section_prime_data (lineBase K) hρ s
  have := IsProjective.isProper (lineBase K); have := QuasiCompact.compactSpace_of_compactSpace (lineBase K)
  obtain ⟨y, _, hy⟩ := isClosed_univ.exists_closed_singleton
    (Set.univ_nonempty : (Set.univ : Set (source K)).Nonempty)
  let i := pointOfClosedPoint (lineBase K) y hy
  have hi : i ≫ lineBase K = 𝟙 _ := pointOfClosedPoint_comp ..
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  obtain ⟨ei, hei⟩ := hF i hi
  have : IsDominant p := ⟨(show Function.Surjective (⇑p) from fun u =>
    ⟨s u, by rw [← Scheme.Hom.comp_apply, hs]; rfl⟩).denseRange⟩
  have : AlgebraicGeometry.IsIntegral
      (pullback p ((source K).fromSpecStalk (genericPoint (source K))) : Scheme) := inferInstance
  exact ruled_pcf_finite_zero_field_dml π dim (lineBase K) hρ p hp s hs hx hr hy i ei hei
    (fun L => let ⟨N, m, hN⟩ := relative_picard_of_p1 π dim (lineBase K) hρ p hp s hs hx hr e he L; ⟨m, N, hN⟩)
    hself hfin f hf g hg hc hpcf

end P1BaseNoNegative

/-! ## Part 5: Fiber-preserving endomorphisms (`f ≫ p = p`, unconditional) -/

set_option maxHeartbeats 400000 in
private theorem fiber_restriction_props {X B : Scheme.{0}} {R : Type} [Field R]
    [AlgebraicGeometry.IsIntegral X]
    (p : X ⟶ B) [GeometricallyIntegral p] [Smooth p] [IsProjective p]
    (b : Sp R ⟶ B) [Mono b]
    (f : X ⟶ X) [IsFinite f] [IsDominant f] [Flat f] [LocallyOfFinitePresentation f]
    (hfp : f ≫ p = p) :
    let j := pullback.fst p b
    let q := pullback.snd p b
    let f_b : (pullback p b : Scheme) ⟶ (pullback p b : Scheme) :=
      pullback.lift (j ≫ f) q (by rw [Category.assoc, hfp, pullback.condition])
    ∃ (_hfin : IsFinite f_b) (hdom : IsDominant f_b), f_b ≫ j = j ≫ f ∧ Flat f_b ∧
      LocallyOfFinitePresentation f_b ∧ @coverDegree _ _ _ _ f_b hdom = coverDegree f := by
  classical
  let j := pullback.fst p b; let q := pullback.snd p b
  have : AlgebraicGeometry.IsIntegral (pullback p b : Scheme) :=
    GeometricallyIntegral.isIntegral_of_subsingleton q
  let f_b : (pullback p b : Scheme) ⟶ (pullback p b : Scheme) :=
    pullback.lift (j ≫ f) q (by rw [Category.assoc, hfp, pullback.condition])
  have hcomm : f_b ≫ j = j ≫ f := pullback.lift_fst ..
  have hq : f_b ≫ q = q := pullback.lift_snd ..
  have hsq_f : IsPullback j f_b f j := ⟨⟨hcomm.symm⟩, ⟨PullbackCone.IsLimit.mk hcomm.symm
    (fun s => pullback.lift s.fst (s.snd ≫ q) (by
      calc s.fst ≫ p = s.fst ≫ (f ≫ p) := by rw [hfp]
        _ = (s.fst ≫ f) ≫ p := (Category.assoc _ _ _).symm
        _ = (s.snd ≫ j) ≫ p := by rw [s.condition]
        _ = s.snd ≫ (j ≫ p) := Category.assoc _ _ _
        _ = s.snd ≫ (q ≫ b) := by dsimp only [j, q]; rw [pullback.condition]
        _ = (s.snd ≫ q) ≫ b := (Category.assoc _ _ _).symm))
    (fun s => pullback.lift_fst ..)
    (fun s => pullback.hom_ext
      (by rw [Category.assoc, hcomm, pullback.lift_fst_assoc, s.condition])
      (by rw [Category.assoc, hq, pullback.lift_snd]))
    (fun s m hm1 hm2 => pullback.hom_ext
      (hm1.trans (pullback.lift_fst ..).symm)
      (calc m ≫ q = (m ≫ f_b) ≫ q := by rw [Category.assoc, hq]
        _ = s.snd ≫ q := by rw [hm2]
        _ = _ := (pullback.lift_snd ..).symm))⟩⟩
  have hfin : IsFinite f_b := MorphismProperty.of_isPullback hsq_f inferInstance
  have hlfp_fb : LocallyOfFinitePresentation f_b := MorphismProperty.of_isPullback hsq_f inferInstance
  have hflat_fb : Flat f_b := MorphismProperty.of_isPullback hsq_f inferInstance
  have hdom_fb : IsDominant f_b := by
    have hsurj_q : AlgebraicGeometry.Surjective q := ⟨fun y => by
      obtain ⟨x, hx⟩ := (geometrically_integral_surjective p).surj (b y)
      obtain ⟨z, _, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := b) x y hx
      exact ⟨z, hz2⟩⟩
    obtain ⟨x0, _⟩ := hsurj_q.surj (Classical.ofNonempty : Sp R)
    exact ⟨IsOpen.dense f_b.isOpenMap.isOpen_range ⟨f_b x0, x0, rfl⟩⟩
  have hdeg : @coverDegree _ _ _ _ f_b hdom_fb = coverDegree f := by
    rw [← rank_eq_degree f_b (genericPoint (pullback p b : Scheme)),
      ← rank_eq_degree f (genericPoint X)]
    have h1 : f_b.finrank (genericPoint (pullback p b : Scheme)) =
        f.finrank (j (genericPoint (pullback p b : Scheme))) :=
      Scheme.Hom.finrank_of_isPullback j f_b f j hsq_f (genericPoint (pullback p b : Scheme))
    have h2 : f.finrank (j (genericPoint (pullback p b : Scheme))) = f.finrank (genericPoint X) :=
      (f.isLocallyConstant_finrank).apply_eq_of_isPreconnected isPreconnected_univ
        (Set.mem_univ _) (Set.mem_univ _)
    exact h1.trans h2
  exact ⟨hfin, hdom_fb, hcomm, hflat_fb, hlfp_fb, hdeg⟩
set_option maxHeartbeats 600000 in
private theorem fieldDML_visit_of_fiber_iso
    {K L R : Type} [Field K] [CharZero K] [Field L] [CharZero L] [Field R] [CharZero R]
    {X F : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral F]
    (π : X ⟶ Sp K) (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (P : Sp L ⟶ X) (z : Sp L) (Y : Set (pullback π (P ≫ π) : Scheme.{0})) (hY : IsClosed Y)
    (c : Sp L ⟶ Sp R) (cR : Sp R ⟶ Sp K) (hc : c ≫ cR = P ≫ π)
    (j : F ⟶ X) (q : F ⟶ Sp R) (hjq : j ≫ π = q ≫ cR)
    (fF : F ⟶ F) (hcomm : fF ≫ j = j ≫ f) (hqf : fF ≫ q = q)
    [IsFinite fF] [IsDominant fF] [Flat fF] [LocallyOfFinitePresentation fF]
    (hdegF : 1 < coverDegree fF)
    (eR : F ≅ source R) (heR : eR.hom ≫ lineBase R = q)
    (PF : Sp L ⟶ F) (hPF_j : PF ≫ j = P) (hPF_q : PF ≫ q = c) :
    PeriodicTail (fun n => Extension.iteratePoint π f hf P n z ∈ Y) := by
  classical
  let e : Sp L ⟶ Sp K := P ≫ π
  let v : source R ⟶ source R := eR.inv ≫ fF ≫ eR.hom
  have hv : v ≫ lineBase R = lineBase R := by
    dsimp only [v]; rw [Category.assoc, Category.assoc, heR, hqf, ← heR, Iso.inv_hom_id_assoc]
  have hv_inv : v ≫ eR.inv = eR.inv ≫ fF := by
    dsimp only [v]; rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hv_hom : eR.hom ≫ v = fF ≫ eR.hom := by
    dsimp only [v]; rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have : IsFinite v := inferInstanceAs (IsFinite (eR.inv ≫ fF ≫ eR.hom))
  have : IsDominant v := ⟨eR.hom.surjective.denseRange.comp
    (‹IsDominant fF›.denseRange.comp eR.inv.surjective.denseRange fF.continuous) eR.hom.continuous⟩
  have : Flat v := inferInstanceAs (Flat (eR.inv ≫ fF ≫ eR.hom))
  have : GeometricallyIntegral (lineBase L) := p1_geometricallyIntegral L
  have := LocallyOfFiniteType.isLocallyNoetherian (lineBase R)
  have : LocallyOfFinitePresentation v :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hdv : coverDegree v = coverDegree fF :=
    degree_eq_of_self_square eR.hom fF v (IsPullback.of_horiz_isIso ⟨hv_hom⟩)
  let vL : source L ⟶ source L := p1BaseMap c v
  have hvL : vL ≫ lineBase L = lineBase L := p1BaseMap_over c v
  have : IsFinite vL := (p1BaseMap_finite_dominant c v hv).1
  have : IsDominant vL := (p1BaseMap_finite_dominant c v hv).2
  have hid_deg : coverDegree (𝟙 (source L)) = 1 := by
    rw [← rank_eq_degree (𝟙 (source L)) (genericPoint (source L)),
      (𝟙 (source L) : source L ⟶ source L).finrank_eq_one_of_isIso]; rfl
  have hprodDML := unequal_degree_product_field_dml_all (lineBase L) (lineBase L)
    (Line.source_smooth L) (Line.source_smooth L) vL (𝟙 (source L)) hvL (Category.id_comp _)
    (by rw [hid_deg, p1BaseMap_degree c v hv, hdv]; omega)
  let τL := pullback.fst (lineBase L) (lineBase L) ≫ lineBase L
  let prodL := productMap (lineBase L) (lineBase L) vL (𝟙 (source L)) hvL (Category.id_comp _)
  have hprodL : prodL ≫ τL = τL := by
    dsimp only [prodL, τL, productMap]
    rw [Category.assoc (leftMap _ _ _ _), ← Category.assoc (rightMap _ _ _ _), right_fst,
      ← Category.assoc (leftMap _ _ _ _), left_fst, Category.assoc, hvL]
  let p1c : source L ⟶ source R := p1Projection c
  let P0 : Sp L ⟶ source L := prod.lift (𝟙 (Sp L)) (PF ≫ eR.hom ≫ prod.snd)
  have hP0_base : P0 ≫ lineBase L = 𝟙 (Sp L) := prod.lift_fst ..
  have hP0_proj : P0 ≫ p1c = PF ≫ eR.hom := prod.hom_ext
    (by dsimp only [p1c]; rw [Category.assoc, p1Projection_base, ← Category.assoc]
        change (P0 ≫ lineBase L) ≫ c = PF ≫ eR.hom ≫ lineBase R
        rw [hP0_base, Category.id_comp, heR, hPF_q])
    (by dsimp only [p1c]; rw [Category.assoc, p1Projection_snd, prod.lift_snd, Category.assoc])
  have hP0_P : P0 ≫ p1c ≫ eR.inv ≫ j = P := by
    rw [← Category.assoc P0 p1c, hP0_proj, Category.assoc PF, Iso.hom_inv_id_assoc, hPF_j]
  let PL : Sp L ⟶ (pullback (lineBase L) (lineBase L) : Scheme) :=
    pullback.lift P0 P0 (by rw [hP0_base])
  have hPL_fst : PL ≫ pullback.fst (lineBase L) (lineBase L) = P0 := pullback.lift_fst ..
  have hPL_τ : PL ≫ τL = 𝟙 (Sp L) := by dsimp only [τL]; rw [← Category.assoc, hPL_fst, hP0_base]
  let Ψ : (pullback τL (PL ≫ τL) : Scheme) ⟶ (pullback π e : Scheme) :=
    pullback.lift
      (pullback.fst τL (PL ≫ τL) ≫ pullback.fst (lineBase L) (lineBase L) ≫ p1c ≫ eR.inv ≫ j)
      (pullback.snd τL (PL ≫ τL)) (by
        rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hjq,
          ← Category.assoc eR.inv q, ← heR, Iso.inv_hom_id_assoc]
        dsimp only [p1c]
        rw [← Category.assoc (p1Projection c) (lineBase R), p1Projection_base]
        have h1 : pullback.fst τL (PL ≫ τL) ≫ pullback.fst (lineBase L) (lineBase L) ≫ (lineBase L ≫ c) ≫ cR =
            (pullback.fst τL (PL ≫ τL) ≫ τL) ≫ c ≫ cR := by dsimp only [τL]; simp only [Category.assoc]
        have h2 : pullback.snd τL (PL ≫ τL) ≫ (PL ≫ τL) ≫ P ≫ π =
            pullback.snd τL (PL ≫ τL) ≫ e := by
          simp only [hPL_τ, Category.id_comp]; rfl
        rw [h1, pullback.condition, Category.assoc (pullback.snd τL (PL ≫ τL)), hc, h2])
  have hΨ_fst : Ψ ≫ pullback.fst π e =
      pullback.fst τL (PL ≫ τL) ≫ pullback.fst (lineBase L) (lineBase L) ≫ p1c ≫ eR.inv ≫ j :=
    pullback.lift_fst ..
  have hΨ_snd : Ψ ≫ pullback.snd π e = pullback.snd τL (PL ≫ τL) := pullback.lift_snd ..
  have hiter {A B : Scheme} (u : A ⟶ A) (v : B ⟶ B) (w : B ⟶ A) (hw : v ≫ w = w ≫ u) (k : ℕ) :
      morphismIterate v k ≫ w = w ≫ morphismIterate u k := by
    induction k with
    | zero => change (𝟙 _) ≫ w = w ≫ (𝟙 _); simp
    | succ m ihm =>
      change (morphismIterate v m ≫ v) ≫ w = w ≫ (morphismIterate u m ≫ u)
      rw [Category.assoc, hw, ← Category.assoc, ihm, Category.assoc]
  have hprod_fst : prodL ≫ pullback.fst (lineBase L) (lineBase L) =
      pullback.fst (lineBase L) (lineBase L) ≫ vL := by
    dsimp only [prodL, productMap]
    rw [Category.assoc (leftMap _ _ _ _), right_fst, left_fst]
  have hvL_comm : vL ≫ p1c = p1c ≫ v := p1BaseMap_comm c v hv
  have hΨ_base : Ψ ≫ Extension.baseMap π f hf e =
      Extension.baseMap τL prodL hprodL (PL ≫ τL) ≫ Ψ := by
    apply pullback.hom_ext
    · rw [Category.assoc Ψ, (Extension.square π f hf e).w.symm,
        ← Category.assoc Ψ (pullback.fst π e) f, hΨ_fst,
        Category.assoc _ _ f, Category.assoc _ _ f, Category.assoc _ _ f, Category.assoc _ _ f,
        Category.assoc (Extension.baseMap τL prodL hprodL (PL ≫ τL)) Ψ (pullback.fst π e), hΨ_fst,
        ← Category.assoc (Extension.baseMap τL prodL hprodL (PL ≫ τL)) (pullback.fst τL (PL ≫ τL)),
        (Extension.square τL prodL hprodL (PL ≫ τL)).w.symm,
        Category.assoc (pullback.fst τL (PL ≫ τL)) prodL _,
        ← Category.assoc prodL (pullback.fst (lineBase L) (lineBase L)), hprod_fst,
        Category.assoc, ← Category.assoc vL p1c, hvL_comm,
        Category.assoc p1c v (eR.inv ≫ j), ← Category.assoc v eR.inv, hv_inv,
        Category.assoc eR.inv fF j, hcomm]
    · rw [Category.assoc, Extension.over, Category.assoc, hΨ_snd, Extension.over]
  have hΨ_pt (n : ℕ) :
      Ψ (Extension.iteratePoint τL prodL hprodL PL n z) = Extension.iteratePoint π f hf P n z := by
    have h1 : Extension.iteratePoint τL prodL hprodL PL n ≫ Ψ = Extension.iteratePoint π f hf P n := by
      apply pullback.hom_ext
      · rw [Category.assoc, hΨ_fst]; unfold Extension.iteratePoint
        rw [pullback.lift_fst_assoc, pullback.lift_fst,
          Category.assoc PL (morphismIterate prodL n),
          ← Category.assoc (morphismIterate prodL n) (pullback.fst (lineBase L) (lineBase L)),
          hiter vL prodL (pullback.fst (lineBase L) (lineBase L)) hprod_fst n]
        calc PL ≫ (pullback.fst (lineBase L) (lineBase L) ≫ morphismIterate vL n) ≫ p1c ≫ eR.inv ≫ j
            = (PL ≫ pullback.fst (lineBase L) (lineBase L)) ≫
                (morphismIterate vL n ≫ p1c) ≫ eR.inv ≫ j := by simp only [Category.assoc]
          _ = P0 ≫ (p1c ≫ morphismIterate v n) ≫ eR.inv ≫ j := by
                rw [hPL_fst, hiter v vL p1c hvL_comm n]
          _ = P0 ≫ p1c ≫ (morphismIterate v n ≫ eR.inv) ≫ j := by simp only [Category.assoc]
          _ = (P0 ≫ p1c) ≫ eR.inv ≫ morphismIterate fF n ≫ j := by
                rw [hiter fF v eR.inv hv_inv n]; simp only [Category.assoc]
          _ = (P0 ≫ p1c ≫ eR.inv) ≫ (morphismIterate fF n ≫ j) := by simp only [Category.assoc]
          _ = (P0 ≫ p1c ≫ eR.inv) ≫ (j ≫ morphismIterate f n) := by rw [hiter f fF j hcomm n]
          _ = (P0 ≫ p1c ≫ eR.inv ≫ j) ≫ morphismIterate f n := by simp only [Category.assoc]
          _ = P ≫ morphismIterate f n := by rw [hP0_P]
      · rw [Category.assoc, hΨ_snd]; unfold Extension.iteratePoint
        rw [pullback.lift_snd, pullback.lift_snd]
    exact congrArg (fun φ : Sp L ⟶ (pullback π e : Scheme) => φ z) h1
  obtain ⟨p_per, hp_pos, hper⟩ := hprodDML L PL z ((⇑Ψ) ⁻¹' Y) (hY.preimage Ψ.continuous)
  exact ⟨p_per, hp_pos, by filter_upwards [hper] with n hn; rwa [Set.mem_preimage, Set.mem_preimage, hΨ_pt (n + p_per), hΨ_pt n] at hn⟩

private theorem fieldDML_visit_of_base_point {K L R : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field L] [CharZero L] [Field R] [CharZero R]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) (ρ : B ⟶ Sp K) (p : X ⟶ B) [GeometricallyIntegral p] [Smooth p] [IsProjective p]
    (hp : p ≫ ρ = π) (f : X ⟶ X) [IsFinite f] [IsDominant f] [Flat f] [LocallyOfFinitePresentation f]
    (hf : f ≫ π = π) (hfp : f ≫ p = p)
    (P : Sp L ⟶ X) (z : Sp L) (Y : Set (pullback π (P ≫ π) : Scheme.{0})) (hY : IsClosed Y)
    (b : Sp R ⟶ B) [Mono b] (cR : Sp R ⟶ Sp K) (hbR : b ≫ ρ = cR)
    (c : Sp L ⟶ Sp R) (hc : c ≫ b = P ≫ p) (hdeg : 1 < coverDegree f)
    (eR : (pullback p b : Scheme) ≅ source R) (heR : eR.hom ≫ lineBase R = pullback.snd p b) :
    PeriodicTail (fun n => Extension.iteratePoint π f hf P n z ∈ Y) := by
  let j := pullback.fst p b; let q0 := pullback.snd p b
  obtain ⟨hfin_fb, hdom_fb, hcomm, hflat_fb, hlfp_fb, hdeg_fb⟩ := fiber_restriction_props p b f hfp
  let f_b : (pullback p b : Scheme) ⟶ (pullback p b : Scheme) :=
    pullback.lift (j ≫ f) q0 (by rw [Category.assoc, hfp, pullback.condition])
  have : IsFinite f_b := hfin_fb; have : IsDominant f_b := hdom_fb
  have : Flat f_b := hflat_fb; have : LocallyOfFinitePresentation f_b := hlfp_fb
  exact fieldDML_visit_of_fiber_iso π f hf P z Y hY c cR
    (by rw [← hbR, ← Category.assoc, hc, Category.assoc, hp])
    j q0 (by rw [← hp, ← Category.assoc, pullback.condition, Category.assoc, hbR])
    f_b hcomm (pullback.lift_snd ..) (hdeg_fb ▸ hdeg) eR heR
    (pullback.lift P c (by rw [hc])) (pullback.lift_fst ..) (pullback.lift_snd ..)

theorem fiber_preserving_ruled_dml {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅ ProjectiveLine (Sp B.Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    (hF : ∀ i : Sp K ⟶ B, i ≫ ρ = 𝟙 _ →
      ∃ e : (pullback p i : Scheme) ≅ source K, e.hom ≫ lineBase K = pullback.snd p i)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (hfp : f ≫ p = p) (hdeg : 1 < coverDegree f) : FieldDML π f hf := by
  classical
  have := IsProjective.isProper π; have := IsProjective.isProper ρ
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType ρ
  have := LocallyOfFiniteType.jacobsonSpace ρ
  have hflat_f : Flat f := f.flat_of_smooth_lqf π π (fun _ => by
    rw [(rank_two π dim).rdim, (rank_two π dim).rdim])
  have hlfp_f : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  intro L _ P z Y hY
  let eL : Sp L ⟶ Sp K := P ≫ π
  let _ := (Sp.pre eL).toAlgebra
  let u : Sp L ⟶ B := P ≫ p
  have : CharZero L := Algebra.charZero_of_charZero K L
  let b : B := u (default : Sp L)
  by_cases hb_gen : b = genericPoint B
  · let η : Sp B.Fn ⟶ B := B.fromSpecStalk (genericPoint B)
    have : Mono η := inferInstanceAs (Mono (B.fromSpecStalk (genericPoint B)))
    have : Flat η := inferInstanceAs (Flat (B.fromSpecStalk (genericPoint B)))
    have hη_dom : IsDominant η := ⟨dense_iff_inter_open.mpr fun U hU hUne =>
      ⟨genericPoint B, (genericPoint_specializes hUne.some).mem_open hU hUne.some_mem,
        IsLocalRing.closedPoint _, Scheme.fromSpecStalk_closedPoint⟩⟩
    have hsub : range (⇑u) ⊆ range (⇑η) := by
      rw [(IsGenericInclusion.of_isDominant η).range_eq]
      rintro _ ⟨w0, rfl⟩; rw [Subsingleton.elim w0 (default : Sp L)]; exact hb_gen
    obtain ⟨c, hc⟩ := exists_lift_flat_mono η u hsub
    let _ : Algebra K B.Fn := (Sp.pre (η ≫ ρ)).toAlgebra
    have : CharZero B.Fn := Algebra.charZero_of_charZero K B.Fn
    exact fieldDML_visit_of_base_point π ρ p hp f hf hfp P z Y hY η (η ≫ ρ) rfl c hc hdeg e he
  · have hb_closed : IsClosed {b} := by
      have hne : closure ({b} : Set B) ≠ Set.univ := fun h =>
        hb_gen ((show IsGenericPoint b Set.univ from h).eq (genericPoint_spec B))
      exact (finite_closed_curve (dim_curve w) isClosed_closure hne).2 (subset_closure (mem_singleton b))
    let i_b : Sp K ⟶ B := pointOfClosedPoint ρ b hb_closed
    have hi_b : i_b ≫ ρ = 𝟙 (Sp K) := pointOfClosedPoint_comp ..
    have hi_b_app : i_b (default : Sp K) = b := pointOfClosedPoint_apply ρ b hb_closed (default : Sp K)
    have : IsClosedImmersion i_b := isClosedImmersion_of_comp_eq_id _ _ hi_b
    have : Mono i_b := inferInstance
    obtain ⟨ei, hei⟩ := hF i_b hi_b
    have hsub_b : range (⇑u) ⊆ range (⇑i_b) := by
      rintro _ ⟨w0, rfl⟩; rw [Subsingleton.elim w0 (default : Sp L)]; exact ⟨default, hi_b_app.trans rfl⟩
    obtain ⟨c, hc⟩ := IsClosedImmersion.exists_lift_of_reduced u i_b hsub_b
    exact fieldDML_visit_of_base_point π ρ p hp f hf hfp P z Y hY i_b (𝟙 (Sp K)) hi_b c hc hdeg ei hei

/-! ## Part 6: §10.3 Elliptic base without a negative curve (`prop:ell`) and §10 main reduction -/

/-- External input (`main.tex` §10, Hurwitz): automorphisms of curves with `0 ≤ deg K_B` have finite order. -/
def CurveAutFiniteOrder : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (B : Scheme.{0}) [AlgebraicGeometry.IsIntegral B]
    (ρ : B ⟶ Sp K) [IsProjective ρ] (_ : SmoothN ρ 1), 0 ≤ degree (canonical ρ) →
    ∀ (b : B ⟶ B) [IsIso b], b ≫ ρ = ρ → ∃ k : ℕ, 0 < k ∧ morphismIterate b k = 𝟙 B

/-- External input (`main.tex` §10.1): a genus-0 `ℙ¹`-bundle without negative prime curves is
isomorphic over `source K` to `ℙ¹ × ℙ¹`. -/
def P1BundleNoNegativeIsProduct : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (_dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (_ : SmoothN ρ 1), degree (canonical ρ) < 0 →
    ∀ (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p], p ≫ ρ = π →
      (∀ z : X, Order.height z = 1 → 0 ≤ weight (primeLine z) z) →
      ∃ (eB : B ≅ source K) (eX : X ≅ (pullback (lineBase K) (lineBase K) : Scheme)),
        eB.hom ≫ lineBase K = ρ ∧ eX.hom ≫ pullback.fst (lineBase K) (lineBase K) = p ≫ eB.hom

/-- External input (`main.tex` §10.3 `prop:ell`): elliptic isogeny `[m]` lift across finite étale covers. -/
def EllipticCoverEndomorphismLift : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (B : Scheme.{0}) [AlgebraicGeometry.IsIntegral B]
    (ρ : B ⟶ Sp K) [IsProjective ρ] (_ : SmoothN ρ 1), degree (canonical ρ) = 0 →
    ∀ (b : B ⟶ B) [IsFinite b] [IsDominant b], b ≫ ρ = ρ →
    ∀ (D : Scheme.{0}) [AlgebraicGeometry.IsIntegral D] (a : D ⟶ B)
      [IsFinite a] [IsDominant a] [Etale a] [IsProjective (a ≫ ρ)] (_ : SmoothN (a ≫ ρ) 1),
      ∃ (D' : Scheme.{0}) (_ : AlgebraicGeometry.IsIntegral D') (c : D' ⟶ D),
        IsFinite c ∧ IsDominant c ∧ Etale c ∧
        IsProjective ((c ≫ a) ≫ ρ) ∧ SmoothN ((c ≫ a) ≫ ρ) 1 ∧
        ∃ G : D' ⟶ D', IsFinite G ∧ IsDominant G ∧ G ≫ (c ≫ a) = (c ≫ a) ≫ b

/-- **§10.3 (`prop:ell`)**: elliptic base without a negative curve (`f ≫ p = p ≫ b`). -/
theorem elliptic_ruled_no_negative_dml (hEllLift : EllipticCoverEndomorphismLift)
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (hcan : degree (canonical ρ) = 0)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 B)
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅ ProjectiveLine (Sp B.Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    (hF : ∀ i : Sp K ⟶ B, i ≫ ρ = 𝟙 _ →
      ∃ e : (pullback p i : Scheme) ≅ source K, e.hom ≫ lineBase K = pullback.snd p i)
    (hself : ∀ z : X, Order.height z = 1 → 0 ≤ weight (primeLine z) z)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (b : B ⟶ B) [IsFinite b] [IsDominant b] (hb : b ≫ ρ = ρ) (hc : f ≫ p = p ≫ b) :
    FieldDML π f hf := by
  by_cases hfin : (ZeroPrime (canonical p)).Finite
  · exact elliptic_ruled_finite_zero_dml π dim ρ w p hp s hs e he hF f hf hcan hself hfin
  · obtain ⟨_, D, hDint, a, hfa, hda, hea, hproj_a, wa, E, hE⟩ :=
      zero_canonical_etale_trivialization π dim ρ w p hp s hs e he hF (Set.not_finite.mp hfin)
    let _ : AlgebraicGeometry.IsIntegral D := hDint
    have : IsFinite a := hfa; have : IsDominant a := hda
    have : Etale a := hea; have : IsProjective (a ≫ ρ) := hproj_a
    obtain ⟨D', hD'int, c, hfc, hdc, hec, hproj_ca, wca, G, _, _, hG⟩ :=
      hEllLift K B ρ w hcan b hb D a wa
    let _ : AlgebraicGeometry.IsIntegral D' := hD'int
    have : IsFinite c := hfc; have : IsDominant c := hdc
    have : Etale c := hec; have : IsProjective ((c ≫ a) ≫ ρ) := hproj_ca
    have : IsFinite (c ≫ a) := inferInstance; have : IsDominant (c ≫ a) := inferInstance
    have : Etale (c ≫ a) := inferInstance
    obtain ⟨E', hE'⟩ := trivial_cover_refine ρ p a c E hE
    exact elliptic_ruled_dml_of_lift π dim ρ w hcan p hp (c ≫ a) wca E' hE' f hf b hb hc G hG

/-- **§10 Complete DML theorem for ruled surfaces without a negative prime curve**. -/
theorem ruled_no_negative_dml
    (hAutFin : CurveAutFiniteOrder) (hP1Prod : P1BundleNoNegativeIsProduct)
    (hEllLift : EllipticCoverEndomorphismLift)
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 B)
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅ ProjectiveLine (Sp B.Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    (hF : ∀ i : Sp K ⟶ B, i ≫ ρ = 𝟙 _ →
      ∃ e : (pullback p i : Scheme) ≅ source K, e.hom ≫ lineBase K = pullback.snd p i)
    (hself : ∀ z : X, Order.height z = 1 → 0 ≤ weight (primeLine z) z)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π) (hdeg : 1 < coverDegree f) :
    FieldDML π f hf := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have hflat_f : Flat f := f.flat_of_smooth_lqf π π (fun _ => by
    rw [(rank_two π dim).rdim, (rank_two π dim).rdim])
  have helper (g : X ⟶ X) [IsFinite g] [IsDominant g] (hg : g ≫ π = π) (hg_deg : 1 < coverDegree g)
      (b : B ⟶ B) [IsFinite b] [IsDominant b] (hb : b ≫ ρ = ρ) (hgb : g ≫ p = p ≫ b) :
      FieldDML π g hg := by
    have : Flat g := g.flat_of_smooth_lqf π π (fun _ => by rw [(rank_two π dim).rdim, (rank_two π dim).rdim])
    by_cases hcan_pos : 0 < degree (canonical ρ)
    · obtain ⟨_, hiso⟩ := ruled_positive_genus_no_expanding_base ρ w hcan_pos b hb
      obtain ⟨k, hk, hbk⟩ := hAutFin K B ρ w hcan_pos.le b hb
      have := (finite_flat_iterate g k).1; have := iterate_dominant g k
      exact fieldDML_of_iterate π g hg hk
        (fiber_preserving_ruled_dml π dim ρ w p hp e he hF (morphismIterate g k)
          (iterate_over g π hg k) (by rw [iterate_compatible p hgb k, hbk, Category.comp_id])
          (by rw [degree_iterate g k]; exact one_lt_pow₀ hg_deg hk.ne'))
    · by_cases hcan_zero : degree (canonical ρ) = 0
      · by_cases hb1 : coverDegree b ≤ 1
        · have := w.smooth
          have hiso : IsIso b := degree_one_iso (normal_of_smooth ρ) b hb1
          obtain ⟨k, hk, hbk⟩ := hAutFin K B ρ w (by omega) b hb
          have := (finite_flat_iterate g k).1; have := iterate_dominant g k
          exact fieldDML_of_iterate π g hg hk
            (fiber_preserving_ruled_dml π dim ρ w p hp e he hF (morphismIterate g k)
              (iterate_over g π hg k) (by rw [iterate_compatible p hgb k, hbk, Category.comp_id])
              (by rw [degree_iterate g k]; exact one_lt_pow₀ hg_deg hk.ne'))
        · exact elliptic_ruled_no_negative_dml hEllLift π dim ρ w hcan_zero p hp s hs e he hF
            hself g hg b hb hgb
      · obtain ⟨eB, eX, heB, heX⟩ :=
          hP1Prod K π dim ρ w (lt_of_le_of_ne (not_lt.mp hcan_pos) hcan_zero) p hp hself
        let p' : X ⟶ source K := p ≫ eB.hom
        have hp' : p' ≫ lineBase K = π := by dsimp only [p']; rw [Category.assoc, heB, hp]
        let b' : source K ⟶ source K := eB.inv ≫ b ≫ eB.hom
        have heB_inv : eB.inv ≫ ρ = lineBase K := by rw [← heB, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        have hb'_over : b' ≫ lineBase K = lineBase K := by
          dsimp only [b']; rw [Category.assoc, Category.assoc, heB, hb, heB_inv]
        have hg_p' : g ≫ p' = p' ≫ b' := by
          dsimp only [p', b']
          rw [← Category.assoc g p, hgb, Category.assoc, Category.assoc,
            ← Category.assoc eB.hom eB.inv, Iso.hom_inv_id, Category.id_comp]
        have : IsFinite b' := inferInstanceAs (IsFinite (eB.inv ≫ b ≫ eB.hom))
        have : IsDominant b' := ⟨eB.hom.surjective.denseRange.comp
          (‹IsDominant b›.denseRange.comp eB.inv.surjective.denseRange b.continuous) eB.hom.continuous⟩
        exact product_ruled_field_dml π p' hp' eX heX g hg b' hb'_over hg_p'
  rcases ruled_factor_after_one_or_two π dim ρ w p hp s hs e he f hf with
    ⟨b, hbfin, hbdom, hb, hfb⟩ | ⟨b, hbfin, hbdom, hb, hfb⟩
  · have := hbfin; have := hbdom; exact helper f hf hdeg b hb hfb
  · have := hbfin; have := hbdom; have := (finite_flat_iterate f 2).1; have := iterate_dominant f 2
    exact fieldDML_of_iterate π f hf (by decide : 0 < 2)
      (helper (morphismIterate f 2) (iterate_over f π hf 2)
        (by rw [degree_iterate f 2]; nlinarith) b hb
        (by simpa only [show morphismIterate f 2 = f ≫ f from rfl] using hfb))

end DML.Ruled
