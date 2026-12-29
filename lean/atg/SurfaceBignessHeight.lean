import IntersectionSectionFormula
import AmpleIntersection
import BertiniIntersection
import CurveSectionDifference
import CutGrowth
import HilbertSteps
import SectionHeight
import HeightRatioComparison
import KodairaHOneVanish
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.SerreVanishing
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Vojta.Geometry.Numerical.FiniteDifferences
import OAI.NumberTheory.Vojta.Noetherian
import OAI.NumberTheory.Vojta.Geometry.Numerical.ZeroDivisorDegree
import OAI.NumberTheory.Vojta.Geometry.Marking.ProjectiveModels
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Volume
import OAI.NumberTheory.Vojta.Geometry.Scheme.GeometricIntegrality
import OAI.NumberTheory.Transcendence.Geo.Proj.Bertini
import OAI.NumberTheory.Transcendence.Geo.Proj.General
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import OAI.NumberTheory.Transcendence.Geo.QC.Cech
import OAI.NumberTheory.Transcendence.Geo.QC.Comparison
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line
import OAI.NumberTheory.Transcendence.Geo.Cx.Ops
import Mathlib.RingTheory.Nullstellensatz

/-!
# Surface bigness from intersection gaps and off-closed-set height lower bounds

Core infrastructure M1 for §13:
1. `big_of_pos_intersection` and `big_of_intersection_gap`: on a smooth
   projective integral surface over an algebraically closed field, a line bundle
   `L` with `0 < L · L` and `0 < H · L` for some very ample `H` is big; in
   particular, if `A` is big, `B` is globally generated, `q > 0`, and
   `2 * p * q * (A · B) < q^2 * (A · A)`, then `A^q / B^p` is big.
   This bypasses surface Riemann–Roch and the Hodge index theorem by combining a
   complete-intersection cut (giving the leading quadratic term of `hd π (H^t)`)
   with curve-restriction telescoping along a smooth Bertini curve for a very
   ample bundle `H^a / L^2`.
2. `cost_le_of_eff_off_closed`, `cost_le_of_big_section`, and
   `cost_le_of_big_off_closed`: uniform specialization height lower bounds off
   the zero locus of a nonzero regular section (or a proper closed subset when
   `A^q / B^p` is big), with no Moriwaki metric dependency.
-/

noncomputable section

namespace DML.HeightGrowth

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter Function
open scoped KaehlerDifferential TensorProduct
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification DML.Picard DML.Specialization.Geometric

section SurfaceBigness

variable {K : Type} [Field K] [IsAlgClosed K]
    {W : Scheme.{0}} [AlgebraicGeometry.IsIntegral W] (π : W ⟶ Sp K) [IsProjective π]

omit [AlgebraicGeometry.IsIntegral W] in
include π in
theorem weight_nonneg_of_globallyGenerated {B : W.Line} (hB : B.GloballyGenerated)
    {x : W} (hx : Order.height x = 1) : 0 ≤ weight B x := by
  have := IsProjective.of_isClosedImmersion (incl x)
  have := IsProjective.comp (incl x) π
  have hdim : topologicalKrullDim (locus x) = 1 := locus_dim x hx
  have : Nontrivial (locus x) := nontrivial_of_dim (by rw [hdim]; decide)
  obtain ⟨s, hs, z, hz⟩ := (hB.pull (incl x)).eff
  have hn : s ≠ 0 := fun e => hz.ne_zero (congrFun e z)
  rw [weight, degree_eq_zeros (incl x ≫ π) hdim hs hn]
  exact Int.natCast_nonneg _

variable [Smooth π] (dim : topologicalKrullDim W = 2)

include π dim in
theorem intersection_nonneg_of_eff {A B : W.Line}
    (hA : OAI.NumberTheory.Vojta.Geometry.Eff A) (hB : B.GloballyGenerated) :
    0 ≤ intersection π dim A B := by
  have := IsProjective.isProper π
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace π
  have : Nontrivial W := nontrivial_of_dim (by rw [dim]; decide)
  obtain ⟨s, hs, z, hz⟩ := hA
  have hn : s ≠ 0 := fun e => hz.ne_zero (congrFun e z)
  obtain ⟨P, hP⟩ := effective_prime_presentation π dim hs hn
  rw [intersection_eq_of_presentation π dim P B]
  exact Finset.sum_nonneg fun y hy =>
    mul_nonneg ((hP y (P.prime y hy)).2 hy).le
      (weight_nonneg_of_globallyGenerated π hB (P.prime y hy))

include π dim in
theorem self_intersection_nonneg_of_globallyGenerated {B : W.Line}
    (hB : B.GloballyGenerated) : 0 ≤ intersection π dim B B :=
  intersection_nonneg_of_eff π dim hB.eff hB

include π dim in
theorem very_ample_intersection_nonneg_of_globallyGenerated {H B : W.Line}
    (hH : H.IsVeryAmple π) (hB : B.GloballyGenerated) : 0 ≤ intersection π dim H B :=
  intersection_nonneg_of_eff π dim hH.globallyGenerated.eff hB

include π dim in
private theorem intersection_zpow_left (L M : W.Line) (n : ℤ) :
    intersection π dim (L ^ n) M = (n : ℤ) * intersection π dim L M := by
  rw [intersection_comm, intersection_zpow, intersection_comm]

include π dim in
theorem very_ample_intersection_pos_of_big {H A : W.Line}
    (hH : H.IsVeryAmple π) (hA : Big A) : 0 < intersection π dim H A := by
  have := IsProjective.isProper π
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace π
  have : QuasiSeparatedSpace W := quasiSeparatedSpace_of_quasiSeparated π
  have hHbig : Big H := (ample_of_very hH).big
  obtain ⟨n, hn, heff⟩ := hA.exists_eff_div H
  have hnonneg : 0 ≤ intersection π dim H (A ^ n / H) := by
    rw [intersection_comm]
    exact intersection_nonneg_of_eff π dim (A := A ^ n / H) (B := H) heff hH.globallyGenerated
  have hexpand : intersection π dim H (A ^ n / H) =
      (n : ℤ) * intersection π dim H A - intersection π dim H H := by
    have hinv : intersection π dim H H⁻¹ = -intersection π dim H H := by
      rw [← zpow_neg_one H, intersection_zpow]; ring
    rw [div_eq_mul_inv, intersection_mul, hinv, ← zpow_natCast A n,
      intersection_zpow]
    ring
  have hHH : 0 < intersection π dim H H := very_ample_intersection_pos π dim hH
  have hmul : 0 < (n : ℤ) * intersection π dim H A := by linarith
  have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  exact pos_of_mul_pos_right hmul hn_pos.le

private theorem infinite_of_isAlgClosed (K : Type) [Field K] [IsAlgClosed K] : Infinite K := by
  by_contra hfin
  have : Finite K := not_infinite_iff_finite.mp hfin
  let : Fintype K := Fintype.ofFinite K
  let P : Polynomial K := (∏ x : K, (Polynomial.X - Polynomial.C x)) + 1
  have hdeg : (∏ x : K, (Polynomial.X - Polynomial.C x)).natDegree = Fintype.card K := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun x _ => Polynomial.monic_X_sub_C x]; simp
  have hP_deg : 0 < P.natDegree := by
    have h1 : P.natDegree = (∏ x : K, (Polynomial.X - Polynomial.C x)).natDegree :=
      Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_one, hdeg]; exact Fintype.card_pos)
    rw [h1, hdeg]; exact Fintype.card_pos
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
    rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hP_deg; omega)]
    exact ne_of_gt (WithBot.coe_pos.mpr hP_deg))
  have h0 : (∏ x : K, (r - x)) = 0 := Finset.prod_eq_zero (Finset.mem_univ r) (sub_self r)
  have h1 : Polynomial.eval r P = 1 := by simp [P, Polynomial.eval_prod, h0]
  exact one_ne_zero (h1.symm.trans hr)
private theorem sum_range_linear_sub (X dB c₀ : ℤ) (k : ℕ) :
    2 * ∑ j ∈ Finset.range k, (X - (j : ℤ) * dB + c₀) =
      (k : ℤ) * (2 * X - ((k : ℤ) - 1) * dB + 2 * c₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem leading_two_hd_lower {μ : ℤ} {f : ℤ → ℤ} (hf : Leading 2 f μ) :
    ∃ C : ℤ, ∀ᶠ n : ℕ in atTop, μ * (n : ℤ) ^ 2 - C * (n : ℤ) ≤ 2 * f n := by
  let g : ℤ → ℤ := fun t => 2 * f t - μ * t ^ 2
  have hg2 : ∀ t : ℤ,
      (g t - g (t - 1)) - (g (t - 1) - g (t - 2)) =
        2 * ((f t - f (t - 1)) - (f (t - 1) - f (t - 2))) - 2 * μ := by
    intro t
    change (2 * f t - μ * t ^ 2 - (2 * f (t - 1) - μ * (t - 1) ^ 2)) -
        (2 * f (t - 1) - μ * (t - 1) ^ 2 - (2 * f (t - 2) - μ * (t - 2) ^ 2)) =
        2 * ((f t - f (t - 1)) - (f (t - 1) - f (t - 2))) - 2 * μ
    ring
  obtain ⟨N, hN⟩ := eventually_atTop.mp hf
  have hstep : ∀ k : ℕ, g (N + 1 + k) - g (N + k) = g (N + 1) - g N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hN (N + 1 + ((k + 1 : ℕ) : ℤ)) (by omega)
      dsimp only at h
      have he := hg2 (N + 1 + ((k + 1 : ℕ) : ℤ))
      have e1 : N + 1 + ((k + 1 : ℕ) : ℤ) - 1 = N + 1 + (k : ℤ) := by omega
      have e2 : N + 1 + ((k + 1 : ℕ) : ℤ) - 2 = N + (k : ℤ) := by omega
      rw [e2] at he
      rw [e1] at h
      rw [show N + 1 + (k : ℤ) - 1 = N + (k : ℤ) by omega] at h
      rw [e1] at he
      rw [h] at he
      have e3 : N + 1 + ((k + 1 : ℕ) : ℤ) = N + 1 + (k : ℤ) + 1 := by omega
      have e4 : N + ((k + 1 : ℕ) : ℤ) = N + (k : ℤ) + 1 := by omega
      have e5 : N + (k : ℤ) + 1 = N + 1 + (k : ℤ) := by omega
      rw [e3] at he ⊢
      rw [e4, e5]
      omega
  let a : ℤ := g (N + 1) - g N
  let b : ℤ := g N - a * N
  have hlin : ∀ k : ℕ, g (N + k) = a * (N + k) + b := by
    intro k
    induction k with
    | zero => simp [b]
    | succ k ih =>
      have hs := hstep k
      have e1 : N + ((k + 1 : ℕ) : ℤ) = N + 1 + (k : ℤ) := by omega
      have h' : a * (N + 1 + (k : ℤ)) + b = a * (N + (k : ℤ)) + b + a := by ring
      rw [e1, h', ← ih]
      dsimp [a]
      have hcomm : N + 1 + (k : ℤ) = 1 + N + (k : ℤ) := by omega
      have hcomm2 : N + 1 = 1 + N := by omega
      omega
  let M : ℕ := max (N.natAbs + 1) 1
  let C : ℤ := (a.natAbs : ℤ) + (b.natAbs : ℤ)
  refine ⟨C, eventually_atTop.mpr ⟨M, fun n hn => ?_⟩⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnM : N.natAbs + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hNn : N ≤ (n : ℤ) := by
    have : (N.natAbs : ℤ) < (n : ℤ) := by exact_mod_cast hnM
    omega
  have hgn : g n = a * n + b := by
    have h1 := hlin ((n : ℤ) - N).toNat
    have hnn : 0 ≤ (n : ℤ) - N := by omega
    rw [Int.toNat_of_nonneg hnn, show N + ((n : ℤ) - N) = (n : ℤ) by omega] at h1
    exact h1
  have hn1z : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn1
  have ha : -((a.natAbs : ℤ) * (n : ℤ)) ≤ a * (n : ℤ) := by
    have h1 : -(a.natAbs : ℤ) ≤ a := by
      rw [Int.natCast_natAbs]; exact neg_abs_le a
    have h2 := mul_le_mul_of_nonneg_right h1 (by omega : (0 : ℤ) ≤ (n : ℤ))
    linarith
  have hb : -((b.natAbs : ℤ) * (n : ℤ)) ≤ b := by
    have h1 : -(b.natAbs : ℤ) ≤ b := by
      rw [Int.natCast_natAbs]; exact neg_abs_le b
    have h2 : (b.natAbs : ℤ) ≤ (b.natAbs : ℤ) * (n : ℤ) :=
      le_mul_of_one_le_right (Int.natCast_nonneg _) hn1z
    linarith
  have hge : -(C * (n : ℤ)) ≤ g n := by
    rw [hgn]
    have hC : C * (n : ℤ) = (a.natAbs : ℤ) * (n : ℤ) + (b.natAbs : ℤ) * (n : ℤ) := by
      dsimp [C]; ring
    linarith
  dsimp [g] at hge
  omega

include π dim in
private theorem hd_leading_two_of_cut {H : W.Line} (hH : H.IsVeryAmple π) :
    Leading 2 (fun t : ℤ => hd π (H ^ t)) (intersection π dim H H) := by
  rw [Leading.succ, Leading.succ]
  have ht : Tendsto (fun t : ℤ => t - 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-2) tendsto_id
  have hsec : ∀ᶠ t : ℤ in atTop,
      sectionDifference π (H ^ t * 1) H H = intersection π dim H H :=
    intersection_section_formula π hH dim H H 1
  filter_upwards [ht.eventually hsec] with t ht
  have hdiff :
      (hd π (H ^ t) - hd π (H ^ (t - 1))) - (hd π (H ^ (t - 1)) - hd π (H ^ (t - 2))) =
        sectionDifference π (H ^ (t - 2) * 1) H H := by
    unfold sectionDifference
    have e1 : H ^ t = H ^ (t - 2) * 1 * H * H := by
      calc
        H ^ t = H ^ ((t - 2) + 1 + 1) := by congr 1; omega
        _ = H ^ (t - 2) * H * H := by rw [zpow_add, zpow_add, zpow_one]
        _ = H ^ (t - 2) * 1 * H * H := by rw [mul_one]
    have e2 : H ^ (t - 1) = H ^ (t - 2) * 1 * H := by
      calc
        H ^ (t - 1) = H ^ ((t - 2) + 1) := by congr 1; omega
        _ = H ^ (t - 2) * H := by rw [zpow_add, zpow_one]
        _ = H ^ (t - 2) * 1 * H := by rw [mul_one]
    rw [e1, e2]
    simp only [mul_one]
  have e4 : t - 1 - 1 = t - 2 := by omega
  rw [e4, hdiff, ht]

include π dim in
private theorem hd_leading_two_very_ample {H : W.Line} (hH : H.IsVeryAmple π) :
    Leading 2 (fun t : ℤ => hd π (H ^ t)) (intersection π dim H H) := by
  have := IsProjective.isProper π
  have : Nontrivial W := nontrivial_of_dim (by rw [dim]; decide)
  obtain ⟨Y, Z, j, i, _, _, _, s, _, hj, hi⟩ := very_ample_complete_intersection π dim hH
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.comp j π
  have := IsProjective.of_isClosedImmersion i
  have := IsProjective.comp i (j ≫ π)
  have := IsProjective.isProper (i ≫ j ≫ π)
  have hs_ne : s ≠ 0 := fun e => by
    have hreg : IsRegular (0 : W.Os (genericPoint W)) := by
      have h := hj.regular (genericPoint W)
      rwa [congrFun e (genericPoint W)] at h
    have h10 : (1 : W.Os (genericPoint W)) = 0 :=
      (mem_nonZeroDivisors_iff.mp (isRegular_iff_mem_nonZeroDivisors.mp hreg)).1 1 (zero_mul _)
    exact one_ne_zero h10
  have hy : topologicalKrullDim Y ≤ 1 := hyperplane_dimension π dim hj hs_ne
  obtain ⟨hZdisc, hZfin⟩ := hi.discrete (j ≫ π) hy
  let c₀ : ℤ := hd (i ≫ j ≫ π) (i.lineMap (j.lineMap H))
  let fY : ℤ → ℤ := fun t => hd (j ≫ π) ((j.lineMap H) ^ t)
  have hYexact : ∀ᶠ t : ℤ in atTop, fY (t + 1) - fY t = c₀ := by
    have h1 := hi.eventually (hH.pull_immersion j) (j.lineMap H)
    filter_upwards [tendsto_id.eventually h1] with t ht1
    dsimp only [id] at ht1
    have e : (j.lineMap H) ^ t * j.lineMap H / j.lineMap H = (j.lineMap H) ^ t := by
      rw [mul_div_cancel_right]
    have e2 : (j.lineMap H) ^ t * j.lineMap H = (j.lineMap H) ^ (t + 1) := by
      rw [zpow_add, zpow_one]
    have e3 : Scheme.Hom.lineMap i ((j.lineMap H) ^ (t + 1)) =
        (Scheme.Hom.lineMap i (j.lineMap H)) ^ (t + 1) :=
      map_zpow (Scheme.Hom.lineMap i) (j.lineMap H) (t + 1)
    have hc_eq : hd (i ≫ j ≫ π) ((Scheme.Hom.lineMap i (j.lineMap H)) ^ (t + 1)) = c₀ := by
      dsimp only [c₀]
      rw [hd_discrete (i ≫ j ≫ π) ((Scheme.Hom.lineMap i (j.lineMap H)) ^ (t + 1)),
        hd_discrete (i ≫ j ≫ π) (Scheme.Hom.lineMap i (j.lineMap H))]
    rw [e, e2, e3, hc_eq] at ht1
    exact ht1
  have hYlin : ∃ d₀ : ℤ, ∀ᶠ t : ℤ in atTop, fY t = c₀ * t + d₀ := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hYexact
    refine ⟨fY N - c₀ * N, eventually_atTop.mpr ⟨N, fun t ht => ?_⟩⟩
    have hstep : ∀ k : ℕ, fY (N + k) = c₀ * (N + k) + (fY N - c₀ * N) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hk := hN (N + (k : ℤ)) (by omega)
        have e2 : N + ((k + 1 : ℕ) : ℤ) = N + (k : ℤ) + 1 := by omega
        rw [e2]
        linarith
    have h1 := hstep (t - N).toNat
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ t - N), show N + (t - N) = t by omega] at h1
    exact h1
  obtain ⟨d₀, hd₀⟩ := hYlin
  have hWdiff : ∀ᶠ t : ℤ in atTop,
      hd π (H ^ t) - hd π (H ^ (t - 1)) = fY t := by
    filter_upwards [tendsto_id.eventually (hj.eventually hH 1)] with t ht1
    dsimp only [id] at ht1
    have e : H ^ t * 1 / H = H ^ (t - 1) := by
      rw [mul_one]
      calc
        H ^ t / H = H ^ t * H⁻¹ := div_eq_mul_inv _ _
        _ = H ^ t * H ^ (-1 : ℤ) := by rw [← zpow_neg_one H]
        _ = H ^ (t - 1) := by rw [← zpow_add, sub_eq_add_neg]
    rw [e] at ht1
    simp only [map_zpow, mul_one] at ht1
    exact ht1
  have hL : Leading 2 (fun t : ℤ => hd π (H ^ t)) c₀ := by
    rw [Leading.succ, Leading.succ]
    filter_upwards [hWdiff,
      (tendsto_atTop_add_const_right atTop (-1) tendsto_id).eventually hWdiff,
      tendsto_id.eventually hd₀,
      (tendsto_atTop_add_const_right atTop (-1) tendsto_id).eventually hd₀] with t hwt0 hwt1 h1 h2
    change hd π (H ^ (t - 1)) - hd π (H ^ (t - 1 - 1)) = fY (t - 1) at hwt1
    change fY t = c₀ * t + d₀ at h1
    change fY (t - 1) = c₀ * (t - 1) + d₀ at h2
    have e' : t - 1 - 1 = t - 2 := by omega
    rw [e'] at hwt1 ⊢
    rw [hwt0, hwt1]
    change fY t - fY (t - 1) = c₀
    rw [h1, h2]
    ring
  have hc₀eq : c₀ = intersection π dim H H :=
    hL.unique (hd_leading_two_of_cut π dim hH)
  rw [← hc₀eq]
  exact hL

include π dim in
private theorem pos_cone_intersections {H L : W.Line} (hH : H.IsVeryAmple π)
    (hLL : 0 < intersection π dim L L) (hHL : 0 < intersection π dim H L) :
    ∃ a : ℕ, 0 < a ∧ (H ^ a / L ^ 2).IsVeryAmple π ∧
      0 < intersection π dim H (H ^ a / L ^ 2) ∧
      1 ≤ (a : ℤ) * intersection π dim H (H ^ a / L ^ 2) -
        intersection π dim (H ^ a / L ^ 2) (H ^ a / L ^ 2) ∧
      (a : ℤ) ^ 2 * intersection π dim H H -
        2 * (a : ℤ) * intersection π dim H (H ^ a / L ^ 2) +
        intersection π dim (H ^ a / L ^ 2) (H ^ a / L ^ 2) =
        4 * intersection π dim L L := by
  have := IsProjective.isProper π
  have : Nontrivial W := nontrivial_of_dim (by rw [dim]; decide)
  let vH : ℤ := intersection π dim H H
  let hL_int : ℤ := intersection π dim H L
  let vLL : ℤ := intersection π dim L L
  have hvH : 0 < vH := very_ample_intersection_pos π dim hH
  let a₀ : ℕ := (4 * vLL).natAbs + (2 * hL_int).natAbs + 2
  have hev_a : ∀ᶠ a : ℕ in atTop,
      a₀ ≤ a ∧ 0 < a ∧ (H ^ a / L ^ 2).IsVeryAmple π := by
    filter_upwards [eventually_ge_atTop a₀, eventually_gt_atTop 0,
      (ample_of_very hH).eventually_isVeryAmple_mul (L ^ 2)⁻¹ π] with a ha1 ha2 ha3
    exact ⟨ha1, ha2, ha3⟩
  obtain ⟨a, ha₀, ha_pos, ha_va⟩ := hev_a.exists
  have hdH_eq : intersection π dim H (H ^ a / L ^ 2) = (a : ℤ) * vH - 2 * hL_int := by
    have hinv : intersection π dim H (L ^ 2)⁻¹ = -intersection π dim H (L ^ 2) := by
      rw [← zpow_neg_one (L ^ 2), intersection_zpow]; ring
    rw [div_eq_mul_inv, intersection_mul, hinv, ← zpow_natCast H a, intersection_zpow,
      show L ^ 2 = L ^ (2 : ℤ) from (zpow_natCast L 2).symm, intersection_zpow]
    dsimp [vH, hL_int]
    ring
  have hdB_eq : intersection π dim (H ^ a / L ^ 2) (H ^ a / L ^ 2) =
      (a : ℤ) ^ 2 * vH - 4 * (a : ℤ) * hL_int + 4 * vLL := by
    have hinv : ∀ M : W.Line, intersection π dim M (L ^ 2)⁻¹ =
        -intersection π dim M (L ^ 2) := fun M => by
      rw [← zpow_neg_one (L ^ 2), intersection_zpow]; ring
    have hL2 : ∀ M : W.Line, intersection π dim M (L ^ 2) =
        2 * intersection π dim M L := fun M => by
      rw [show L ^ 2 = L ^ (2 : ℤ) from (zpow_natCast L 2).symm, intersection_zpow]
    have hzpowLL : intersection π dim (L ^ 2) (L ^ 2) = 4 * vLL := by
      have hL2' : intersection π dim L (L ^ (2 : ℤ)) = 2 * intersection π dim L L := hL2 L
      simp only [show L ^ 2 = L ^ (2 : ℤ) from (zpow_natCast L 2).symm]
      rw [intersection_zpow_left, hL2']
      dsimp [vLL]; ring
    have hHa : intersection π dim (H ^ a) (H ^ a) = (a : ℤ) ^ 2 * vH := by
      rw [← zpow_natCast H a, intersection_zpow_left π dim H (H ^ (a : ℤ)) a,
        intersection_zpow π dim H H a]
      dsimp [vH]; ring
    have eHaL : intersection π dim (H ^ a) (L ^ 2) = 2 * ((a : ℤ) * hL_int) := by
      rw [hL2, ← zpow_natCast H a, intersection_zpow_left π dim H L a]
    have eHaL' : intersection π dim (L ^ 2) (H ^ a) = 2 * ((a : ℤ) * hL_int) := by
      rw [intersection_comm, eHaL]
    have h1 : intersection π dim (H ^ a / L ^ 2) (H ^ a / L ^ 2) =
        intersection π dim (H ^ a) (H ^ a) +
        intersection π dim (H ^ a) (L ^ 2)⁻¹ +
        intersection π dim (L ^ 2)⁻¹ (H ^ a) +
        intersection π dim (L ^ 2)⁻¹ (L ^ 2)⁻¹ := by
      rw [div_eq_mul_inv, intersection_mul,
        intersection_comm π dim (H ^ a * (L ^ 2)⁻¹) (H ^ a), intersection_mul,
        intersection_comm π dim (H ^ a * (L ^ 2)⁻¹) (L ^ 2)⁻¹, intersection_mul,
        intersection_comm π dim (L ^ 2)⁻¹ (H ^ a)]
      ring
    have hinv' : intersection π dim (L ^ 2)⁻¹ (H ^ a) = -intersection π dim (L ^ 2) (H ^ a) := by
      have hL2inv : (L ^ 2)⁻¹ = (L ^ 2) ^ (-1 : ℤ) := (zpow_neg_one _).symm
      rw [hL2inv, intersection_zpow_left π dim (L ^ 2) (H ^ a) (-1)]
      ring
    have hinvLL : intersection π dim (L ^ 2)⁻¹ (L ^ 2)⁻¹ = intersection π dim (L ^ 2) (L ^ 2) := by
      rw [hinv (L ^ 2)⁻¹, intersection_comm, hinv (L ^ 2), neg_neg]
    rw [h1, hHa, hinv (H ^ a), hinv', hinvLL, eHaL, eHaL', hzpowLL]
    ring
  have ha0z : (a₀ : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha₀
  have ha_ge : 4 * vLL + 2 * hL_int + 2 ≤ (a : ℤ) := by
    dsimp [a₀] at ha0z
    have h1 : 4 * vLL ≤ ((4 * vLL).natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact le_abs_self _
    have h2 : 2 * hL_int ≤ ((2 * hL_int).natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact le_abs_self _
    omega
  have hdH_pos : 0 < intersection π dim H (H ^ a / L ^ 2) := by
    rw [hdH_eq]
    have hvH1 : 1 ≤ vH := by omega
    have ha1z : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha_pos
    have hmul : (a : ℤ) * 1 ≤ (a : ℤ) * vH := mul_le_mul_of_nonneg_left hvH1 (by omega)
    rw [mul_one] at hmul
    omega
  have hgap1 : 1 ≤ (a : ℤ) * intersection π dim H (H ^ a / L ^ 2) -
      intersection π dim (H ^ a / L ^ 2) (H ^ a / L ^ 2) := by
    rw [hdH_eq, hdB_eq]
    have h1 : 1 ≤ hL_int := hHL
    have ha1z : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha_pos
    have hmul : (a : ℤ) * 1 ≤ (a : ℤ) * hL_int := mul_le_mul_of_nonneg_left h1 (by omega)
    rw [mul_one] at hmul
    have heq : (a : ℤ) * ((a : ℤ) * vH - 2 * hL_int) -
        ((a : ℤ) ^ 2 * vH - 4 * (a : ℤ) * hL_int + 4 * vLL) =
        2 * ((a : ℤ) * hL_int) - 4 * vLL := by ring
    rw [heq]
    omega
  have hkey : (a : ℤ) ^ 2 * vH -
      2 * (a : ℤ) * intersection π dim H (H ^ a / L ^ 2) +
      intersection π dim (H ^ a / L ^ 2) (H ^ a / L ^ 2) =
      4 * intersection π dim L L := by
    rw [hdH_eq, hdB_eq]; dsimp [vLL]; ring
  exact ⟨a, ha_pos, ha_va, hdH_pos, hgap1, hkey⟩

omit [AlgebraicGeometry.IsIntegral W] [Smooth π] dim in
private theorem hd_diff_connected {C : Scheme.{0}} [Nonempty C] [AlgebraicGeometry.IsIntegral C]
    (ρ : C ⟶ Sp K) [IsProjective ρ] (dimC : topologicalKrullDim C = 1)
    {H : C.Line} (hH : H.IsVeryAmple ρ) (Q : C.Line) :
    ∀ᶠ k : ℤ in atTop, hd ρ (H ^ k * Q) - hd ρ (H ^ k) = degree Q := by
  have : Nontrivial C := nontrivial_of_dim (by rw [dimC]; decide)
  have hdH_pos : 0 < degree H := degree_pos ρ dimC hH
  obtain ⟨b₀, c₀, hsec⟩ := section_difference ρ dimC
  have hdeg_one : degree (1 : C.Line) = 0 := by
    have h := degree_mul ρ dimC 1 1; rw [one_mul] at h; omega
  have hdeg_pow : ∀ (k : ℕ), degree (H ^ k) = (k : ℤ) * degree H := fun k => by
    induction k with
    | zero => rw [pow_zero, hdeg_one]; simp
    | succ k ih => rw [pow_succ, degree_mul ρ dimC, ih]; push_cast; ring
  let N : ℕ := (max 0 (b₀ - degree Q)).natAbs + (max 0 b₀).natAbs + 1
  filter_upwards [eventually_ge_atTop (N : ℤ)] with k hk
  have hNz : (N : ℤ) ≤ k := hk
  have hk0 : 0 ≤ k := le_trans (Int.natCast_nonneg N) hNz
  rw [← Int.toNat_of_nonneg hk0, zpow_natCast]
  let kN : ℕ := k.toNat
  have hkN_eq : (kN : ℤ) = k := Int.toNat_of_nonneg hk0
  have hN_le : N ≤ kN := by
    have : (N : ℤ) ≤ (kN : ℤ) := by rw [hkN_eq]; exact hNz
    exact_mod_cast this
  have hN_pos : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hkN_ge1 : (1 : ℤ) ≤ (kN : ℤ) := by exact_mod_cast (hN_pos.trans hN_le)
  have hdH_ge1 : (1 : ℤ) ≤ degree H := by omega
  have hgt1 : b₀ < degree (H ^ kN) := by
    rw [hdeg_pow]
    have h1 : max 0 b₀ ≤ ((max 0 b₀).natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact le_abs_self _
    have h2 : ((max 0 b₀).natAbs : ℤ) < (N : ℤ) := by
      have hlt : (max 0 b₀).natAbs < N := Nat.lt_succ_of_le (Nat.le_add_left _ _)
      exact_mod_cast hlt
    have h3 : (N : ℤ) ≤ (kN : ℤ) := by exact_mod_cast hN_le
    have hb0 : b₀ < (kN : ℤ) := by linarith [le_max_right 0 b₀]
    nlinarith
  have hgt2 : b₀ < degree (H ^ kN * Q) := by
    rw [degree_mul ρ dimC, hdeg_pow]
    have h1 : max 0 (b₀ - degree Q) ≤ ((max 0 (b₀ - degree Q)).natAbs : ℤ) := by
      rw [Int.natCast_natAbs]; exact le_abs_self _
    have h2 : ((max 0 (b₀ - degree Q)).natAbs : ℤ) < (N : ℤ) := by
      have hlt : (max 0 (b₀ - degree Q)).natAbs < N := Nat.lt_succ_of_le (Nat.le_add_right _ _)
      exact_mod_cast hlt
    have h3 : (N : ℤ) ≤ (kN : ℤ) := by exact_mod_cast hN_le
    have hb0 : b₀ - degree Q < (kN : ℤ) := by linarith [le_max_right 0 (b₀ - degree Q)]
    nlinarith
  have hs1 := hsec (H ^ kN) hgt1
  have hs2 := hsec (H ^ kN * Q) hgt2
  rw [hdeg_pow] at hs1
  rw [degree_mul ρ dimC, hdeg_pow] at hs2
  linarith

include π dim in
private theorem deg_eq_inter_connected {Y : Scheme.{0}} [Nonempty Y] [AlgebraicGeometry.IsIntegral Y]
    (j : Y ⟶ W) [IsClosedImmersion j] [Smooth (j ≫ π)] (dimY : topologicalKrullDim Y = 1)
    {H Bt : W.Line} (hH : H.IsVeryAmple π)
    {sBt : W.Raw} (hcB : Cut j Bt sBt) (M : W.Line) :
    degree (j.lineMap M) = intersection π dim M Bt := by
  have : IsProjective j := IsProjective.of_isClosedImmersion j
  have : IsProjective (j ≫ π) := inferInstance
  let πY : Y ⟶ Sp K := j ≫ π
  let H_Y : Y.Line := j.lineMap H
  let Bt_Y : Y.Line := j.lineMap Bt
  have hH_Y : H_Y.IsVeryAmple πY := hH.pull_immersion j
  have hdeg_ev : ∀ᶠ k : ℤ in atTop,
      hd πY (H_Y ^ k * Bt_Y * j.lineMap M) - hd πY (H_Y ^ k * Bt_Y) = degree (j.lineMap M) :=
    eventually_degree πY dimY hH_Y Bt_Y (j.lineMap M)
  obtain ⟨k, hk1, hk2, hdeg, hsec⟩ :=
    ((hcB.eventually hH (1 * Bt * M)).and
      ((hcB.eventually hH (1 * Bt)).and
        (hdeg_ev.and (intersection_section_formula π hH dim Bt M 1)))).exists
  have e1 : H ^ k * (1 * Bt * M) / Bt = H ^ k * M := by
    rw [mul_assoc (1 : W.Line) Bt M, one_mul, mul_comm Bt M, ← mul_assoc,
      div_eq_mul_inv, mul_assoc, mul_inv_cancel, mul_one]
  have e2 : H ^ k * (1 * Bt) / Bt = H ^ k := by
    rw [one_mul, div_eq_mul_inv, mul_assoc, mul_inv_cancel, mul_one]
  have e3 : H ^ k * (1 * Bt * M) = H ^ k * Bt * M := by rw [one_mul, mul_assoc]
  have e4 : H ^ k * (1 * Bt) = H ^ k * Bt := by rw [one_mul]
  rw [e1, e3] at hk1
  rw [e2, e4] at hk2
  simp only [map_mul, map_zpow] at hk1 hk2
  unfold sectionDifference at hsec
  have hk1' : hd π (H ^ k * Bt * M) - hd π (H ^ k * M) = hd πY (H_Y ^ k * Bt_Y * j.lineMap M) := hk1
  have hk2' : hd π (H ^ k * Bt) - hd π (H ^ k) = hd πY (H_Y ^ k * Bt_Y) := hk2
  simp only [mul_one, mul_assoc] at hsec hk1' hk2' hdeg
  rw [hk1', hk2', hdeg] at hsec
  rw [intersection_comm]
  exact hsec

omit [AlgebraicGeometry.IsIntegral W] [Smooth π] dim in
private theorem curve_hd_le_connected {Y : Scheme.{0}} [Nonempty Y] [AlgebraicGeometry.IsIntegral Y]
    (j : Y ⟶ W) [IsClosedImmersion j] [Smooth (j ≫ π)] (dimY : topologicalKrullDim Y = 1)
    {H : W.Line} (hH : H.IsVeryAmple π) :
    ∃ K₀ : ℕ, ∀ M : W.Line, 0 ≤ degree (j.lineMap M) →
      hd (j ≫ π) (j.lineMap M) ≤ degree (j.lineMap M) + (K₀ : ℤ) := by
  have : IsProjective j := IsProjective.of_isClosedImmersion j
  have : IsProjective (j ≫ π) := inferInstance
  let πY : Y ⟶ Sp K := j ≫ π
  let H_Y : Y.Line := j.lineMap H
  have hH_Y : H_Y.IsVeryAmple πY := hH.pull_immersion j
  have hdH_pos : 0 < degree H_Y := degree_pos πY dimY hH_Y
  obtain ⟨b₀, c₀, hsec⟩ := section_difference πY dimY
  have hdeg_one_Y : degree (1 : Y.Line) = 0 := by
    have h := degree_mul πY dimY 1 1; rw [one_mul] at h; omega
  have hdeg_pow_Y : ∀ (Q : Y.Line) (k : ℕ), degree (Q ^ k) = (k : ℤ) * degree Q := fun Q k => by
    induction k with
    | zero => rw [pow_zero, hdeg_one_Y]; simp
    | succ k ih => rw [pow_succ, degree_mul πY dimY, ih]; push_cast; ring
  let K₀ : ℕ := (max 0 b₀).natAbs + (degree H_Y).natAbs + (max 0 c₀).natAbs
  have hK₀_ge : max 0 b₀ + degree H_Y + max 0 c₀ ≤ (K₀ : ℤ) := by
    have h1 : max 0 b₀ ≤ ((max 0 b₀).natAbs : ℤ) := by
      rw [Int.natCast_natAbs]; exact le_abs_self _
    have h2 : degree H_Y ≤ ((degree H_Y).natAbs : ℤ) := by
      rw [Int.natCast_natAbs]; exact le_abs_self _
    have h3 : max 0 c₀ ≤ ((max 0 c₀).natAbs : ℤ) := by
      rw [Int.natCast_natAbs]; exact le_abs_self _
    dsimp [K₀]; omega
  refine ⟨K₀, fun M hnn => ?_⟩
  set Q : Y.Line := j.lineMap M
  by_cases hgt : b₀ < degree Q
  · rw [hsec Q hgt]
    have hc_le : c₀ ≤ max 0 c₀ := le_max_right 0 c₀
    have hb_nn : (0 : ℤ) ≤ max 0 b₀ := le_max_left 0 b₀
    have hq_le : degree Q ≤ max 0 (degree Q) := le_max_right 0 (degree Q)
    linarith
  · have hle : degree Q ≤ b₀ := le_of_not_gt hgt
    let r : ℕ := (b₀ - degree Q).toNat
    have hr_eq : (r : ℤ) = b₀ - degree Q := by dsimp [r]; exact Int.toNat_of_nonneg (by linarith)
    let dN : ℕ := (degree H_Y).natAbs
    have hdN_pos : 0 < dN := by dsimp [dN]; omega
    have hdN_eq : (dN : ℤ) = degree H_Y := by
      dsimp [dN]; rw [Int.natCast_natAbs, abs_of_nonneg hdH_pos.le]
    let k : ℕ := r / dN + 1
    have hk_gt : b₀ < degree (Q * H_Y ^ k) := by
      rw [degree_mul πY dimY, hdeg_pow_Y]
      have hlt : r < k * dN := by dsimp [k]; rw [mul_comm]; exact Nat.lt_mul_div_succ r hdN_pos
      have hltz : (r : ℤ) < (k : ℤ) * degree H_Y := by
        have h1 : (r : ℤ) < ((k * dN : ℕ) : ℤ) := by exact_mod_cast hlt
        push_cast at h1; rwa [hdN_eq] at h1
      linarith
    have hk_le : degree (Q * H_Y ^ k) ≤ max 0 b₀ + degree H_Y := by
      rw [degree_mul πY dimY, hdeg_pow_Y]
      have hle_d : k * dN ≤ r + dN := by
        dsimp [k]; have hdiv := Nat.div_mul_le_self r dN; rw [Nat.succ_mul]; omega
      have hlez : (k : ℤ) * degree H_Y ≤ (r : ℤ) + degree H_Y := by
        have h1 : ((k * dN : ℕ) : ℤ) ≤ ((r + dN : ℕ) : ℤ) := by exact_mod_cast hle_d
        push_cast at h1; rwa [hdN_eq] at h1
      have hb_le : b₀ ≤ max 0 b₀ := le_max_right 0 b₀
      linarith
    have hhd_eq : hd πY (Q * H_Y ^ k) = degree (Q * H_Y ^ k) + c₀ := hsec _ hk_gt
    have hhd_le : hd πY Q ≤ hd πY (Q * H_Y ^ k) :=
      hd_le_mul πY (hH_Y.globallyGenerated.pow k).eff Q
    have hc_le : c₀ ≤ max 0 c₀ := le_max_right 0 c₀
    have hmax_nn : (0 : ℤ) ≤ max 0 (degree Q) := le_max_left 0 _
    linarith

section BertiniConnected

private theorem evalGen_sections_injective {k : Type} [Field k] {C : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral C] (_ρ : C ⟶ Sp k) :
    Function.Injective (C.𝒪.eval (Sheets.const (TopSite C) Unit) (genericPoint C) ()) := by
  intro a b hab
  let m : Sh.Hom ((TopSite C).yon ⊤) ⟨fun _ => Unit, Sheets.const (TopSite C) Unit⟩ :=
    ⟨fun _ _ => (), fun V _ _ => Sheets.global_const _ () V⟩
  have h1 : (C.secEquiv ⊤).symm (C.𝒪.pre m a) = (C.secEquiv ⊤).symm (C.𝒪.pre m b) := by
    apply germ_injective_of_isIntegral C (genericPoint C) (U := ⊤) (Set.mem_univ _)
    change C.germOs ⊤ (genericPoint C) (Set.mem_univ _) ((C.secEquiv ⊤).symm (C.𝒪.pre m a)) =
      C.germOs ⊤ (genericPoint C) (Set.mem_univ _) ((C.secEquiv ⊤).symm (C.𝒪.pre m b))
    erw [C.germOs_secEquiv_symm, C.germOs_secEquiv_symm]
    exact hab
  apply Sheets.Hom.ext
  funext x u
  have hx := congrArg (fun s : Γ(C, ⊤) => C.germOs ⊤ x (Set.mem_univ x) s) h1
  erw [C.germOs_secEquiv_symm, C.germOs_secEquiv_symm] at hx
  exact hx

private theorem hd_one_eq_one {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral C] (ρ : C ⟶ Sp k) [IsProjective ρ] :
    hd ρ 1 = 1 := by
  have := IsProjective.isProper ρ
  let R : Type := C.𝒪.Sections
  let : Algebra k R := ρ.spSections.toAlgebra
  have hS_fin : Module.Finite k R :=
    OAI.NumberTheory.Vojta.Geometry.Numerical.finite_S ρ (1 : C.Line).fp
  let evalGen : R →+* C.Os (genericPoint C) :=
    C.𝒪.eval (Sheets.const (TopSite C) Unit) (genericPoint C) ()
  have hinj : Function.Injective evalGen := evalGen_sections_injective ρ
  have : Nontrivial R := ⟨⟨0, 1, fun h => by
    have h1 : (0 : C.Os (genericPoint C)) = 1 := congrArg evalGen h
    exact zero_ne_one h1⟩⟩
  have : NoZeroDivisors R := ⟨fun {a b} hab => by
    have hmul : evalGen (a * b) = evalGen a * evalGen b := map_mul evalGen a b
    rw [hab, map_zero] at hmul
    rcases mul_eq_zero.mp hmul.symm with ha | hb
    · exact Or.inl (hinj (ha.trans (map_zero evalGen).symm))
    · exact Or.inr (hinj (hb.trans (map_zero evalGen).symm))⟩
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  have hfield : IsField R := by
    refine ⟨exists_pair_ne R, mul_comm, fun {a} ha => ?_⟩
    have hinj_mul : Function.Injective (LinearMap.mulLeft k a) :=
      fun x y hxy => mul_left_cancel₀ ha hxy
    have hbij : Function.Bijective (LinearMap.mulLeft k a) :=
      ⟨hinj_mul, LinearMap.injective_iff_surjective.mp hinj_mul⟩
    obtain ⟨b, hb⟩ := hbij.2 1
    exact ⟨b, hb⟩
  let : Field R := hfield.toField
  have hsurj : Function.Surjective (algebraMap k R) := fun a => by
    have hint : IsIntegral k a := Algebra.IsIntegral.isIntegral a
    have hdeg_pos : 0 < (minpoly k a).natDegree := minpoly.natDegree_pos hint
    have hne : minpoly k a ≠ 0 := minpoly.ne_zero hint
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (minpoly k a) (by
      rw [Polynomial.degree_eq_natDegree hne]
      intro h0
      exact ne_of_gt hdeg_pos (WithBot.coe_injective h0))
    have hdvd : (Polynomial.X - Polynomial.C r) ∣ minpoly k a :=
      Polynomial.dvd_iff_isRoot.mpr hr
    obtain ⟨q, hq⟩ := hdvd
    have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hne)
    have hq_unit : IsUnit q := by
      have hirr : Irreducible (minpoly k a) := minpoly.irreducible hint
      rcases hirr.isUnit_or_isUnit hq with h1 | h2
      · exact (Polynomial.not_isUnit_X_sub_C r h1).elim
      · exact h2
    have hq_deg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
    have hq_C : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
    set c0 : k := q.coeff 0
    have hlin : minpoly k a = Polynomial.X - Polynomial.C r := by
      have hmul_eq : minpoly k a = (Polynomial.X - Polynomial.C r) * Polynomial.C c0 := by
        rw [hq, hq_C]
      have hlead : ((Polynomial.X - Polynomial.C r) * Polynomial.C c0).leadingCoeff = 1 := by
        rw [← hmul_eq]; exact (minpoly.monic hint).leadingCoeff
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        (Polynomial.monic_X_sub_C r).leadingCoeff, one_mul] at hlead
      rw [hmul_eq, hlead, map_one, mul_one]
    have haeval := minpoly.aeval k a
    rw [hlin, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at haeval
    exact ⟨r, haeval.symm⟩
  have hfin1 : Module.finrank k R = 1 := by
    let e : k ≃ₗ[k] R := LinearEquiv.ofBijective (Algebra.linearMap k R)
      ⟨RingHom.injective (algebraMap k R), hsurj⟩
    rw [e.symm.finrank_eq, Module.finrank_self]
  change (Module.finrank k R : ℤ) = 1
  rw [hfin1]; norm_cast

private theorem hd_one_ge_one {k : Type} [Field k] {C : Scheme.{0}} [Nonempty C]
    (ρ : C ⟶ Sp k) [IsProjective ρ] : 1 ≤ hd ρ 1 := by
  have : Module.Finite k (OAI.NumberTheory.Vojta.Geometry.Numerical.S ρ (1 : C.Line).toMod) :=
    OAI.NumberTheory.Vojta.Geometry.Numerical.finite_S ρ (1 : C.Line).fp
  by_contra hlt
  push Not at hlt
  have hfin0 : Module.finrank k (OAI.NumberTheory.Vojta.Geometry.Numerical.S ρ (1 : C.Line).toMod) = 0 := by
    change (Module.finrank k (OAI.NumberTheory.Vojta.Geometry.Numerical.S ρ (1 : C.Line).toMod) : ℤ) < 1 at hlt
    omega
  have : Subsingleton (OAI.NumberTheory.Vojta.Geometry.Numerical.S ρ (1 : C.Line).toMod) :=
    Module.finrank_zero_iff.mp hfin0
  let s₁ : OAI.NumberTheory.Vojta.Geometry.Numerical.S ρ (1 : C.Line).toMod := 0
  let s₂ : OAI.NumberTheory.Vojta.Geometry.Numerical.S ρ (1 : C.Line).toMod :=
    (1 : C.Line).sectionOfReg (1 : C.Raw) (LineBundle.reg_one _)
  have hseq : s₁ = s₂ := Subsingleton.elim s₁ s₂
  let c : C := Classical.arbitrary C
  have hs1 : (0 : C.Os c) = s₁.app c () := rfl
  have hs2 : s₂.app c () = (1 : C.Os c) := by
    have h2 := (1 : C.Line).sectionOfReg_apply (1 : C.Raw) (LineBundle.reg_one _) c ()
    exact h2
  exact one_ne_zero (by rw [← hs2, ← hseq, ← hs1])

private theorem hd_one_pos_of_clopen {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}}
    [Nonempty C] (ρ : C ⟶ Sp k) [IsProjective ρ] [Smooth ρ]
    (h1 : hd ρ 1 = 1) : ConnectedSpace C := by
  have hge : ∀ (U : C.Opens) (hS : IsClopen (U : Set C)), (U : Set C).Nonempty →
      1 ≤ hd (U.ι ≫ ρ) 1 := by
    intro U hS ⟨x, hxS⟩
    have : IsClosedImmersion U.ι :=
      ⟨⟨U.ι.isOpenEmbedding.isEmbedding, U.range_ι.symm ▸ hS.isClosed⟩⟩
    have : IsProjective U.ι := IsProjective.of_isClosedImmersion U.ι
    have : IsProjective (U.ι ≫ ρ) := inferInstance
    have : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ ρ)
    have : Nonempty U.toScheme := ⟨⟨x, hxS⟩⟩
    have : Smooth (U.ι ≫ ρ) := inferInstance
    have hirr : IsIrreducible (connectedComponent (⟨x, hxS⟩ : U.toScheme)) :=
      (U.ι ≫ ρ).irreducible_connectedComponent_of_smooth ⟨x, hxS⟩
    let cU : Set U.toScheme := connectedComponent ⟨x, hxS⟩
    have hs_mem : cU ∈ irreducibleComponents U.toScheme := by
      have heq := Scheme.connectedComponent_eq (U.ι ≫ ρ).isDomain_os
        (irreducibleComponent_mem_irreducibleComponents (⟨x, hxS⟩ : U.toScheme))
        mem_irreducibleComponent
      dsimp only [cU]
      rw [heq]
      exact irreducibleComponent_mem_irreducibleComponents (⟨x, hxS⟩ : U.toScheme)
    have hcU : IsClopen cU := Scheme.isClopen_component (U.ι ≫ ρ).isDomain_os hs_mem
    let ZU : U.toScheme.Opens := ⟨cU, hcU.isOpen⟩
    let WU : U.toScheme.Opens := ⟨cUᶜ, hcU.compl.isOpen⟩
    have : IsClosedImmersion ZU.ι :=
      ⟨⟨ZU.ι.isOpenEmbedding.isEmbedding, ZU.range_ι.symm ▸ hcU.isClosed⟩⟩
    have : IsClosedImmersion WU.ι :=
      ⟨⟨WU.ι.isOpenEmbedding.isEmbedding, WU.range_ι.symm ▸ hcU.compl.isClosed⟩⟩
    have : IsProjective ZU.ι := IsProjective.of_isClosedImmersion ZU.ι
    have : IsProjective (ZU.ι ≫ U.ι ≫ ρ) := inferInstance
    have hneZ : Nonempty ZU.toScheme := ⟨⟨⟨x, hxS⟩, mem_connectedComponent⟩⟩
    have : Smooth (ZU.ι ≫ U.ι ≫ ρ) := inferInstance
    have hZU_conn : ConnectedSpace ZU.toScheme :=
      { toPreconnectedSpace := isPreconnected_iff_preconnectedSpace.mp hirr.2.isPreconnected
        toNonempty := hneZ }
    have : AlgebraicGeometry.IsIntegral ZU.toScheme := (ZU.ι ≫ U.ι ≫ ρ).isIntegral_of_smooth
    have hsp := hd_split (π := U.ι ≫ ρ) (j := ZU.ι) (i := WU.ι)
      (by rw [ZU.range_ι, WU.range_ι]; rfl) 1
    have h1Z := hd_one_eq_one (ZU.ι ≫ U.ι ≫ ρ)
    have h2W := hd_nonneg (WU.ι ≫ U.ι ≫ ρ) 1
    have hm1 : (Scheme.Hom.lineMap ZU.ι) 1 = 1 := map_one (Scheme.Hom.lineMap ZU.ι)
    have hm2 : (Scheme.Hom.lineMap WU.ι) 1 = 1 := map_one (Scheme.Hom.lineMap WU.ι)
    rw [hm1, hm2] at hsp
    omega
  by_contra hnc
  have hnp : ¬ PreconnectedSpace C := fun h => hnc (@ConnectedSpace.mk C _ h ‹Nonempty C›)
  rw [preconnectedSpace_iff_clopen] at hnp
  push Not at hnp
  obtain ⟨u, hu, ⟨x, hxu⟩, hne_univ⟩ := hnp
  let U : C.Opens := ⟨u, hu.isOpen⟩
  let V : C.Opens := ⟨uᶜ, hu.compl.isOpen⟩
  have : IsClosedImmersion U.ι :=
    ⟨⟨U.ι.isOpenEmbedding.isEmbedding, U.range_ι.symm ▸ hu.isClosed⟩⟩
  have : IsClosedImmersion V.ι :=
    ⟨⟨V.ι.isOpenEmbedding.isEmbedding, V.range_ι.symm ▸ hu.compl.isClosed⟩⟩
  have hsp := hd_split (π := ρ) (j := U.ι) (i := V.ι)
    (by rw [U.range_ι, V.range_ι]; rfl) 1
  have h1U : 1 ≤ hd (U.ι ≫ ρ) 1 := hge U hu ⟨x, hxu⟩
  have h1V : 1 ≤ hd (V.ι ≫ ρ) 1 := hge V hu.compl (Set.nonempty_compl.mpr hne_univ)
  have hm1 : (Scheme.Hom.lineMap U.ι) 1 = 1 := map_one (Scheme.Hom.lineMap U.ι)
  have hm2 : (Scheme.Hom.lineMap V.ι) 1 = 1 := map_one (Scheme.Hom.lineMap V.ι)
  rw [hm1, hm2] at hsp
  omega

end BertiniConnected

include π dim in
private theorem exists_smooth_integral_cut [CharZero K] (hp : Pure π 2)
    {B : W.Line} (hB : B.IsVeryAmple π) :
    ∃ (Y : Scheme.{0}) (_ : Nonempty Y) (_ : AlgebraicGeometry.IsIntegral Y)
      (j : Y ⟶ W) (_ : IsClosedImmersion j) (_ : Smooth (j ≫ π))
      (_ : Pure (j ≫ π) 1) (s : W.Raw), Cut j B s := by
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : Nontrivial W := nontrivial_of_dim (by rw [dim]; decide)
  obtain ⟨Y, hYne, j, hj, _, hYsm, hpY, sB, hcB⟩ := hyperplane hB hp
  let _ : Nonempty Y := hYne
  let _ : Smooth (j ≫ π) := hYsm
  have : IsProjective j := IsProjective.of_isClosedImmersion j
  have : IsProjective (j ≫ π) := inferInstance
  have hsub_inv : Subsingleton ((1 / B).toMod.H 1) :=
    DML.KodairaHOneVanish.subsingleton_H_one_inv_of_isVeryAmple π dim hp hB
  let L1 : Y.Line := j.lineMap (1 : W.Line)
  let v : (1 : W.Line).toMod.Hom (j.map𝒪.pushMod L1.toMod) :=
    (j.map𝒪.mapLine (1 : W.Line)).transpose
  have hcounit (y : Y) (a : W.Os (j y)) :
      j.map𝒪.counitMod L1.toMod y (v (j y) a) = j.mapOs y a :=
    (j.map𝒪.mapLine (1 : W.Line)).counitMod_transpose y a
  have hbij (y : Y) : Bijective (j.map𝒪.counitMod L1.toMod y) :=
    (j.map𝒪.isPush_counitMod L1.toMod).bijective_of_isInducing
      (IsClosedImmersion.isClosedEmbedding j).isInducing y
  have hsub {x : W} (hx : x ∉ Set.range j) :
      Subsingleton (j.map𝒪.pushMod L1.toMod x) :=
    ((ModSh.Map.isPush_iff_isClosedEmbedding (IsClosedImmersion.isClosedEmbedding j)).mp
      (j.map𝒪.isPush_counitMod L1.toMod)).2 x hx
  have hsurj_v (x : W) : Surjective (v x) := by
    by_cases hx : x ∈ Set.range j
    · obtain ⟨y, rfl⟩ := hx
      intro b
      obtain ⟨a, ha⟩ := j.stalkMap_surjective y (j.map𝒪.counitMod L1.toMod y b)
      exact ⟨a, (hbij y).1 ((hcounit y a).trans ha)⟩
    · exact fun _ => ⟨0, (hsub hx).allEq _ _⟩
  have hsupp : (j.ker.support : Set W) = Set.range j :=
    j.support_ker.trans (IsClosedImmersion.isClosedEmbedding j).isClosed_range.closure_eq
  have hv0 (x : W) (a : W.Os x) : v x a = 0 ↔ a ∈ j.ker.stalk x := by
    by_cases hx : x ∈ Set.range j
    · obtain ⟨y, rfl⟩ := hx
      rw [← (hbij y).1.eq_iff, hcounit, map_zero, j.stalk_ker]
      rfl
    · have hsubx := hsub hx
      rw [← hsupp] at hx
      have htop : j.ker.stalk x = ⊤ := not_ne_iff.mp
        (mt j.ker.mem_support_iff_stalk_ne_top.mpr hx)
      rw [htop]
      exact ⟨fun _ => trivial, fun _ => Subsingleton.elim ..⟩
  have hreg : ((1 / B)⁻¹ * 1).Reg sB := by
    rw [inv_div, div_mul_cancel]
    exact hcB.reg
  let u : (1 / B).toMod.Hom (1 : W.Line).toMod :=
    ModSh.homOfLine sB (fun x _ => hreg x)
  have hses : ModSh.ShortExact u v := by
    refine ⟨fun x => (hcB.regular x).right, fun x a => ?_, hsurj_v⟩
    rw [hv0, hcB.stalk, Ideal.mem_span_singleton']
    rfl
  have hrest : hd π 1 - hd π (1 / B) = hd (j ≫ π) 1 := by
    have hL1 : (1 : Y.Line).toMod = L1.toMod := congrArg LineBundle.toMod (map_one j.lineMap).symm
    rw [hd, hd, hd, hL1, ← h0_push π j L1.toMod]
    have hfin1 := finite_S π (1 : W.Line).fp
    have hfinP := finite_S π (L1.fp.pushMod j)
    let mapu : S π (1 / B).toMod →ₗ[K] S π (1 : W.Line).toMod :=
      { toFun := u.sections
        map_add' := map_add _
        map_smul' := fun c x => u.sections.map_smul (π.spSections c) x }
    let mapv : S π (1 : W.Line).toMod →ₗ[K] S π (j.map𝒪.pushMod L1.toMod) :=
      { toFun := v.sections
        map_add' := map_add _
        map_smul' := fun c x => v.sections.map_smul (π.spSections c) x }
    have hex : Exact u.sections v.sections := by
      intro x
      rw [← (j.map𝒪.pushMod L1.toMod).hZero.injective.eq_iff, map_zero,
        ← ModSh.Hom.H_hZero, hses.les.mid 0]
      unfold Set.range
      change (∃ a, _) ↔ _
      rw [(1 / B).toMod.hZero.surjective.exists]
      simp_rw [ModSh.Hom.H_hZero, (1 : W.Line).toMod.hZero.injective.eq_iff]
      rfl
    have hex' : Exact mapu mapv := hex
    have hinj : Injective mapu := by
      change Injective ⇑u.sections
      intro s₁ s₂ hst
      ext x
      exact hses.inj x (congrArg (fun a => a.app x ()) hst)
    have hsurj_mv : Surjective mapv := by
      change Surjective ⇑v.sections
      intro y
      let z := (j.map𝒪.pushMod L1.toMod).hZero y
      have hcz : hses.conn (show (0 : ℤ) + 1 = 1 from rfl) z = 0 :=
        @Subsingleton.elim _ hsub_inv (hses.conn (show (0 : ℤ) + 1 = 1 from rfl) z) 0
      obtain ⟨w, hw⟩ := (hses.les.right (show (0 : ℤ) + 1 = 1 from rfl) z).mp hcz
      refine ⟨(1 : W.Line).toMod.hZero.symm w, ?_⟩
      apply (j.map𝒪.pushMod L1.toMod).hZero.injective
      rw [← ModSh.Hom.H_hZero, AddEquiv.apply_symm_apply, hw]
    have hrank : h0 π (1 : W.Line).toMod - h0 π (1 / B).toMod =
        (Module.finrank K mapv.range : ℤ) := by
      rw [h0, h0, ← mapv.finrank_range_add_finrank_ker,
        hex'.linearMap_ker_eq, LinearMap.finrank_range_of_inj hinj, Nat.cast_add, add_sub_cancel_right]
    rw [hrank, h0, LinearMap.range_eq_top.mpr hsurj_mv, finrank_top]
  have h1W : hd π 1 = 1 := hd_one_eq_one π
  have hnn_inv : 0 ≤ hd π (1 / B) := hd_nonneg π (1 / B)
  have h1Y_ge : 1 ≤ hd (j ≫ π) 1 := hd_one_ge_one (j ≫ π)
  have h1Y : hd (j ≫ π) 1 = 1 := by omega
  have : ConnectedSpace Y := hd_one_pos_of_clopen (j ≫ π) h1Y
  have : AlgebraicGeometry.IsIntegral Y := (j ≫ π).isIntegral_of_smooth
  exact ⟨Y, hYne, inferInstance, j, hj, hYsm, hpY, sB, hcB⟩

include π dim in
theorem big_of_pos_intersection [CharZero K] {H L : W.Line} (hH : H.IsVeryAmple π)
    (hLL : 0 < intersection π dim L L) (hHL : 0 < intersection π dim H L) :
    Big L := by
  have := IsProjective.isProper π
  have : Infinite K := infinite_of_isAlgClosed K
  have : Nontrivial W := nontrivial_of_dim (by rw [dim]; decide)
  let vH : ℤ := intersection π dim H H
  have hvH : 0 < vH := very_ample_intersection_pos π dim hH
  obtain ⟨a, ha_pos, ha_va, hdH_pos, hgap1, hkey⟩ := pos_cone_intersections π dim hH hLL hHL
  let B : W.Line := H ^ a / L ^ 2
  have hB : B.IsVeryAmple π := ha_va
  let dH : ℤ := intersection π dim H B
  let dB : ℤ := intersection π dim B B
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((ample_of_very hB).eventually_isVeryAmple_mul 1 π)
  let t : ℕ := max 1 m
  have ht_pos : 1 ≤ t := le_max_left 1 m
  have hBt : (B ^ t).IsVeryAmple π := by simpa using hm t (le_max_right 1 m)
  have hp : Pure π 2 := fun x => by
    have h := π.rdim_eq_dim x
    rw [dim] at h
    exact_mod_cast h
  obtain ⟨Y, hYne, _, j, hj, hYsm, hpY, sBt, hcB⟩ := exists_smooth_integral_cut π dim hp hBt
  let _ : Nonempty Y := hYne
  let _ : Smooth (j ≫ π) := hYsm
  have : IsProjective j := IsProjective.of_isClosedImmersion j
  have : IsProjective (j ≫ π) := inferInstance
  have dimY : topologicalKrullDim Y = 1 := hpY.dim
  let πY : Y ⟶ Sp K := j ≫ π
  let Bt : W.Line := B ^ t
  let H_Y : Y.Line := j.lineMap H
  let Bt_Y : Y.Line := j.lineMap Bt
  have hdegH : intersection π dim H Bt = (t : ℤ) * dH := by
    dsimp only [Bt, dH]
    rw [← zpow_natCast B t, intersection_zpow]
  have hdegBt : intersection π dim Bt Bt = (t : ℤ) ^ 2 * dB := by
    dsimp only [Bt, dB]
    rw [← zpow_natCast B t, intersection_zpow_left π dim B (B ^ (t : ℤ)) t,
      intersection_zpow π dim B B t]
    ring
  have ht_pos_z : (1 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht_pos
  have ht2_pos : (1 : ℤ) ≤ (t : ℤ) ^ 2 := by nlinarith
  have hdeg_HY : degree H_Y = intersection π dim H Bt :=
    deg_eq_inter_connected π dim j dimY hH hcB H
  have hdeg_BtY : degree Bt_Y = intersection π dim Bt Bt :=
    deg_eq_inter_connected π dim j dimY hH hcB Bt
  have hdeg_pow_Y : ∀ (Q : Y.Line) (k : ℕ), degree (Q ^ k) = (k : ℤ) * degree Q := fun Q k => by
    induction k with
    | zero =>
      rw [pow_zero]
      have h1 := degree_mul πY dimY 1 1
      rw [one_mul] at h1; omega
    | succ k ih => rw [pow_succ, degree_mul πY dimY, ih]; push_cast; ring
  obtain ⟨K₀, hupY⟩ := curve_hd_le_connected π j dimY hH
  let U₀ : ℕ := t ^ 2 * dB.natAbs + 2 * K₀
  have hcurve : ∀ n : ℕ, 1 ≤ n →
      2 * ∑ k ∈ Finset.range n, hd πY (H_Y ^ ((n * (a * t) : ℕ) : ℤ) * (Bt_Y ^ k)⁻¹) ≤
        (t : ℤ) ^ 2 * (2 * (a : ℤ) * dH - dB) * (n : ℤ) ^ 2 + (U₀ : ℤ) * (n : ℤ) := by
    intro n hn1
    have hterm : ∀ k ∈ Finset.range n,
        2 * hd πY (H_Y ^ ((n * (a * t) : ℕ) : ℤ) * (Bt_Y ^ k)⁻¹) ≤
          2 * (((a * t : ℕ) : ℤ) * ((t : ℤ) * dH) * (n : ℤ) - (k : ℤ) * ((t : ℤ) ^ 2 * dB)) + 2 * (K₀ : ℤ) := by
      intro k hk
      let Qk : Y.Line := H_Y ^ ((n * (a * t) : ℕ) : ℤ) * (Bt_Y ^ k)⁻¹
      have hinv : degree (Bt_Y ^ k)⁻¹ = -(k : ℤ) * ((t : ℤ) ^ 2 * dB) := by
        have h1 := degree_mul πY dimY (Bt_Y ^ k) (Bt_Y ^ k)⁻¹
        rw [mul_inv_cancel, hdeg_pow_Y, hdeg_BtY, hdegBt] at h1
        have h0 : degree (1 : Y.Line) = 0 := by
          have := degree_mul πY dimY 1 1; rw [one_mul] at this; omega
        rw [h0] at h1; linarith
      have hdegQk : degree Qk = ((a * t : ℕ) : ℤ) * ((t : ℤ) * dH) * (n : ℤ) - (k : ℤ) * ((t : ℤ) ^ 2 * dB) := by
        dsimp only [Qk]
        rw [degree_mul πY dimY, zpow_natCast, hdeg_pow_Y, hdeg_HY, hdegH, hinv]
        push_cast; ring
      have hnn : 0 ≤ degree Qk := by
        rw [hdegQk]
        have hk_lt : k + 1 ≤ n := Finset.mem_range.mp hk
        have hkz : ((k + 1 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk_lt
        have heq : ((a * t : ℕ) : ℤ) * ((t : ℤ) * dH) * (n : ℤ) - (k : ℤ) * ((t : ℤ) ^ 2 * dB) =
            (t : ℤ) ^ 2 * (((a : ℤ) * dH - dB) * (n : ℤ) + ((n : ℤ) - (k : ℤ)) * dB) := by
          push_cast; ring
        rw [heq]
        have h1 : 1 ≤ (a : ℤ) * dH - dB := hgap1
        have h2 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn1
        have h3 : (1 : ℤ) ≤ (n : ℤ) - (k : ℤ) := by omega
        have hdB_pos : 0 < dB := very_ample_intersection_pos π dim hB
        exact mul_nonneg (sq_nonneg _) (by nlinarith)
      have hQ : j.lineMap (H ^ ((n * (a * t) : ℕ) : ℤ) * (Bt ^ k)⁻¹) = Qk := by
        dsimp only [Qk, H_Y, Bt_Y, Bt]
        rw [map_mul, map_zpow, map_inv, map_pow]
      have hnn' : 0 ≤ degree (j.lineMap (H ^ ((n * (a * t) : ℕ) : ℤ) * (Bt ^ k)⁻¹)) := by
        rw [hQ]; exact hnn
      have hcu := hupY (H ^ ((n * (a * t) : ℕ) : ℤ) * (Bt ^ k)⁻¹) hnn'
      rw [hQ, hdegQk] at hcu
      change 2 * hd πY Qk ≤ _
      linarith only [hcu]
    have hsum := Finset.sum_le_sum hterm
    have hsum' :
        2 * ∑ k ∈ Finset.range n, hd πY (H_Y ^ ((n * (a * t) : ℕ) : ℤ) * (Bt_Y ^ k)⁻¹) ≤
        2 * ((n : ℤ) * (((a * t : ℕ) : ℤ) * ((t : ℤ) * dH) * (n : ℤ)) -
          (∑ k ∈ Finset.range n, (k : ℤ)) * ((t : ℤ) ^ 2 * dB)) +
          2 * (K₀ : ℤ) * (n : ℤ) := by
      have h1 :
          2 * ∑ k ∈ Finset.range n, hd πY (H_Y ^ ((n * (a * t) : ℕ) : ℤ) * (Bt_Y ^ k)⁻¹) ≤
          ∑ k ∈ Finset.range n,
            (2 * (((a * t : ℕ) : ℤ) * ((t : ℤ) * dH) * (n : ℤ) - (k : ℤ) * ((t : ℤ) ^ 2 * dB)) +
              2 * (K₀ : ℤ)) := by
        rw [Finset.mul_sum]; exact hsum
      simp_rw [mul_sub] at h1
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1
      have hsum_a : ∑ _x ∈ Finset.range n, 2 * (((a * t : ℕ) : ℤ) * ((t : ℤ) * dH) * (n : ℤ)) =
          (n : ℤ) * (2 * (((a * t : ℕ) : ℤ) * ((t : ℤ) * dH) * (n : ℤ))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hsum_k : ∑ x ∈ Finset.range n, 2 * ((x : ℤ) * ((t : ℤ) ^ 2 * dB)) =
          2 * ((∑ x ∈ Finset.range n, (x : ℤ)) * ((t : ℤ) ^ 2 * dB)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
      have hsum_K : ∑ _x ∈ Finset.range n, 2 * (K₀ : ℤ) = (n : ℤ) * (2 * (K₀ : ℤ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsum_a, hsum_k, hsum_K] at h1
      linarith only [h1]
    have hlin := sum_range_linear_sub (((a * t : ℕ) : ℤ) * ((t : ℤ) * dH) * (n : ℤ)) ((t : ℤ) ^ 2 * dB) 0 n
    simp only [mul_zero, add_zero] at hlin
    have hlin2 :
        2 * ((n : ℤ) * (((a * t : ℕ) : ℤ) * ((t : ℤ) * dH) * (n : ℤ)) -
          (∑ k ∈ Finset.range n, (k : ℤ)) * ((t : ℤ) ^ 2 * dB)) =
        (t : ℤ) ^ 2 * (2 * (a : ℤ) * dH - dB) * (n : ℤ) ^ 2 + ((t : ℤ) ^ 2 * dB) * (n : ℤ) := by
      have hsub :
          2 * ((n : ℤ) * (((a * t : ℕ) : ℤ) * ((t : ℤ) * dH) * (n : ℤ)) -
            (∑ k ∈ Finset.range n, (k : ℤ)) * ((t : ℤ) ^ 2 * dB)) =
          2 * ∑ j ∈ Finset.range n, (((a * t : ℕ) : ℤ) * ((t : ℤ) * dH) * (n : ℤ) -
            (j : ℤ) * ((t : ℤ) ^ 2 * dB)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
      rw [hsub, hlin]
      push_cast; ring
    have hdB_pos : 0 < dB := very_ample_intersection_pos π dim hB
    have hU0_eq : (U₀ : ℤ) = (t : ℤ) ^ 2 * dB + 2 * (K₀ : ℤ) := by
      dsimp [U₀]; rw [Int.natCast_natAbs, abs_of_nonneg hdB_pos.le]
    rw [hU0_eq, add_mul ((t : ℤ) ^ 2 * dB) (2 * (K₀ : ℤ)) (n : ℤ)]
    rw [hlin2] at hsum'
    simpa only [add_assoc] using hsum'
  have hlead : Leading 2 (fun k : ℤ => hd π (H ^ k)) vH :=
    hd_leading_two_very_ample π dim hH
  obtain ⟨C₀_raw, hC₀_raw⟩ := leading_two_hd_lower hlead
  let C₀ : ℤ := (C₀_raw.natAbs : ℤ)
  obtain ⟨M_c, hM_c⟩ := eventually_atTop.mp hC₀_raw
  have hC₀_ge : ∀ m : ℕ, M_c ≤ m →
      vH * (m : ℤ) ^ 2 - C₀ * (m : ℤ) ≤ 2 * hd π (H ^ (m : ℤ)) := by
    intro m hm
    have h1 := hM_c m hm
    have hle : C₀_raw * (m : ℤ) ≤ C₀ * (m : ℤ) :=
      mul_le_mul_of_nonneg_right (by dsimp [C₀]; rw [Int.natCast_natAbs]; exact le_abs_self _)
        (Int.natCast_nonneg m)
    dsimp [C₀] at hle ⊢
    linarith only [h1, hle]
  let D : ℤ := C₀ * (a : ℤ) * (t : ℤ) + (U₀ : ℤ)
  let N : ℕ := max 1 (max M_c (3 * (D.natAbs + 1)))
  have hquad : ∀ n : ℕ, N ≤ n →
      4 * intersection π dim L L * ((t : ℤ) * (n : ℤ)) ^ 2 - D * (n : ℤ) ≤
        2 * hd π ((L ^ 2) ^ (t * n)) := by
    intro n hnN
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hnN
    let M : ℕ → W.Line := fun k => H ^ ((n * (a * t) : ℕ) : ℤ) * (Bt ^ k)⁻¹
    let b : ℕ → ℤ := fun k => hd πY (j.lineMap (M k))
    have hstep : ∀ k : ℕ, hd π (M k) - hd π (M (k + 1)) ≤ b k := fun k => by
      have hr := (hcB.restriction π (M k)).2.1
      have hdiv : M k / Bt = M (k + 1) := by
        have hBinv : (Bt ^ k)⁻¹ * Bt⁻¹ = (Bt ^ (k + 1))⁻¹ := by rw [pow_succ, mul_inv]
        dsimp [M]; rw [mul_div_assoc, div_eq_mul_inv, hBinv]
      dsimp only [b, πY]; rwa [hdiv] at hr
    have hsum_diff : ∀ m : ℕ, ∑ k ∈ Finset.range m, (hd π (M k) - hd π (M (k + 1))) =
        hd π (M 0) - hd π (M m) := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    have htel : hd π (H ^ ((n * (a * t) : ℕ) : ℤ)) - hd π ((L ^ 2) ^ (t * n)) ≤
        ∑ k ∈ Finset.range n, b k := by
      have hle : ∑ k ∈ Finset.range n, (hd π (M k) - hd π (M (k + 1))) ≤
          ∑ k ∈ Finset.range n, b k := Finset.sum_le_sum fun k _ => hstep k
      have h0 : M 0 = H ^ ((n * (a * t) : ℕ) : ℤ) := by dsimp [M]; rw [pow_zero, inv_one, mul_one]
      have hMn : M n = (L ^ 2) ^ (t * n) := by
        have hpow1 : H ^ ((n * (a * t) : ℕ) : ℤ) = (H ^ a) ^ (t * n) := by
          calc
            H ^ ((n * (a * t) : ℕ) : ℤ) = H ^ (n * (a * t)) := zpow_natCast H _
            _ = H ^ (a * (t * n)) := by congr 1; ring
            _ = (H ^ a) ^ (t * n) := pow_mul H a (t * n)
        have hBt_pow : (Bt ^ n)⁻¹ = (((H ^ a) ^ t / (L ^ 2) ^ t) ^ n)⁻¹ := by
          dsimp only [Bt, B]; rw [div_pow, ← pow_mul, ← pow_mul]
        dsimp only [M]
        rw [hpow1, hBt_pow]
        calc (H ^ a) ^ (t * n) * (((H ^ a) ^ t / (L ^ 2) ^ t) ^ n)⁻¹
            = (H ^ a) ^ (t * n) * ((((H ^ a) ^ t) ^ n)⁻¹ * ((L ^ 2) ^ t) ^ n) := by
              rw [div_pow, div_eq_mul_inv, mul_inv, inv_inv]
          _ = (H ^ a) ^ (t * n) * ((H ^ a) ^ (t * n))⁻¹ * (L ^ 2) ^ (t * n) := by
              have hp1 : ((H ^ a) ^ t) ^ n = (H ^ a) ^ (t * n) := by rw [← pow_mul, mul_comm t n]
              have hp2 : ((L ^ 2) ^ t) ^ n = (L ^ 2) ^ (t * n) := by rw [← pow_mul, mul_comm t n]
              rw [hp1, hp2, mul_assoc]
          _ = (L ^ 2) ^ (t * n) := by rw [mul_inv_cancel, one_mul]
      rw [hsum_diff n, h0, hMn] at hle; exact hle
    have hsplit_b : ∀ k : ℕ, b k = hd πY (H_Y ^ ((n * (a * t) : ℕ) : ℤ) * (Bt_Y ^ k)⁻¹) := fun k => by
      dsimp only [b, M, H_Y, Bt_Y, Bt]
      rw [map_mul, map_zpow, map_inv, map_pow]
    have hcurve_sum : 2 * ∑ k ∈ Finset.range n, b k ≤
        (t : ℤ) ^ 2 * (2 * (a : ℤ) * dH - dB) * (n : ℤ) ^ 2 + (U₀ : ℤ) * (n : ℤ) := by
      rw [Finset.sum_congr rfl fun k _ => hsplit_b k]
      exact hcurve n hn1
    have hlow' : (t : ℤ) ^ 2 * ((a : ℤ) ^ 2 * vH) * (n : ℤ) ^ 2 -
        C₀ * (a : ℤ) * (t : ℤ) * (n : ℤ) ≤ 2 * hd π (H ^ ((n * (a * t) : ℕ) : ℤ)) := by
      have hMc_le : M_c ≤ n * (a * t) := by
        have hMcN : M_c ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hnN)
        exact hMcN.trans (Nat.le_mul_of_pos_right n (Nat.mul_pos ha_pos (by omega)))
      have h1 := hC₀_ge (n * (a * t)) hMc_le
      have hcast : ((n * (a * t) : ℕ) : ℤ) = (a : ℤ) * (t : ℤ) * (n : ℤ) := by push_cast; ring
      rw [hcast] at h1
      have hz : H ^ ((n * (a * t) : ℕ) : ℤ) = H ^ ((a : ℤ) * (t : ℤ) * (n : ℤ)) := by
        rw [hcast]
      rw [hz]
      have heq1 : (t : ℤ) ^ 2 * ((a : ℤ) ^ 2 * vH) * (n : ℤ) ^ 2 =
          vH * ((a : ℤ) * (t : ℤ) * (n : ℤ)) ^ 2 := by ring
      have heq2 : C₀ * (a : ℤ) * (t : ℤ) * (n : ℤ) = C₀ * ((a : ℤ) * (t : ℤ) * (n : ℤ)) := by ring
      rw [heq1, heq2]
      exact h1
    have hkey' : (a : ℤ) ^ 2 * vH - (2 * (a : ℤ) * dH - dB) = 4 * intersection π dim L L := by
      dsimp [vH, dH, dB, B]; linarith only [hkey]
    have hdiff_eq :
        (t : ℤ) ^ 2 * ((a : ℤ) ^ 2 * vH) * (n : ℤ) ^ 2 - C₀ * (a : ℤ) * (t : ℤ) * (n : ℤ) -
          ((t : ℤ) ^ 2 * (2 * (a : ℤ) * dH - dB) * (n : ℤ) ^ 2 + (U₀ : ℤ) * (n : ℤ)) =
          4 * intersection π dim L L * ((t : ℤ) * (n : ℤ)) ^ 2 - D * (n : ℤ) := by
      have hsub : (t : ℤ) ^ 2 * ((a : ℤ) ^ 2 * vH) * (n : ℤ) ^ 2 -
          (t : ℤ) ^ 2 * (2 * (a : ℤ) * dH - dB) * (n : ℤ) ^ 2 =
          4 * intersection π dim L L * ((t : ℤ) * (n : ℤ)) ^ 2 := by
        calc (t : ℤ) ^ 2 * ((a : ℤ) ^ 2 * vH) * (n : ℤ) ^ 2 -
              (t : ℤ) ^ 2 * (2 * (a : ℤ) * dH - dB) * (n : ℤ) ^ 2
            = (t : ℤ) ^ 2 * ((a : ℤ) ^ 2 * vH - (2 * (a : ℤ) * dH - dB)) * (n : ℤ) ^ 2 := by ring
          _ = (t : ℤ) ^ 2 * (4 * intersection π dim L L) * (n : ℤ) ^ 2 := by rw [hkey']
          _ = 4 * intersection π dim L L * ((t : ℤ) * (n : ℤ)) ^ 2 := by ring
      dsimp only [D]; linarith only [hsub]
    have htel2 : 2 * hd π (H ^ ((n * (a * t) : ℕ) : ℤ)) - 2 * hd π ((L ^ 2) ^ (t * n)) ≤
        2 * ∑ k ∈ Finset.range n, b k := by
      have := mul_le_mul_of_nonneg_left htel (by decide : (0 : ℤ) ≤ 2)
      linarith
    linarith only [htel2, hcurve_sum, hlow', hdiff_eq]
  have hbig2 : Big (L ^ 2) := by
    let : Algebra K W.Fn := π.spFn.toAlgebra
    have hhd_h0 : ∀ M : W.Line, hd π M = (OAI.NumberTheory.Vojta.Geometry.Volume.h0 π M : ℤ) := fun M => by
      have heq : OAI.NumberTheory.Vojta.Geometry.Numerical.S π M.toMod ≃ₗ[K]
          OAI.NumberTheory.Vojta.Geometry.Volume.sections π M :=
        { toFun := fun s =>
            let s1 : M.toMod.Sections := s
            let s_raw : W.Raw := fun x => s1.app x ()
            ⟨W.atGen s_raw, s_raw, M.reg_sections s1, rfl⟩
          map_add' := fun s t => Subtype.ext (map_add W.atGen _ _)
          map_smul' := fun c s => Subtype.ext (by
            let s1 : M.toMod.Sections := s
            let s_raw : W.Raw := fun x => s1.app x ()
            let cs_raw : W.Raw := fun x => (π.spSections c • s1).app x ()
            change W.atGen cs_raw = c • W.atGen s_raw
            have hpt : cs_raw = π.spCoord c * s_raw := by
              funext x
              change (π.spSections c).app x () • s1.app x () = π.spCoord c x • s1.app x ()
              exact congrArg (fun u : W.Os x => u • s1.app x ()) (π.spSections_apply c x ())
            rw [hpt, map_mul, ← Scheme.Hom.spFn_apply]
            rfl)
          invFun := fun a =>
            let hex : ∃ s : W.Raw, M.Reg s ∧ W.atGen s = a.1 := a.2
            M.sectionOfReg (Classical.choose hex) (Classical.choose_spec hex).1
          left_inv := fun s => by
            let s1 : M.toMod.Sections := s
            let s_raw : W.Raw := fun x => s1.app x ()
            have hex : ∃ t : W.Raw, M.Reg t ∧ W.atGen t = W.atGen s_raw :=
              ⟨s_raw, M.reg_sections s1, rfl⟩
            have hspec := Classical.choose_spec hex
            change M.sectionOfReg (Classical.choose hex) hspec.1 = s1
            have hraw : Classical.choose hex = s_raw := funext fun x => by
              obtain ⟨u, hu⟩ := M.trivialization x
              let v : W.Raw := fun y => (u⁻¹ : W.𝒪.Rawˣ).val y
              have hrt : Scheme.RegAt W x (v * Classical.choose hex) :=
                W.regAt_𝒪.mp ((hu.self_of_nhds _).mp (hspec.1 x))
              have hrs : Scheme.RegAt W x (v * s_raw) :=
                W.regAt_𝒪.mp ((hu.self_of_nhds _).mp (M.reg_sections s1 x))
              have hfn : W.toFn x (Classical.choose hex x) = W.toFn x (s_raw x) := by
                have hu_unit : IsUnit (W.toFn x (v x)) :=
                  (LineBundle.isUnit_apply (u⁻¹ : W.𝒪.Rawˣ) x).map (W.toFn x)
                have hmul : W.toFn x (v x) * W.toFn x (Classical.choose hex x) =
                    W.toFn x (v x) * W.toFn x (s_raw x) := by
                  rw [← map_mul, ← map_mul]
                  have heq : W.toFn x ((v * Classical.choose hex) x) =
                      W.toFn x ((v * s_raw) x) := by
                    rw [Scheme.RegAt.toFn hrt, Scheme.RegAt.toFn hrs,
                      map_mul (Scheme.atGen W), map_mul (Scheme.atGen W)]
                    exact congrArg (Scheme.atGen W v * ·) hspec.2
                  exact heq
                exact hu_unit.mul_left_cancel hmul
              exact W.toFn_injective x hfn
            ext x u
            cases u
            change (Classical.choose hex) x = s_raw x
            exact congrFun hraw x
          right_inv := fun a => Subtype.ext (Classical.choose_spec a.2).2 }
      change (Module.finrank K (OAI.NumberTheory.Vojta.Geometry.Numerical.S π M.toMod) : ℤ) =
        (Module.finrank K (OAI.NumberTheory.Vojta.Geometry.Volume.sections π M) : ℤ)
      rw [heq.finrank_eq]
    have hdimW : OAI.NumberTheory.Vojta.Geometry.Volume.dim W = 2 := by
      have h := OAI.NumberTheory.Vojta.Geometry.Volume.coe_dim π
      rw [dim] at h
      exact_mod_cast h
    rw [OAI.NumberTheory.Vojta.Geometry.Volume.big_iff_volume π (L ^ 2)]
    refine ⟨t ^ 2, ?_⟩
    rw [Filter.frequently_atTop]
    intro M₀
    let M1 : ℕ := max M₀ (max N (3 * (D.natAbs + 1)))
    have htM1_ge : M₀ ≤ t * M1 :=
      (le_max_left _ _).trans (Nat.le_mul_of_pos_left M1 (by omega))
    refine ⟨t * M1, htM1_ge, ?_⟩
    rw [hdimW]
    have hM1_ge : max N (3 * (D.natAbs + 1)) ≤ M1 := le_max_right _ _
    have hq := hquad M1 (le_trans (le_max_left _ _) hM1_ge)
    have hM1_D : 3 * (D.natAbs + 1) ≤ M1 := le_trans (le_max_right _ _) hM1_ge
    have hM1_z : 3 * ((D.natAbs : ℤ) + 1) ≤ (M1 : ℤ) := by exact_mod_cast hM1_D
    have hD_le : D * (M1 : ℤ) ≤ (D.natAbs : ℤ) * (M1 : ℤ) :=
      mul_le_mul_of_nonneg_right (by rw [Int.natCast_natAbs]; exact le_abs_self D) (by omega)
    have hD_third : 3 * ((D.natAbs : ℤ) * (M1 : ℤ)) ≤ (M1 : ℤ) ^ 2 := by
      calc
        3 * ((D.natAbs : ℤ) * (M1 : ℤ)) = (3 * (D.natAbs : ℤ)) * (M1 : ℤ) := by ring
        _ ≤ (M1 : ℤ) * (M1 : ℤ) :=
          mul_le_mul_of_nonneg_right (by linarith : 3 * (D.natAbs : ℤ) ≤ (M1 : ℤ)) (Int.natCast_nonneg M1)
        _ = (M1 : ℤ) ^ 2 := by ring
    have h4ll : (4 : ℤ) ≤ 4 * intersection π dim L L := by
      have hLL1 : (1 : ℤ) ≤ intersection π dim L L := by omega
      omega
    have ht1_sq : (1 : ℤ) ≤ (t : ℤ) ^ 2 := by nlinarith only [ht_pos_z]
    have htm_sq : (M1 : ℤ) ^ 2 ≤ ((t : ℤ) * (M1 : ℤ)) ^ 2 := by
      have h1 : (M1 : ℤ) ^ 2 * 1 ≤ (M1 : ℤ) ^ 2 * (t : ℤ) ^ 2 :=
        mul_le_mul_of_nonneg_left ht1_sq (sq_nonneg _)
      linarith only [h1]
    have hsq : ((t : ℤ) * (M1 : ℤ)) ^ 2 ≤ 4 * intersection π dim L L * ((t : ℤ) * (M1 : ℤ)) ^ 2 := by
      nlinarith only [h4ll, sq_nonneg ((t : ℤ) * (M1 : ℤ))]
    set X : ℤ := 4 * intersection π dim L L * ((t : ℤ) * (M1 : ℤ)) ^ 2
    set Y : ℤ := (M1 : ℤ) ^ 2
    set Z : ℤ := D * (M1 : ℤ)
    set W_h : ℤ := hd π ((L ^ 2) ^ (t * M1))
    have hDM : 3 * Z ≤ Y := by linarith only [hD_le, hD_third]
    have hY0 : (0 : ℤ) ≤ Y := sq_nonneg (M1 : ℤ)
    have hge2 : 2 * Y ≤ 2 * W_h := by
      have hq2 : (0 : ℤ) ≤ 6 * (X - Z) - 12 * Y := by
        have h24 : (0 : ℤ) ≤ 6 * (4 * intersection π dim L L) - 14 := by omega
        have hm24 : (0 : ℤ) ≤ (6 * (4 * intersection π dim L L) - 14) * ((t : ℤ) * (M1 : ℤ)) ^ 2 :=
          mul_nonneg h24 (sq_nonneg _)
        have h4le : 14 * ((t : ℤ) * (M1 : ℤ)) ^ 2 ≤ 6 * X := by
          have heq24 : 6 * X - 14 * ((t : ℤ) * (M1 : ℤ)) ^ 2 =
              (6 * (4 * intersection π dim L L) - 14) * ((t : ℤ) * (M1 : ℤ)) ^ 2 := by
            dsimp only [X]; ring
          linarith only [hm24, heq24]
        have hY14 : 14 * Y ≤ 14 * ((t : ℤ) * (M1 : ℤ)) ^ 2 := by linarith only [htm_sq]
        have hZ6 : 6 * Z ≤ 2 * Y := by
          have h2 := mul_le_mul_of_nonneg_left hDM (by decide : (0 : ℤ) ≤ 2)
          have heq : 6 * Z = 2 * (3 * Z) := by ring
          linarith only [h2, heq]
        linarith only [h4le, hY14, hZ6, hY0]
      have hq' : (0 : ℤ) ≤ 12 * W_h - 6 * (X - Z) := by
        have h6 := mul_le_mul_of_nonneg_left hq (by decide : (0 : ℤ) ≤ 6)
        have heq : 6 * (2 * W_h) = 12 * W_h := by ring
        linarith only [h6, heq]
      linarith only [hq2, hq']
    have hge1 : (M1 : ℤ) ^ 2 ≤ hd π ((L ^ 2) ^ (t * M1)) := by linarith only [hge2]
    have hge2' : ((t * M1 : ℕ) : ℤ) ^ 2 ≤ ((t ^ 2 : ℕ) : ℤ) * hd π ((L ^ 2) ^ (t * M1)) := by
      push_cast
      have ht2_nn : (0 : ℤ) ≤ (t : ℤ) ^ 2 := sq_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hge1 ht2_nn
      have heq : (t : ℤ) ^ 2 * (M1 : ℤ) ^ 2 = ((t : ℤ) * (M1 : ℤ)) ^ 2 := by ring
      linarith only [hmul, heq]
    rw [hhd_h0] at hge2'
    exact Int.ofNat_le.mp hge2'
  exact hbig2.of_pow (by decide : 0 < 2)

include π dim in
theorem intersection_self_div_pow (A B : W.Line) (p q : ℕ) :
    intersection π dim (A ^ q / B ^ p) (A ^ q / B ^ p) =
      (q : ℤ) ^ 2 * intersection π dim A A -
      2 * (p : ℤ) * q * intersection π dim A B +
      (p : ℤ) ^ 2 * intersection π dim B B := by
  have hAq : A ^ q = A ^ (q : ℤ) := (zpow_natCast A q).symm
  have hBinv : (B ^ p)⁻¹ = B ^ (-(p : ℤ)) := by
    rw [← zpow_neg_one, ← zpow_natCast B p, ← zpow_mul, mul_neg_one]
  have hAA : intersection π dim (A ^ (q : ℤ)) (A ^ (q : ℤ)) =
      (q : ℤ) * ((q : ℤ) * intersection π dim A A) := by
    rw [intersection_zpow_left π dim A (A ^ (q : ℤ)) q,
      intersection_zpow π dim A A q]
  have hAB : intersection π dim (A ^ (q : ℤ)) (B ^ (-(p : ℤ))) =
      (-(p : ℤ)) * ((q : ℤ) * intersection π dim A B) := by
    rw [intersection_zpow π dim (A ^ (q : ℤ)) B (-(p : ℤ)),
      intersection_comm π dim (A ^ (q : ℤ)) B,
      intersection_zpow π dim B A q,
      intersection_comm π dim B A]
  have hBB : intersection π dim (B ^ (-(p : ℤ))) (B ^ (-(p : ℤ))) =
      (-(p : ℤ)) * ((-(p : ℤ)) * intersection π dim B B) := by
    rw [intersection_zpow_left π dim B (B ^ (-(p : ℤ))) (-(p : ℤ)),
      intersection_zpow π dim B B (-(p : ℤ))]
  have h1 : intersection π dim (A ^ (q : ℤ) * B ^ (-(p : ℤ))) (A ^ (q : ℤ) * B ^ (-(p : ℤ))) =
      intersection π dim (A ^ (q : ℤ)) (A ^ (q : ℤ)) +
      intersection π dim (A ^ (q : ℤ)) (B ^ (-(p : ℤ))) +
      intersection π dim (B ^ (-(p : ℤ))) (A ^ (q : ℤ)) +
      intersection π dim (B ^ (-(p : ℤ))) (B ^ (-(p : ℤ))) := by
    rw [intersection_mul,
      intersection_comm π dim (A ^ (q : ℤ) * B ^ (-(p : ℤ))) (A ^ (q : ℤ)), intersection_mul,
      intersection_comm π dim (A ^ (q : ℤ) * B ^ (-(p : ℤ))) (B ^ (-(p : ℤ))), intersection_mul,
      intersection_comm π dim (B ^ (-(p : ℤ))) (A ^ (q : ℤ))]
    ring
  rw [div_eq_mul_inv, hAq, hBinv, h1, hAA, hAB, hBB, intersection_comm π dim (B ^ (-(p : ℤ))) (A ^ (q : ℤ)), hAB]
  ring

include π dim in
theorem big_of_intersection_gap [CharZero K] {A B : W.Line} (hA : A.IsAmple) (hB : B.GloballyGenerated)
    {p q : ℕ} (hq : 0 < q)
    (hgap : 2 * (p : ℤ) * q * intersection π dim A B <
      (q : ℤ) ^ 2 * intersection π dim A A) :
    Big (A ^ q / B ^ p) := by
  have := IsProjective.isProper π
  obtain ⟨n, hn, hn_va⟩ := hA.exists_isVeryAmple π
  apply big_of_pos_intersection π dim hn_va
  · rw [intersection_self_div_pow π dim A B p q]
    have hBB : 0 ≤ intersection π dim B B :=
      self_intersection_nonneg_of_globallyGenerated π dim hB
    nlinarith [sq_nonneg (p : ℤ)]
  · have hBinv : (B ^ p)⁻¹ = B ^ (-(p : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_natCast B p, ← zpow_mul, mul_neg_one]
    have hAq : A ^ q = A ^ (q : ℤ) := (zpow_natCast A q).symm
    have hAn : A ^ n = A ^ (n : ℤ) := (zpow_natCast A n).symm
    have hHM : intersection π dim (A ^ n) (A ^ (q : ℤ) * B ^ (-(p : ℤ))) =
        (n : ℤ) * ((q : ℤ) * intersection π dim A A +
          (-(p : ℤ)) * intersection π dim A B) := by
      rw [hAn, intersection_mul,
        intersection_zpow_left π dim A (A ^ (q : ℤ)) n,
        intersection_zpow π dim A A q,
        intersection_comm π dim (A ^ (n : ℤ)) (B ^ (-(p : ℤ))),
        intersection_zpow π dim (B ^ (-(p : ℤ))) A n,
        intersection_comm π dim (B ^ (-(p : ℤ))) A,
        intersection_zpow π dim A B (-(p : ℤ))]
      ring
    rw [div_eq_mul_inv, hAq, hBinv, hHM]
    have hAA : 0 < intersection π dim A A := ample_intersection_pos π dim hA
    have hAB : 0 ≤ intersection π dim A B := by
      obtain ⟨m, hm, hm_va⟩ := hA.exists_isVeryAmple π
      have hnonneg := very_ample_intersection_nonneg_of_globallyGenerated π dim hm_va hB
      rw [← zpow_natCast A m, intersection_comm π dim (A ^ (m : ℤ)) B,
        intersection_zpow, intersection_comm π dim B A] at hnonneg
      have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
      exact nonneg_of_mul_nonneg_right hnonneg hmz
    have hqz : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    have hnz : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
    have hpz : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
    have hgap' : 2 * (p : ℤ) * intersection π dim A B < (q : ℤ) * intersection π dim A A := by
      nlinarith
    have hinner : 0 < (q : ℤ) * intersection π dim A A +
        (-(p : ℤ)) * intersection π dim A B := by
      have : 0 ≤ (p : ℤ) * intersection π dim A B := mul_nonneg hpz hAB
      linarith
    exact mul_pos hnz hinner

end SurfaceBigness

section OffClosedHeight

variable {K E L : Type} [Field K] [Field E] [Algebra K E]
    [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
    (g : DML.Specialization.Geometric K E L)
    {W : Scheme.{0}} [AlgebraicGeometry.IsIntegral W]
    (π : W ⟶ Sp K) [IsProper π]

include g π in
theorem cost_le_of_eff_off_closed {A B : W.Line} {nA nB : ℕ}
    {u : Fin nA → W.Raw} {v : Fin nB → W.Raw}
    (hu : A.Generates u) (hv : B.Generates v)
    {p q : ℕ} {σ : W.Raw} (hσ : (A ^ q / B ^ p).Reg σ)
    (hne : ∃ z, IsUnit (σ z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : W.pt E,
      x.hom ≫ π = Sp.map (algebraMap K E) →
      x.support ∈ W.unitOpen σ →
      ∀ᶠ i in g.large, (p : ℝ) * g.cost v x i ≤ (q : ℝ) * g.cost u x i + C * g.w i := by
  let _ := hne
  have hreg (a : Fin nB) : (A ^ q).Reg (σ * v a ^ p) := by
    have he := hσ.mul ((hv.reg a).pow p)
    rwa [div_mul_cancel] at he
  obtain ⟨C, hC, h⟩ := g.section_bound π (hu.pow q) hreg
  refine ⟨C, hC, fun x hx hU => ?_⟩
  have hne' : x.eval σ ≠ 0 := ((hσ.mem_unitOpen.mp hU).map x.evalOs).ne_zero
  filter_upwards [h x hx,
    g.cost_scale_at (fun a => v a ^ p) x σ hne',
    g.cost_pow u x q, g.cost_pow v x p] with i hi hscale hpow hpow'
  rw [hscale, hpow, hpow'] at hi
  exact_mod_cast hi

include g π in
theorem cost_le_of_big_section {A B : W.Line} {nA nB : ℕ}
    {u : Fin nA → W.Raw} {v : Fin nB → W.Raw}
    (hu : A.Generates u) (hv : B.Generates v)
    {p q : ℕ} (hbig : Big (A ^ q / B ^ p)) :
    ∃ d : ℕ, 0 < d ∧ ∃ σ : W.Raw, ((A ^ q / B ^ p) ^ d).Reg σ ∧ (∃ z, IsUnit (σ z)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : W.pt E,
        x.hom ≫ π = Sp.map (algebraMap K E) →
        x.support ∈ W.unitOpen σ →
        ∀ᶠ i in g.large, (p : ℝ) * g.cost v x i ≤ (q : ℝ) * g.cost u x i + C * g.w i := by
  obtain ⟨d, hd, σ, hσ, hne, _⟩ := hbig
  have hσ' : (A ^ (q * d) / B ^ (p * d)).Reg σ := by
    rwa [div_pow, ← pow_mul, ← pow_mul] at hσ
  obtain ⟨C, hC, h⟩ := cost_le_of_eff_off_closed g π hu hv hσ' hne
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨d, hd, σ, hσ, hne, C / d, div_nonneg hC hd'.le, fun x hx hU => ?_⟩
  filter_upwards [h x hx hU] with i hi
  apply (mul_le_mul_iff_right₀ hd').mp
  have he : (d : ℝ) * (C / d) = C := by rw [mul_comm, div_mul_cancel₀ _ hd'.ne']
  push_cast at hi
  calc
    _ = (d : ℝ) * ((p : ℝ) * g.cost v x i) := by ring
    _ ≤ (d : ℝ) * ((q : ℝ) * g.cost u x i) + C * g.w i := by
      have := mul_le_mul_of_nonneg_left hi hd'.le
      linarith
    _ = (d : ℝ) * ((q : ℝ) * g.cost u x i + (C / d) * g.w i) := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, he]

include g π in
theorem cost_le_of_big_off_closed {A B : W.Line} {nA nB : ℕ}
    {u : Fin nA → W.Raw} {v : Fin nB → W.Raw}
    (hu : A.Generates u) (hv : B.Generates v)
    {p q : ℕ} (hbig : Big (A ^ q / B ^ p)) :
    ∃ Z : Set W, IsClosed Z ∧ Z ≠ Set.univ ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : W.pt E,
        x.hom ≫ π = Sp.map (algebraMap K E) →
        x.support ∉ Z →
        ∀ᶠ i in g.large, (p : ℝ) * g.cost v x i ≤ (q : ℝ) * g.cost u x i + C * g.w i := by
  obtain ⟨_, _, σ, hσ, ⟨z, hz⟩, C, hC, h⟩ := cost_le_of_big_section g π hu hv hbig
  refine ⟨(W.unitOpen σ : Set W)ᶜ, (W.unitOpen σ).isOpen.isClosed_compl, ?_,
    C, hC, fun x hx hZ => h x hx (not_not.mp hZ)⟩
  intro huniv
  have hzZ : z ∈ (W.unitOpen σ : Set W)ᶜ := by rw [huniv]; trivial
  exact hzZ (hσ.mem_unitOpen.mpr hz)

end OffClosedHeight

end DML.HeightGrowth
