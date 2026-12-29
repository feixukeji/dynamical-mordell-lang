import PolarizedContraction

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Numeric

variable {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] {x : X} (hx : Order.height x = 1)

include π hx

omit [AlgebraicGeometry.IsIntegral X] in
theorem weight_mul_prime (L M : X.Line) :
    weight (L*M) x = weight L x + weight M x := by
  have := IsProjective.of_isClosedImmersion (incl x)
  have := IsProjective.comp (incl x) π
  unfold weight
  rw [map_mul,degree_mul (incl x ≫ π) (locus_dim x hx)]

omit [AlgebraicGeometry.IsIntegral X] in
theorem weight_zpow_prime (L : X.Line) (n : ℤ) :
    weight (L^n) x = n * weight L x := by
  have := IsProjective.of_isClosedImmersion (incl x)
  have := IsProjective.comp (incl x) π
  unfold weight
  rw [map_zpow,curve_degree_zpow (incl x ≫ π) (locus_dim x hx)]

omit [AlgebraicGeometry.IsIntegral X] in
theorem weight_congr_prime {L M : X.Line} (h : L.Isomorphic M) : weight L x = weight M x := by
  have := IsProjective.of_isClosedImmersion (incl x)
  have := IsProjective.comp (incl x) π
  exact degree_congr (incl x ≫ π) (locus_dim x hx) (h.pull (incl x))

variable {Y : Scheme.{0}} (ρ : Y ⟶ Sp K) [IsProjective ρ]
    (s : X ⟶ Y) (M : Y.Line)

include ρ in
omit [AlgebraicGeometry.IsIntegral X] in
theorem weight_contracted (h : ∀ z w : locus x, s (incl x z) = s (incl x w)) :
    weight (s.lineMap M) x = 0 := by
  have := IsProjective.isProper ρ
  have := IsProjective.of_isClosedImmersion (incl x)
  have := IsProjective.comp (incl x) π
  let q := incl x ≫ π
  let u := incl x ≫ s
  obtain ⟨A,hA⟩ := IsProjective.exists_isAmple ρ
  obtain ⟨n,hn⟩ := (hA.eventually_isAmple_mul M).exists
  have hz := degree_zero_of_constant q (locus_dim x hx) u hA h
  have he := degree_zero_of_constant q (locus_dim x hx) u hn h
  rw [map_mul,map_pow,degree_mul q (locus_dim x hx),power_degree q (locus_dim x hx),hz,mul_zero,zero_add] at he
  simpa only [u,Scheme.Hom.comp_lineMap,MonoidHom.comp_apply,weight] using he

variable {p : Y} (hD : (⇑s) ⁻¹' {p} = closure {x})
    {H : X.Line} (ha : H.IsAmple) {a : ℤ}
    (hM : (s.lineMap M).Isomorphic (H * (primeLine x)^a))
    (hneg : weight (primeLine x) x < 0)

include ρ hD ha hM hneg

omit [AlgebraicGeometry.IsIntegral X] in
theorem exceptional_coefficient_pos : 0 < a := by
  have hu (z : locus x) : s (incl x z) = p :=
    hD.ge ((locus_range x).le (mem_range_self z))
  have hh := weight_contracted π hx ρ s M (fun z w => (hu z).trans (hu w).symm)
  rw [weight_congr_prime π hx hM,weight_mul_prime π hx,weight_zpow_prime π hx] at hh
  have hp := weight_pos x π hx ha
  by_contra! hc
  have hnp := mul_nonneg_of_nonpos_of_nonpos hc hneg.le
  omega

variable [Smooth π] (dim : topologicalKrullDim X = 2)

include dim in
theorem contraction_margin {A : Y.Line} :
    ∃ n : ℕ, 0 < n ∧ ∀ z : X, Order.height z = 1 → z ≠ x →
      weight (s.lineMap A) z < (n : ℤ) * weight (s.lineMap M) z := by
  obtain ⟨n,hn,ham⟩ := ((ha.eventually_isAmple_mul (s.lineMap A)⁻¹).and
    (eventually_gt_atTop 0)).exists
  -- the ample twist H^n / s* A gives the uniform margin
  have hpos := exceptional_coefficient_pos π hx ρ s M hD ha hM hneg
  refine ⟨n,ham,fun z hz hne => ?_⟩
  have hH := weight_pos z π hz hn
  have hN := weight_congr_prime π hz hM
  rw [weight_mul_prime π hz,weight_zpow_prime π hz] at hN
  have hE := distinct_prime_nonnegative π dim hx hz hne.symm
  have hstep : weight H z ≤ weight (s.lineMap M) z := by
    rw [hN]
    exact le_add_of_nonneg_right (mul_nonneg hpos.le hE)
  have hcalc := weight_mul_prime π hz (H^n) ((s.lineMap A)⁻¹)
  rw [← zpow_natCast, ← zpow_neg_one,weight_zpow_prime π hz,weight_zpow_prime π hz] at hcalc
  rw [zpow_natCast,zpow_neg_one] at hcalc
  rw [hcalc] at hH
  have hlt : weight (s.lineMap A) z < (n : ℤ) * weight H z := by linarith
  exact hlt.trans_le (mul_le_mul_of_nonneg_left hstep (Int.natCast_nonneg n))

end DML.Ramification
