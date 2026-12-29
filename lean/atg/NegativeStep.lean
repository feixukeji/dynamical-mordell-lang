import GeneralPrimeIso
import GeneralMovingPrime
import NumericFinitePull
import CurveProjection

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical DML.Picard
open scoped ENat

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem negative_step {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsDominant f] [IsFinite f] (hf : f ≫ π = π)
    {x y : X} (hx : Order.height x = 1) (hy : f x = y)
    (hs : (⇑f) ⁻¹' {y} = {x}) (hneg : weight (primeLine x) x < 0) :
    weight (primeLine y) y < 0 := by
  obtain ⟨n,hn,_,hi⟩ := prime_moving_iso π dim f hx hy hs
  have hy' : Order.height y = 1 := hy ▸ (height_image π f x).trans hx
  have := IsProjective.of_isClosedImmersion (incl x)
  have := IsProjective.comp (incl x) π
  have hdeg := degree_congr (incl x ≫ π) (locus_dim x hx) (hi.pull (incl x)).symm
  rw [map_pow, Numeric.power_degree (incl x ≫ π) (locus_dim x hx)] at hdeg
  have he : weight (f.lineMap (primeLine y)) x = (n : ℤ) * weight (primeLine x) x := hdeg
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  obtain ⟨H,hH⟩ := IsProjective.exists_isVeryAmple π
  obtain ⟨γ,hγ,hγ'⟩ := DML.Numeric.weight_pull_proportional π f hf hx H hH.isAmple
  have hh := hγ' (primeLine y)
  rw [he, hy] at hh
  have hneg' : (n : ℝ) * (weight (primeLine x) x : ℝ) < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast hn) (by exact_mod_cast hneg)
  push_cast at hh
  rw [hh] at hneg'
  have : (weight (primeLine y) y : ℝ) < 0 := neg_of_mul_neg_right hneg' hγ.le
  exact_mod_cast this


set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
theorem negative_step_decrease {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsDominant f] [IsFinite f] (hf : f ≫ π = π)
    {x y : X} (hx : Order.height x = 1) (hy : f x = y)
    (hs : (⇑f) ⁻¹' {y} = {x}) (hneg : weight (primeLine x) x < 0)
    (hnc : x ∉ primes f) (hdeg : 1 < coverDegree f) :
    weight (primeLine x) x < weight (primeLine y) y := by
  classical
  have hy' : Order.height y = 1 := hy ▸ (height_image π f x).trans hx
  obtain ⟨n,hn,hlen,_,hcrit⟩ := prime_moving_pull (π := π) dim f hx hy hs
  have hn' : n = 1 := by
    by_contra! h
    exact hnc (hcrit (by omega))
  have hlen' : localLength f x = 1 := by simpa [hn'] using hlen
  obtain ⟨n2,hn2,hlen2,hi⟩ := prime_moving_iso π dim f hx hy hs
  have hn2' : n2 = 1 := by exact_mod_cast hlen2.symm.trans hlen'
  rw [hn2', pow_one] at hi
  have := IsProjective.of_isClosedImmersion (incl x)
  have := IsProjective.of_isClosedImmersion (incl y)
  have := IsProjective.comp (incl x) π
  have := IsProjective.comp (incl y) π
  have hxy : weight (f.lineMap (primeLine y)) x = weight (primeLine x) x :=
    degree_congr (incl x ≫ π) (locus_dim x hx) (hi.pull (incl x)).symm
  obtain ⟨g,hg,hdom,he⟩ : ∃ g : locus x ⟶ locus y, IsFinite g ∧ IsDominant g ∧
      g ≫ incl y = incl x ≫ f := by
    subst y
    exact between x f
  have := hg
  have := hdom
  have hcg : coverDegree g = coverDegree f :=
    prime_moving_degree_one (π := π) dim f hf hx hy hs hlen' g he
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  obtain ⟨H,hH⟩ := IsProjective.exists_isVeryAmple π
  have hH' := hH.isAmple
  obtain ⟨γ,hγ,hγ'⟩ := DML.Numeric.weight_pull_proportional π f hf hx H hH'
  have heq (L : X.Line) : weight (f.lineMap L) x = degree (g.lineMap ((incl y).lineMap L)) := by
    unfold weight
    rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, ← he, Scheme.Hom.comp_lineMap]
    rfl
  have : IsProjective (g ≫ (incl y ≫ π)) := by
    rw [← Category.assoc, he, Category.assoc, hf]
    infer_instance
  obtain ⟨v,hv⟩ := function_basis g
  have hbound := curve_projection (incl y ≫ π) (locus_dim x hx) (locus_dim y hy') g
    (hH'.pull_affine (incl y)) v hv
  rw [hcg, ← heq] at hbound
  change (coverDegree f : ℤ) * weight H y ≤ weight (f.lineMap H) x at hbound
  have hpos := weight_pos y π hy' hH'
  have hh := hγ' H
  rw [hy] at hh
  have hb' : (coverDegree f : ℝ) * (weight H y : ℝ) ≤
      γ * (weight H y : ℝ) := by
    rw [← hh]
    exact_mod_cast hbound
  have hγ1 : 1 < γ := by
    have := (mul_le_mul_iff_left₀ (show (0 : ℝ) < weight H y by exact_mod_cast hpos)).mp hb'
    exact lt_of_lt_of_le (by exact_mod_cast hdeg) this
  have hh' := hγ' (primeLine y)
  rw [hxy, hy] at hh'
  have hneg' := negative_step π dim f hf hx hy hs hneg
  have hh'' : (weight (primeLine x) x : ℝ) < (weight (primeLine y) y : ℝ) := by
    have hn' : (weight (primeLine y) y : ℝ) < 0 := by exact_mod_cast hneg'
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hγ1) hn']
  exact_mod_cast hh''

end DML.Ramification
