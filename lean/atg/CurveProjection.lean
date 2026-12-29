module

public import SectionGrowth
public import LatePrime

/-! The projection inequality on possibly singular integral projective
curves. Compare Hilbert functions after clearing denominators. A fixed
twist does not change the eventual first difference. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

theorem compare_growth (a b : ℕ → ℤ) (u v : ℤ)
    (ha : ∀ᶠ n in atTop, a (n+1) - a n = u)
    (hb : ∀ᶠ n in atTop, b (n+1) - b n = v)
    (he : ∀ n, a n ≤ b n) : u ≤ v := by
  obtain ⟨n,h,h₁,h₂⟩ := ((often_rises (fun n => (b n - a n).toNat)).and_eventually
    (ha.and hb)).exists
  have := he n
  have := he (n+1)
  omega

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]

theorem degree_step (π : X ⟶ Sp k) [IsProjective π] (hx : topologicalKrullDim X = 1)
    {A : X.Line} (ha : A.IsVeryAmple π) (M : X.Line) :
    ∀ᶠ n : ℕ in atTop, hd π (M * A^(n+1)) - hd π (M * A^n) = degree A := by
  have ht : Tendsto (fun n : ℕ => (n : ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_degree π hx ha M A)] with n hn
  rw [pow_succ,← mul_assoc,mul_comm M]
  rwa [zpow_natCast] at hn

theorem curve_projection [CharZero k] (π : Y ⟶ Sp k) [IsProjective π]
    (hx : topologicalKrullDim X = 1) (hy : topologicalKrullDim Y = 1)
    (f : X ⟶ Y) [IsDominant f] [IsFinite f] [IsProjective (f ≫ π)]
    {L : Y.Line} (ha : L.IsAmple)
    {r : ℕ} (v : Fin r → X.Fn)
    (hi : ∀ c : Fin r → Y.Fn, ∑ i, v i * f.mapFn (c i) = 0 → ∀ i, c i = 0) :
    (r : ℤ) * degree L ≤ degree (f.lineMap L) := by
  have := IsProjective.isProper π
  have := IsProjective.isProper (f ≫ π)
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (f ≫ π)
  have hb := ha.pull_affine f
  obtain ⟨d,hpos,h₁,h₂⟩ := ((eventually_gt_atTop 0).and
    ((ha.eventually_isVeryAmple π).and (hb.eventually_isVeryAmple (f ≫ π)))).exists
  obtain ⟨m,s,_,hn,ht⟩ := (hb.big.eventually_ratios 1 (finite_range v)).exists
  let M := f.lineMap L ^ m * 1
  have step := degree_step π hy h₁ 1
  simp only [one_mul] at step
  have h : (r : ℤ) * degree (L ^ d) ≤ degree (f.lineMap L ^ d) := by
    apply compare_growth (fun n => r * hd π ((L^d)^n))
      (fun n => hd (f ≫ π) (M * (f.lineMap L ^ d)^n)) _ _ _
      (degree_step (f ≫ π) hx h₂ M)
    · intro n
      have hg := section_growth π f (M := M) v hi s hn (fun i => ht _ (mem_range_self _))
        ((L^d)^n)
      rwa [map_pow,map_pow] at hg
    · filter_upwards [step] with n en
      rw [← mul_sub,en]
  rw [Numeric.power_degree π hy,Numeric.power_degree (f ≫ π) hx,mul_left_comm] at h
  exact (mul_le_mul_iff_right₀ (by exact_mod_cast hpos : (0 : ℤ) < d)).mp h

end DML.Ramification
