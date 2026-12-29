import GeneralPrimeIso
import NumericFinitePull
import BiratPicardInjective

/-! At an invariant negative curve a polarization fixes the
ramification index. The line-bundle polarization can then be
descended through a normal birational contraction. -/
noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
open DML.Picard
variable (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ}
    (hp : (f.lineMap H).Isomorphic (H^d))

include π dim hf ha hp

omit [CharZero K] in
theorem negative_polarization_power {x : X} (hx : Order.height x = 1)
    (hneg : weight (primeLine x) x < 0) (hs : (⇑f) ⁻¹' {x} = {x}) :
    ((f.lineMap (primeLine x))).Isomorphic ((primeLine x)^d) := by
  have hfix : f x = x := hs.ge (mem_singleton x)
  obtain ⟨n,hn,hlen,hiso⟩ := prime_moving_iso π dim f hx hfix hs
  obtain ⟨a,ha',hprop⟩ := DML.Numeric.weight_pull_proportional π f hf hx H ha
  have := IsProjective.of_isClosedImmersion (incl x)
  have := IsProjective.comp (incl x) π
  have he (L M : X.Line) (h : L.Isomorphic M) : weight L x = weight M x :=
    degree_congr (incl x ≫ π) (locus_dim x hx) (h.pull (incl x))
  have hpow (L : X.Line) (k : ℕ) : weight (L^k) x = (k:ℤ) * weight L x := by
    unfold weight
    rw [map_pow, DML.Numeric.power_degree (incl x ≫ π) (locus_dim x hx)]
  have h₁ := hprop H
  rw [he _ _ hp,hpow,hfix,Int.cast_mul,Int.cast_natCast] at h₁
  have hh : (weight H x : ℝ) ≠ 0 := by exact_mod_cast (weight_pos x π hx ha).ne'
  have e : a = (d:ℝ) := (mul_right_cancel₀ hh h₁).symm
  have h₂ := hprop (primeLine x)
  rw [← he _ _ hiso,hpow,hfix,Int.cast_mul,Int.cast_natCast,e] at h₂
  have hneg' : (weight (primeLine x) x : ℝ) ≠ 0 := by exact_mod_cast hneg.ne
  have eq : n = d := by exact_mod_cast (mul_right_cancel₀ hneg' h₂)
  rw [eq] at hiso
  exact hiso.symm

variable {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (ρ : Y ⟶ Sp K) [IsProjective ρ] [Smooth ρ] (dimY : topologicalKrullDim Y = 2)
    (s : X ⟶ Y) (hb : Birat s) [AlgebraicGeometry.Surjective s] (g : Y ⟶ Y)
    (he : f ≫ s = s ≫ g)

include ρ dimY hb he

omit [CharZero K] [IsProjective ρ] in
theorem polarization_descends {x : X} (hx : Order.height x = 1)
    (hneg : weight (primeLine x) x < 0) (hs : (⇑f) ⁻¹' {x} = {x})
    {M : Y.Line} {c : ℤ} (hM : (s.lineMap M).Isomorphic (H * (primeLine x)^c)) :
    (g.lineMap M).Isomorphic (M^d) := by
  have hprime := negative_polarization_power π dim f hf ha hp hx hneg hs
  have h := hM.pull f
  have h₁ : f.lineMap (s.lineMap M) = s.lineMap (g.lineMap M) := by
    change ((f.lineMap).comp s.lineMap) M = ((s.lineMap).comp g.lineMap) M
    rw [← Scheme.Hom.comp_lineMap,← Scheme.Hom.comp_lineMap,he]
  rw [h₁,map_mul,map_zpow] at h
  have h₂ := hp.mul (hprime.zpow c)
  have ht : (H^d * ((primeLine x)^d)^c).Isomorphic ((H * (primeLine x)^c)^d) := by
    rw [mul_pow,← zpow_natCast (primeLine x),← zpow_mul,← zpow_natCast ((primeLine x)^c),← zpow_mul,
      mul_comm (d:ℤ) c]
  have hfinal := h.trans (h₂.trans (ht.trans (hM.pow d).symm))
  have := hb.isDominant
  apply birat_picard_injective s ρ dimY hb
  rw [map_pow]
  exact hfinal

end DML.Ramification
