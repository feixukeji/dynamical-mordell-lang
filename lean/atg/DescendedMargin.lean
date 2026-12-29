import DescendedPositivity
import ContractionMargin

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
theorem descended_margin {K : Type} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) [IsProjective π] [Smooth π]
    [IsProjective ρ] [Smooth ρ] (dx : topologicalKrullDim X = 2)
    (_dy : topologicalKrullDim Y = 2) (σ : X ⟶ Y) [IsProper σ] [IsDominant σ]
    (hπ : σ ≫ ρ = π) {x : X} (hx : Order.height x = 1) {p : Y}
    (hc : IsClosed {p}) (hD : (⇑σ) ⁻¹' {p} = closure {x})
    (hU : ∀ w : X, w ∉ closure {x} → σ w ∈ isoLocus σ)
    {H : X.Line} (hH : H.IsAmple) {a : ℤ} (_ha : 0 < a)
    (hneg : weight (primeLine x) x < 0) {M A : Y.Line}
    (hM : (σ.lineMap M).Isomorphic (H * (primeLine x)^a)) :
    ∃ n : ℕ, 0 < n ∧ ∀ y : Y, Order.height y = 1 →
      weight A y < (n:ℤ) * weight M y := by
  classical
  have := IsProjective.isProper π
  have := IsProjective.isProper ρ
  have : LocallyOfFiniteType ρ := inferInstance
  have : LocallyOfFiniteType (σ ≫ ρ) := by rw [hπ]; infer_instance
  obtain ⟨n,hn,hmargin⟩ := contraction_margin π hx ρ σ M hD hH hM hneg dx (A := A)
  have hsur : Function.Surjective σ := range_eq_univ.mp
    (σ.isClosedMap.isClosed_range.closure_eq.symm.trans σ.denseRange.closure_range)
  refine ⟨n,hn, fun y hy => ?_⟩
  obtain ⟨z,hz⟩ := hsur y
  have hyp : y ≠ p := by
    intro e
    rw [e, height_zero_of_closed hc] at hy
    exact zero_ne_one hy
  have hzout : z ∉ closure {x} := fun hh => hyp (hz.symm.trans (hD.ge hh))
  have hzU := hU z hzout
  have hzh : Order.height z = 1 := by
    -- Heights are preserved on the isomorphism locus.
    obtain ⟨U,hiso,hzU'⟩ := mem_isoLocus.mp hzU
    have : IsIso (σ ∣_ U) := hiso
    have : IsOpenImmersion (σ ∣_ U) := inferInstance
    let V := σ ⁻¹ᵁ U
    let z' : V.toScheme := ⟨z,hzU'⟩
    have h1 := (U.ι ≫ ρ).height_eq_of_isOpenImmersion (σ ∣_ U) z'
    have h2 := ρ.height_eq_of_isOpenImmersion U.ι ((σ ∣_ U) z')
    have h3 := (σ ≫ ρ).height_eq_of_isOpenImmersion V.ι z'
    have he : U.ι ((σ ∣_ U) z') = σ z := morphismRestrict_base_coe σ U z'
    rw [he] at h2
    change Order.height (σ z) = Order.height ((σ ∣_ U) z') at h2
    change Order.height z = Order.height z' at h3
    exact h3.trans (h1.symm.trans (h2.symm.trans (hz ▸ hy)))
  have hzx : z ≠ x := fun hh => hzout (hh ▸ subset_closure rfl)
  have hmarg := hmargin z hzh hzx
  by_contra! hbad
  have hbad' : weight (M^n / A) y ≤ 0 := by
    rw [← zpow_natCast M n, div_eq_mul_inv, ← zpow_neg_one, weight_mul_prime ρ hy,
      weight_zpow_prime ρ hy, weight_zpow_prime ρ hy]
    omega
  have hh := weight_pull_nonpos π ρ σ hzh (hz ▸ hy) (M^n / A) (hz ▸ hbad')
  rw [map_div, map_pow, ← zpow_natCast (σ.lineMap M) n, div_eq_mul_inv, ← zpow_neg_one, weight_mul_prime π hzh,
    weight_zpow_prime π hzh, weight_zpow_prime π hzh] at hh
  omega

end DML.Ramification
