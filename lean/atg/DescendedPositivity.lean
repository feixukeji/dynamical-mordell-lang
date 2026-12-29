import ContractionMargin
import ContractionPicard

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set IsLocalRing TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency false in
private theorem iso_local {K : Type} [Field K] {X Y : Scheme.{0}} (f : X ⟶ Y)
    (ρ : Y ⟶ Sp K) [LocallyOfFiniteType ρ] [LocallyOfFiniteType (f ≫ ρ)] (z : X)
    (hz : f z ∈ isoLocus f) :
    Function.Bijective (f.mapOs z) ∧ Order.height (f z) = Order.height z := by
  have ⟨U,hU,hzU⟩ := mem_isoLocus.mp hz
  have : IsIso (f ∣_ U) := hU
  have : IsOpenImmersion (f ∣_ U) := inferInstance
  let V := f ⁻¹ᵁ U
  let z' : V.toScheme := ⟨z,hzU⟩
  have hb : Function.Bijective ((V.ι ≫ f).mapOs z') := by
    have he : V.ι ≫ f = (f ∣_ U) ≫ U.ι := (morphismRestrict_ι f U).symm
    rw [he, Scheme.Hom.comp_mapOs]
    exact ( (f ∣_ U).bijective_mapOs z').comp (U.ι.bijective_mapOs _)
  have hb' : Function.Bijective (f.mapOs z) := by
    rw [Scheme.Hom.comp_mapOs] at hb
    constructor
    · intro a b hab
      apply hb.injective
      change V.ι.mapOs z' (f.mapOs z a) = V.ι.mapOs z' (f.mapOs z b)
      rw [hab]
    · intro b
      obtain ⟨a,ha⟩ := hb.surjective (V.ι.mapOs z' b)
      exact ⟨a, (V.ι.bijective_mapOs z').injective ha⟩
  refine ⟨hb', ?_⟩
  have h1 := (U.ι ≫ ρ).height_eq_of_isOpenImmersion (f ∣_ U) z'
  have h2 := ρ.height_eq_of_isOpenImmersion U.ι ((f ∣_ U) z')
  have h3 := (f ≫ ρ).height_eq_of_isOpenImmersion V.ι z'
  have he : U.ι ((f ∣_ U) z') = f z := morphismRestrict_base_coe f U z'
  rw [he] at h2
  change Order.height (f z) = Order.height ((f ∣_ U) z') at h2
  change Order.height z = Order.height z' at h3
  exact h2.trans (h1.trans h3.symm)

private theorem curve_factor {X Y : Scheme.{0}} (σ : X ⟶ Y) (z : X) :
    ∃ u : locus z ⟶ locus (σ z), IsDominant u ∧
      u ≫ incl (σ z) = incl z ≫ σ := by
  let I := vanishingIdeal (Closeds.closure {z})
  let J := vanishingIdeal (Closeds.closure {σ z})
  have h : J ≤ I.map σ := by
    unfold I J
    rw [map_vanishingIdeal]
    apply vanishingIdeal_antimono
    apply Closeds.closure_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr hy).map σ.continuous)
  let u := subschemeMap I J σ h
  have he : u ≫ incl (σ z) = incl z ≫ σ := subschemeMap_subschemeι I J σ h
  refine ⟨u, ⟨?_⟩, he⟩
  have hg : u (genericPoint (locus z)) = genericPoint (locus (σ z)) := by
    apply (incl (σ z)).isEmbedding.injective
    rw [← Scheme.Hom.comp_apply, he, Scheme.Hom.comp_apply, locus_generic, locus_generic]
  rw [denseRange_iff_closure_range]
  apply eq_univ_of_forall
  intro y
  have hy : genericPoint (locus (σ z)) ∈ closure (range (⇑u)) :=
    hg ▸ subset_closure (mem_range_self _)
  exact (genericPoint_specializes y).mem_closed isClosed_closure hy

set_option backward.isDefEq.respectTransparency false in
theorem weight_pull_nonpos {K : Type} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) [IsProjective π] [IsProjective ρ]
    (σ : X ⟶ Y) {z : X} (hz : Order.height z = 1) (hy : Order.height (σ z) = 1)
    (M : Y.Line) (hm : weight M (σ z) ≤ 0) : weight (σ.lineMap M) z ≤ 0 := by
  have := IsProjective.of_isClosedImmersion (incl z)
  have := IsProjective.of_isClosedImmersion (incl (σ z))
  have := IsProjective.comp (incl z) π
  have := IsProjective.comp (incl (σ z)) ρ
  obtain ⟨u,hu,he⟩ := curve_factor σ z
  have := hu
  have h1 : degree (1 : (locus z).Line) = 0 := by
    have hh := degree_mul (incl z ≫ π) (locus_dim z hz) 1 1
    rw [one_mul] at hh
    omega
  change degree ((incl (σ z)).lineMap M) ≤ 0 at hm
  have h1' : degree (1 : (locus (σ z)).Line) = 0 := by
    have hh := degree_mul (incl (σ z) ≫ ρ) (locus_dim (σ z) hy) 1 1
    rw [one_mul] at hh
    omega
  have hm' : degree ((incl (σ z)).lineMap M) ≤ degree (1 : (locus (σ z)).Line) := by
    rw [h1']
    exact hm
  have hh := pull_degree_le (incl (σ z) ≫ ρ) (locus_dim (σ z) hy)
    (incl z ≫ π) (locus_dim z hz) u (L := (incl (σ z)).lineMap M) (M := 1) hm'
  rw [map_one, h1, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, he,
    Scheme.Hom.comp_lineMap] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
theorem descended_positive {K : Type} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) [IsProjective π] [Smooth π]
    [IsProjective ρ] [Smooth ρ] (dx : topologicalKrullDim X = 2)
    (_dy : topologicalKrullDim Y = 2) (σ : X ⟶ Y) [IsProper σ] [IsDominant σ]
    (_hπ : σ ≫ ρ = π) {x : X} (hx : Order.height x = 1) {p : Y}
    (hc : IsClosed {p}) (hD : (⇑σ) ⁻¹' {p} = closure {x})
    (hU : ∀ w : X, w ∉ closure {x} → σ w ∈ isoLocus σ)
    {H : X.Line} (hH : H.IsAmple) {a : ℤ} (ha : 0 < a)
    (_hneg : weight (primeLine x) x < 0) {M : Y.Line}
    (hM : (σ.lineMap M).Isomorphic (H * (primeLine x)^a)) :
    ∀ y : Y, Order.height y = 1 → 0 < weight M y := by
  classical
  have hsur : Function.Surjective σ := range_eq_univ.mp
    (σ.isClosedMap.isClosed_range.closure_eq.symm.trans σ.denseRange.closure_range)
  intro y hy
  obtain ⟨z,hz⟩ := hsur y
  have hyp : y ≠ p := by
    intro e
    rw [e, height_zero_of_closed hc] at hy
    exact zero_ne_one hy
  have hzout : z ∉ closure {x} := fun hh => hyp (hz.symm.trans (hD.ge hh))
  have hzU := hU z hzout
  have hzh : Order.height z = 1 := (iso_local σ ρ z hzU).2.symm.trans (hz ▸ hy)
  have hzx : z ≠ x := fun hh => hzout (hh ▸ subset_closure rfl)
  have hpos : 0 < weight (σ.lineMap M) z := by
    rw [weight_congr_prime π hzh hM, weight_mul_prime π hzh,
      weight_zpow_prime π hzh]
    have hp := weight_pos z π hzh hH
    have hn := distinct_prime_nonnegative π dx hx hzh hzx.symm
    have := mul_nonneg ha.le hn
    omega
  by_contra! hn
  have hh := weight_pull_nonpos π ρ σ hzh (hz ▸ hy) M (hz ▸ hn)
  omega

end DML.Ramification
