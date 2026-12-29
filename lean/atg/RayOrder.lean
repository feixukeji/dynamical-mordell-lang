module

public import PencilDegreeMap

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification
open scoped ENat

private theorem ideal_le_power_of_length {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (I : Ideal R) (d : ℕ)
    (h : Module.length R (R ⧸ I) = d) : I ≤ maximalIdeal R ^ d := by
  let e := IsDiscreteValuationRing.idealOrderIsoENat R
  by_contra hn
  have hle : maximalIdeal R ^ d ≤ I := by
    have hh := le_total (e I) (e (maximalIdeal R ^ d))
    exact hh.elim (fun h => (hn (e.le_iff_le.mp h)).elim) (fun h => e.le_iff_le.mp h)
  have hlt : maximalIdeal R ^ d < I := lt_of_le_of_ne hle (fun e => hn e.ge)
  have hh := Order.coheight_add_one_le hlt
  rw [IsDiscreteValuationRing.coheight_pow_maximalIdeal, ← Module.length_quotient, h] at hh
  have hh' : d + 1 ≤ d := by exact_mod_cast hh
  omega

set_option backward.isDefEq.respectTransparency false in
theorem ray_order {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) (_hf : f ≫ base K = base K) {d : ℕ} (_hd : 0 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {p : space K} (hc : IsClosed {p}) (hs : (⇑f) ⁻¹' {p} = {p})
    (h : Pencil f p d) (l m : Line K) (hl : p ∈ l.carrier) (hm : p ∈ m.carrier)
    (hne : f '' l.carrier ≠ m.carrier)
    {s : (space K).Raw} (hreg : (hyperplane K).Reg s)
    (hsupp : ∀ z : space K, ¬ IsUnit (s z) ↔ z ∈ m.carrier)
    (z : source K) (hz : l.incl z = p) :
    (l.incl ≫ f).rawMap s z ∈ maximalIdeal ((source K).Os z)^d ∧
      (l.incl ≫ f).rawMap s z ≠ 0 := by
  have := Line.integral_source K
  have := l.closed_immersion
  have hzc : IsClosed {z} := IntegralFibers.reflects_closed l.incl z (hz ▸ hc)
  obtain ⟨n,hn,he,_⟩ := h l hl
  have hfp : f p = p := hs.ge (mem_singleton _)
  let t := (l.incl ≫ f).rawMap s
  have ht : (((l.incl ≫ f).lineMap (hyperplane K))).Reg t := hreg.pull _
  have hnon (y : source K) : ¬ IsUnit (t y) ↔ y = z := by
    constructor
    · intro hy
      have hfy : f (l.incl y) ∈ m.carrier := (hsupp _).mp
        (fun hu => hy (((l.incl ≫ f).isUnit_rawMap s y).mpr hu))
      have hny : f (l.incl y) ∈ n.carrier := he.le ⟨_,⟨y,rfl⟩,rfl⟩
      have hfy' : f (l.incl y) = p := by
        by_contra hn'
        have eq := Line.pair_unique n m hc (Ne.symm hn') hn hny hm hfy
        exact hne (he.trans eq)
      apply l.incl.isEmbedding.injective
      exact (hs.le (show f (l.incl y) ∈ ({p} : Set _) from hfy')).trans hz.symm
    · intro hy hu
      subst y
      have hu' := ((l.incl ≫ f).isUnit_rawMap s z).mp hu
      rw [Scheme.Hom.comp_apply, hz, hfp] at hu'
      exact (hsupp p).mpr hm hu'
  obtain ⟨w,hw,_⟩ := Line.second_point z hzc
  have htz : t ≠ 0 := by
    intro ht0
    have hh : ¬ IsUnit (t w) := by rw [ht0]; exact not_isUnit_zero
    exact hw ((hnon w).mp hh)
  have htne : ∀ y : source K, t y ≠ 0 := fun y =>
    (reg_ne_zero_iff ht y).mp htz
  have hdeg : degree ((l.incl ≫ f).lineMap (hyperplane K)) = (d : ℤ) := by
    have hh := degree_congr (lineBase K) (Line.source_dim K) (hp.pull l.incl)
    rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap,
      map_pow, Numeric.power_degree (lineBase K) (Line.source_dim K), l.degree_one, mul_one] at hh
    exact hh
  have hez := degree_eq_zeros (lineBase K) (Line.source_dim K) ht htz
  rw [hdeg] at hez
  have hfz := finiteZeros (lineBase K) (Line.source_dim K).le ht htz
  have hz0 (y : source K) (hy : y ≠ z) : (vanishing t y).toNat = 0 := by
    rw [(vanishing_eq_zero y).mpr (not_not.mp (mt (hnon y).mp hy))]
    rfl
  have hlen : vanishing t z = (d : ℕ∞) := by
    change (d : ℤ) = ↑(∑ᶠ y : source K, (vanishing t y).toNat) at hez
    rw [finsum_eq_single _ z hz0] at hez
    have he' : (vanishing t z).toNat = d := by exact_mod_cast hez.symm
    rw [← ENat.natCast_toNat (hfz.length z).ne, he']
  have := (Line.source_smooth K).smooth
  have := (lineBase K).isRegularLocalRing z
  have := (lineBase K).isDomain_os z
  have hh := (lineBase K).rdim_eq z
  rw [(Line.source_smooth K).rdim, height_zero_of_closed hzc, zero_add,
    Scheme.coheight_of_regular] at hh
  have := dvr_of_embedding_dim ((source K).Os z) (Nat.cast_injective (R := ℕ∞) hh.symm)
  have hl' : Module.length ((source K).Os z)
      (((source K).Os z) ⧸ Ideal.span {t z}) = d := hlen
  have hle := ideal_le_power_of_length _ d hl'
  exact ⟨hle (Ideal.subset_span (mem_singleton _)), htne z⟩

end DML.ProjectivePlane
