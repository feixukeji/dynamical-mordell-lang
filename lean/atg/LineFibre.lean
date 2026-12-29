module

public import LineImageDegree
public import PencilDegreeMap

/-! A singleton fibre forces ramification of the map on the line. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification
open scoped ENat

private theorem dvr_ideal_le_square {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (I : Ideal R) {d : ℕ} (hd : 1 < d)
    (he : Module.length R (R ⧸ I) = d) : I ≤ maximalIdeal R ^ 2 := by
  let e := IsDiscreteValuationRing.idealOrderIsoENat R
  by_contra hn
  have hle : maximalIdeal R ^ 2 ≤ I := by
    have hh := le_total (e I) (e (maximalIdeal R ^ 2))
    exact hh.elim (fun h => (hn (e.le_iff_le.mp h)).elim) (fun h => e.le_iff_le.mp h)
  have hlt : maximalIdeal R ^ 2 < I := lt_of_le_of_ne hle (fun e => hn e.ge)
  have hh := Order.coheight_add_one_le hlt
  rw [IsDiscreteValuationRing.coheight_pow_maximalIdeal, ← Module.length_quotient, he] at hh
  have hh' : d + 1 ≤ 2 := by exact_mod_cast hh
  omega

private def imageMax {X Y : Scheme.{0}} (g : X ⟶ Y) (z : X) : Ideal (X.Os z) :=
  (maximalIdeal (Y.Os (g z))).map (g.mapOs z)

set_option backward.isDefEq.respectTransparency false in
private theorem imageMax_comp {X Y Z : Scheme.{0}} (a : X ⟶ Y) (b : Y ⟶ Z) (z : X) :
    imageMax (a ≫ b) z ≤ imageMax a z := by
  unfold imageMax
  rw [Scheme.Hom.comp_mapOs, ← Ideal.map_map]
  apply Ideal.map_mono
  exact le_maximalIdeal (map_maximalIdeal_lt_top (b.mapOs (a z))).ne

set_option backward.isDefEq.respectTransparency false in
theorem line_fibre_square {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) [IsFinite f] (hf : f ≫ base K = base K)
    {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {p : space K} (hc : IsClosed {p}) (hs : (⇑f) ⁻¹' {p} = {p})
    (l m : Line K) (hr : Set.range (l.incl ≫ f) ⊆ m.carrier)
    (z : source K) (hz : l.incl z = p) :
    (maximalIdeal ((space K).Os ((l.incl ≫ f) z))).map ((l.incl ≫ f).mapOs z) ≤
      maximalIdeal ((source K).Os z)^2 := by
  have := Line.integral_source K
  have := l.closed_immersion
  have := m.closed_immersion
  have hzc : IsClosed {z} := IntegralFibers.reflects_closed l.incl z (hz ▸ hc)
  obtain ⟨u,hfin,hdom,hu,hdg⟩ := line_restriction_degree f hf hp l.incl m.incl
    l.over m.over l.pull m.pull hr
  have := hfin
  have := hdom
  have huf : ∀ y : source K, u y = u z → y = z := by
    intro y hy
    apply l.incl.isEmbedding.injective
    have he : f (l.incl y) = f (l.incl z) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← hu,
        Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hy]
    have hfp : f p = p := hs.ge (mem_singleton p)
    have : l.incl y = p := hs.le (show f (l.incl y) ∈ ({p} : Set _) by rw [he,hz,hfp]; rfl)
    exact this.trans hz.symm
  have huK : u ≫ lineBase K = lineBase K := by
    calc
      _ = u ≫ m.incl ≫ base K := by rw [m.over]
      _ = _ := by rw [← Category.assoc,hu,Category.assoc,hf,l.over]
  have : Smooth (lineBase K) := inferInstance
  have : Flat u := u.flat_of_smooth_lqf (lineBase K) (lineBase K) (fun x => by
    change (prod.fst : source K ⟶ Sp K).rdim (u x) ≤ (prod.fst : source K ⟶ Sp K).rdim x
    rw [PSpace.rdim_fst, PSpace.rdim_fst])
  have : IsProjective (lineBase K) := inferInstance
  have huc : IsClosed {u z} := image_closed u hzc
  have hlen := full_length u (lineBase K) z huc huf
  rw [hdg] at hlen
  have hsmo := Line.source_smooth K
  have := hsmo.smooth
  have := (lineBase K).isRegularLocalRing z
  have := (lineBase K).isDomain_os z
  have he := (lineBase K).rdim_eq z
  rw [hsmo.rdim, height_zero_of_closed hzc, zero_add, Scheme.coheight_of_regular] at he
  have := dvr_of_embedding_dim ((source K).Os z) (Nat.cast_injective (R := ℕ∞) he.symm)
  have hsq : imageMax u z ≤ maximalIdeal ((source K).Os z)^2 :=
    dvr_ideal_le_square _ hd (by simpa only [localLength, imageMax] using hlen)
  change imageMax (l.incl ≫ f) z ≤ _
  rw [← hu]
  exact (imageMax_comp u m.incl z).trans hsq

end DML.ProjectivePlane
