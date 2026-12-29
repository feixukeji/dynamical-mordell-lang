import LineKernelPower
import LineRamification
import LineFullOrder
import SingleFibreLength
import PolarizedRank
import AttractionGrowth
import FixedStalk
import LineIdealBound

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing Order Function Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification DML.Extension
open scoped ENat Topology

private theorem dvr_le_power {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (I : Ideal R) (d : ℕ)
    (he : Module.length R (R ⧸ I) = d) : I ≤ maximalIdeal R ^ d := by
  let e := IsDiscreteValuationRing.idealOrderIsoENat R
  by_contra hn
  have hle : maximalIdeal R ^ d ≤ I :=
    (le_total (e I) (e (maximalIdeal R ^ d))).elim
      (fun h => (hn (e.le_iff_le.mp h)).elim) (fun h => e.le_iff_le.mp h)
  have hlt : maximalIdeal R ^ d < I := lt_of_le_of_ne hle (fun h => hn h.ge)
  have hh := Order.coheight_add_one_le hlt
  rw [IsDiscreteValuationRing.coheight_pow_maximalIdeal, ← Module.length_quotient, he] at hh
  have hh' : d + 1 ≤ d := by exact_mod_cast hh
  omega

set_option backward.isDefEq.respectTransparency false in
private theorem restricted_power {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] {d : ℕ}
    (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    {p : space K} (hc : IsClosed {p}) (hs : (⇑f) ⁻¹' {p} = {p})
    (z : source K) (hz : l.incl z = p) :
    (fibreIdeal f (l.incl z)).map (l.incl.mapOs z) ≤ maximalIdeal ((source K).Os z)^d := by
  have := Line.integral_source K
  have := l.closed_immersion
  have hzc : IsClosed {z} := IntegralFibers.reflects_closed l.incl z (hz ▸ hc)
  have hr : range (l.incl ≫ f) ⊆ l.carrier := by
    rintro _ ⟨w,rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hl.ge (mem_range_self _)
  obtain ⟨u,hfin,hdom,hu,hdeg⟩ := line_restriction_degree f hf hp l.incl l.incl
    l.over l.over l.pull l.pull hr
  have := hfin
  have := hdom
  have huK : u ≫ lineBase K = lineBase K := by
    calc
      _ = u ≫ l.incl ≫ base K := by rw [l.over]
      _ = _ := by rw [← Category.assoc,hu,Category.assoc,hf,l.over]
  have : Smooth (lineBase K) := inferInstance
  have : Flat u := u.flat_of_smooth_lqf (lineBase K) (lineBase K) (fun x => by
    change (prod.fst : source K ⟶ Sp K).rdim (u x) ≤ (prod.fst : source K ⟶ Sp K).rdim x
    rw [PSpace.rdim_fst, PSpace.rdim_fst])
  have : IsProjective (lineBase K) := inferInstance
  have huf : (⇑u) ⁻¹' {u z} = {z} := by
    ext y
    constructor
    · intro hy
      apply mem_singleton_iff.mpr
      apply l.incl.isEmbedding.injective
      have he : f (l.incl y) = f (l.incl z) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← hu,
          Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, show u y = u z from hy]
      have hfp : f p = p := hs.ge (mem_singleton p)
      exact (hs.le (show f (l.incl y) ∈ ({p} : Set _) by rw [he,hz,hfp]; rfl)).trans hz.symm
    · intro hy
      rw [mem_singleton_iff.mp hy]
      rfl
  have hlen := singleton_length (lineBase K) u z (image_closed u hzc) huf
  rw [hdeg] at hlen
  have hsmo := Line.source_smooth K
  have := hsmo.smooth
  have := (lineBase K).isRegularLocalRing z
  have := (lineBase K).isDomain_os z
  have he := (lineBase K).rdim_eq z
  rw [hsmo.rdim, height_zero_of_closed hzc, zero_add, Scheme.coheight_of_regular] at he
  have := dvr_of_embedding_dim ((source K).Os z) (Nat.cast_injective (R := ℕ∞) he.symm)
  have hpow : fibreIdeal u z ≤ maximalIdeal ((source K).Os z)^d :=
    dvr_le_power _ _ (by simpa only [localLength, fibreIdeal] using hlen)
  have hinc : fibreIdeal l.incl z = maximalIdeal ((source K).Os z) :=
    map_maximalIdeal_of_surjective _ (l.incl.stalkMap_surjective z)
  have heq : (fibreIdeal f (l.incl z)).map (l.incl.mapOs z) = fibreIdeal u z := by
    rw [← fibre_comp, ← hu, fibre_comp, show fibreIdeal l.incl (u z) = _ from
      map_maximalIdeal_of_surjective _ (l.incl.stalkMap_surjective (u z))]
    rfl
  rwa [heq]

set_option backward.isDefEq.respectTransparency false in
private theorem fixed_raw {X : Scheme.{0}} (f : X ⟶ X) {p : X} (hfix : f p = p)
    (s : X.Raw) : fixedStalk f hfix (s p) = f.rawMap s p := by
  have aux (q : X) (hq : f p = q) :
      f.mapOs' p q hq (s q) = f.rawMap s p := by
    subst q
    rw [Scheme.Hom.mapOs'_rfl, Scheme.Hom.rawMap_apply]
  exact aux p hfix

set_option backward.isDefEq.respectTransparency false in
theorem line_full_order {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    {p : space K} (hc : IsClosed {p}) (hline : p ∈ l.carrier)
    (hfix : f p = p) (hs : (⇑f) ⁻¹' {p} = {p}) (k : ℕ) :
    localIdeal f p (k+1) ≤ maximalIdeal ((space K).Os p)^(d^k) := by
  classical
  obtain ⟨z,hz⟩ := hline
  subst p
  obtain ⟨s,u,hsr,hse,heq⟩ := line_pull_power hf hd hp l hl
  let M := maximalIdeal ((space K).Os (l.incl z))
  let φ := fixedStalk f hfix
  let ψ := l.incl.mapOs z
  have := l.closed_immersion
  have hsur : Function.Surjective ψ := l.incl.stalkMap_surjective z
  have hker : RingHom.ker ψ ≤ Ideal.span {s (l.incl z)} :=
    line_ker_le hf hp l hl hsr hse z hc
  have hJ : M.map φ = fibreIdeal f (l.incl z) := fixedStalk_ideal f hfix
  have hM : M.map φ ≤ M := by
    exact le_maximalIdeal (map_maximalIdeal_lt_top φ).ne
  have ha : s (l.incl z) ∈ M := mem_nonunits_iff.mpr ((hse _).mpr (mem_range_self z))
  have h1 : M.map φ ≤ M^d ⊔ Ideal.span {s (l.incl z)} := by
    have hh := restricted_power hf hp l hl hc hs z rfl
    have hm : (M^d).map ψ = maximalIdeal ((source K).Os z)^d := by
      rw [Ideal.map_pow, map_maximalIdeal_of_surjective _ hsur]
    rw [← hm, ← hJ] at hh
    have hh' := Ideal.map_le_iff_le_comap.mp hh
    rw [Ideal.comap_map_of_surjective' _ hsur] at hh'
    exact hh'.trans (sup_le_sup_left hker _)
  have h2 : (Ideal.span {s (l.incl z)}).map φ ≤ (Ideal.span {s (l.incl z)})^d := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow]
    apply Ideal.span_le.mpr
    intro a ha'
    rw [mem_singleton_iff] at ha'
    subst a
    change φ (s (l.incl z)) ∈ Ideal.span {s (l.incl z)^d}
    rw [fixed_raw f hfix, heq]
    change u.val (l.incl z) * (s (l.incl z))^d ∈ _
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hb := iterate_order φ M (s (l.incl z)) d ha hM h1 h2 k
  apply (iterate_germ_mem_iff f (l.incl z) hfix (k+1) (d^k)).mp
  intro x hx
  have hx' (n : ℕ) : (⇑φ)^[n] x ∈ (fun J : Ideal ((space K).Os (l.incl z)) => J.map φ)^[n] M := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      exact Ideal.mem_map_of_mem φ ih
  exact hb (hx' (k+1))

end DML.ProjectivePlane
