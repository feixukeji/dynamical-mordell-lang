import LineFibre
import FrameOrder
import CurveExceptions

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification DML.Extension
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
theorem moving_fibre_square {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) [IsFinite f] (hf : f ≫ base K = base K)
    {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {p : space K} (hc : IsClosed {p}) (hs : (⇑f) ⁻¹' {f p} = {p})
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
    have : l.incl y = p := hs.le (show f (l.incl y) ∈ ({f p} : Set _) by rw [he,hz]; rfl)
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


set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem moving_fibre_mod_line {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) [IsFinite f] [IsDominant f] (hf : f ≫ base K = base K)
    {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {p : space K} (hc : IsClosed {p}) (hsing : (⇑f) ⁻¹' {f p} = {p})
    (l m : Line K) (hl : p ∈ l.carrier) (hr : range (l.incl ≫ f) ⊆ m.carrier)
    {s : (space K).Raw} (hs : (hyperplane K).Reg s)
    (he : ∀ z, ¬ IsUnit (s z) ↔ z ∈ l.carrier) :
    fibreIdeal f p ≤ maximalIdeal ((space K).Os p)^2 ⊔ Ideal.span {s p} := by
  classical
  obtain ⟨z,hz⟩ := hl
  subst p
  have := l.closed_immersion
  have hsq := moving_fibre_square f hf hd hp hc hsing l m hr z rfl
  let ψ := l.incl.mapOs z
  have hsur : Function.Surjective ψ := l.incl.stalkMap_surjective z
  have hh : (fibreIdeal f (l.incl z)).map ψ ≤ maximalIdeal ((source K).Os z)^2 := by
    have hh' : fibreIdeal (l.incl ≫ f) z ≤ maximalIdeal ((source K).Os z)^2 := hsq
    rw [fibre_comp] at hh'
    exact hh'
  have hm : ((maximalIdeal ((space K).Os (l.incl z)))^2).map ψ =
      maximalIdeal ((source K).Os z)^2 := by
    rw [Ideal.map_pow, map_maximalIdeal_of_surjective _ hsur]
  rw [← hm] at hh
  have hh' := Ideal.map_le_iff_le_comap.mp hh
  rw [Ideal.comap_map_of_surjective' _ hsur] at hh'
  have hid : (((𝟙 (space K) : space K ⟶ space K).lineMap
      (hyperplane K))).Isomorphic (hyperplane K ^ 1) := by
    rw [Scheme.Hom.id_lineMap, pow_one]
    exact LineBundle.Isomorphic.refl _
  have hli : (⇑(𝟙 (space K) : space K ⟶ space K)) ⁻¹' l.carrier = l.carrier := by simp
  exact hh'.trans (sup_le_sup_left (line_ker_le (f := 𝟙 _) (by simp) hid l hli hs he z hc) _)

private theorem direction_intersection {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    {s t : R} (ht : Prime t) (hnt : ¬ t ∣ s)
    (hm : maximalIdeal R = Ideal.span {s} ⊔ Ideal.span {t}) :
    (maximalIdeal R ^ 2 ⊔ Ideal.span {s}) ⊓
      (maximalIdeal R ^ 2 ⊔ Ideal.span {t}) ≤ maximalIdeal R ^ 2 := by
  intro x hx
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hx.1
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp hb
  have hb' : b ∈ maximalIdeal R ^ 2 ⊔ Ideal.span {t} := by
    rw [← hab] at hx
    exact ((maximalIdeal R ^ 2 ⊔ Ideal.span {t}).add_mem_iff_right
      (Ideal.mem_sup_left ha)).mp hx.2
  have hc' : c ∈ maximalIdeal R := by
    apply mem_nonunits_iff.mpr
    intro hcu
    have hsQ : s ∈ Ideal.span {t} ⊔ maximalIdeal R ^ 2 := by
      have hh : s*c ∈ Ideal.span {t} ⊔ maximalIdeal R ^ 2 := by
        rw [sup_comm]
        exact hc ▸ hb'
      exact (Ideal.mul_unit_mem_iff_mem _ hcu).mp hh
    have hh := pure_power_order ht hnt (hm.trans (sup_comm ..)) 1 (isUnit_one : IsUnit (1 : R))
    apply hh
    simpa using hsQ
  have hsM : s ∈ maximalIdeal R := hm.ge (Ideal.mem_sup_left (Ideal.subset_span rfl))
  rw [← hab]
  apply (maximalIdeal R ^ 2).add_mem ha
  rw [hc, pow_two]
  exact Ideal.mul_mem_mul hsM hc'

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem source_lines_unique {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f] (hf : f ≫ base K = base K)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {p : space K} (hc : IsClosed {p}) (hsing : (⇑f) ⁻¹' {f p} = {p})
    (hn : ¬ localIdeal f p 1 ≤ maximalIdeal ((space K).Os p)^2)
    (l m l' m' : Line K) (hl : p ∈ l.carrier) (hl' : p ∈ l'.carrier)
    (hm : range (l.incl ≫ f) ⊆ m.carrier) (hm' : range (l'.incl ≫ f) ⊆ m'.carrier) :
    l.carrier = l'.carrier := by
  classical
  by_contra hne
  obtain ⟨s,hs,he⟩ := l.equation
  obtain ⟨t,ht,he'⟩ := l'.equation
  have h₁ := moving_fibre_mod_line f hf hd hp hc hsing l m hl hm hs he
  have h₂ := moving_fibre_mod_line f hf hd hp hc hsing l' m' hl' hm' ht he'
  have := integral K
  have := (base K).isRegularLocalRing p
  have : IsDomain ((space K).Os p) := IsRegularLocalRing.isDomain _
  have hst := line_pair_germs l l' hne hc hl hl' hs ht he he'
  have hprime : Prime (t p) := ray_prime hc ⟨ht,l',hl',he'⟩
  have hnd : ¬ t p ∣ s p := by
    intro h
    have hh : maximalIdeal ((space K).Os p) = Ideal.span {t p} := by
      rw [hst, sup_eq_right.mpr (Ideal.span_singleton_le_span_singleton.mpr h)]
    have hg := Submodule.spanFinrank_span_le_ncard_of_finite
      (R := (space K).Os p) (Set.finite_singleton (t p))
    rw [Ideal.submodule_span_eq, ← hh, ← embeddingDim_eq_spanFinrank,
      plane_embedding_dim hc, Set.ncard_singleton] at hg
    omega
  have hbound : fibreIdeal f p ≤ maximalIdeal ((space K).Os p)^2 :=
    (le_inf h₁ h₂).trans (direction_intersection hprime hnd hst)
  apply hn
  change fibreIdeal (morphismIterate f 1) p ≤ _
  rwa [show morphismIterate f 1 = f by simp [morphismIterate]]

theorem source_lines_unique_exceptional {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f] (hf : f ≫ base K = base K)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {p : space K} (hp0 : p ∈ exceptionalPoints f)
    (hn : ¬ localIdeal f p 1 ≤ maximalIdeal ((space K).Os p)^2)
    (l m l' m' : Line K) (hl : p ∈ l.carrier) (hl' : p ∈ l'.carrier)
    (hm : range (l.incl ≫ f) ⊆ m.carrier) (hm' : range (l'.incl ≫ f) ⊆ m'.carrier) :
    l.carrier = l'.carrier :=
  source_lines_unique hf hd hp hp0.1 (exceptional_next_fibre f hp0).2 hn
    l m l' m' hl hl' hm hm'

end DML.ProjectivePlane
