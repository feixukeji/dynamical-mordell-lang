import LineFullCycle
import LinePairGerms

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification DML.Extension

private theorem transverse_raw_zero {K : Type} [Field K] [IsAlgClosed K]
    (l : Line K) {s : (space K).Raw} (hs : (hyperplane K).Reg s)
    (he : ∀ z, ¬ IsUnit (s z) ↔ z ∈ l.carrier) : l.incl.rawMap s = 0 := by
  have := Line.integral_source K
  have := l.closed_immersion
  have hr : (l.incl.lineMap (hyperplane K)).Reg (l.incl.rawMap s) := hs.pull l.incl
  have hg : (source K).atGen (l.incl.rawMap s) = 0 := by
    let _ := (source K).fieldGeneric
    have hn : ¬ IsUnit (l.incl.rawMap s (genericPoint (source K))) :=
      fun h => (he _).mpr (mem_range_self _) ((l.incl.isUnit_rawMap _ _).mp h)
    have hz : l.incl.rawMap s (genericPoint (source K)) = 0 :=
      not_ne_iff.mp (mt isUnit_iff_ne_zero.mpr hn)
    have hh := (hr (genericPoint (source K))).toFn
    rw [hz, map_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left ((l.incl.lineMap (hyperplane K)).coeff_ne_zero _)
  apply hr.eq_of_atGen_eq (LineBundle.reg_zero _)
  simpa using hg

private theorem transverse_fixed_raw {X : Scheme.{0}} (f : X ⟶ X) {p : X} (hf : f p = p)
    (s : X.Raw) : fixedStalk f hf (s p) = f.rawMap s p := by
  have aux (q : X) (hq : f p = q) :
      f.mapOs' p q hq (s q) = f.rawMap s p := by
    subst q
    rw [Scheme.Hom.mapOs'_rfl, Scheme.Hom.rawMap_apply]
  exact aux p hf

set_option backward.isDefEq.respectTransparency false in
theorem full_transverse {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l m : Line K) (hne : l.carrier ≠ m.carrier) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    {p : space K} (hc : IsClosed {p}) (hlp : p ∈ l.carrier) (hmp : p ∈ m.carrier)
    (hsing : (⇑f) ⁻¹' {p} = {p})
    (ho : localIdeal f p 1 ≤ maximalIdeal ((space K).Os p)^d)
    {s t : (space K).Raw} (hs : (hyperplane K).Reg s) (ht : (hyperplane K).Reg t)
    (he : ∀ z, ¬ IsUnit (s z) ↔ z ∈ l.carrier)
    (he' : ∀ z, ¬ IsUnit (t z) ↔ z ∈ m.carrier) :
    ∃ a : (space K).Os p, IsUnit a ∧
      f.rawMap t p - a * (t p)^d ∈ Ideal.span {s p} * maximalIdeal ((space K).Os p)^(d-1) := by
  classical
  have := Line.integral_source K
  have := l.closed_immersion
  have hfix : f p = p := hsing.ge (mem_singleton _)
  let M := maximalIdeal ((space K).Os p)
  let φ := fixedStalk f hfix
  have hM : M.map φ = fibreIdeal f p := fixedStalk_ideal f hfix
  have hpair : M = Ideal.span {s p} ⊔ Ideal.span {t p} :=
    line_pair_germs l m hne hc hlp hmp hs ht he he'
  have hs0 : s p ∈ M := mem_nonunits_iff.mpr ((he p).mpr hlp)
  have ht0 : t p ∈ M := mem_nonunits_iff.mpr ((he' p).mpr hmp)
  have hw : φ (t p) ∈ M^d := by
    have h1 : morphismIterate f 1 = f := by simp [morphismIterate]
    change fibreIdeal (morphismIterate f 1) p ≤ _ at ho
    rw [h1, ← hM] at ho
    exact ho (Ideal.mem_map_of_mem _ ht0)
  obtain ⟨b,c,hb,hbc⟩ := parameter_split hpair (d-1) (show φ (t p) ∈ M^((d-1)+1) by
    rw [show d-1+1 = d by omega]; exact hw)
  have hbc' : φ (t p) = s p * b + c * (t p)^d := by
    simpa only [show d-1+1 = d by omega] using hbc
  have hcunit : IsUnit c := by
    by_contra hcu
    have hcM : c ∈ M := mem_nonunits_iff.mpr hcu
    let N := Ideal.span {s p} ⊔ M^(d+1)
    have htN : φ (t p) ∈ N := by
      rw [hbc']
      apply add_mem
      · exact Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.subset_span (mem_singleton _)))
      · apply Ideal.mem_sup_right
        rw [pow_succ']
        exact Ideal.mul_mem_mul hcM (Ideal.pow_mem_pow ht0 d)
    have hsN : φ (s p) ∈ N := by
      obtain ⟨z,hz⟩ := hlp
      subst p
      have hz0 := transverse_raw_zero l hs he
      have hsmall := line_ker_le hf hp l hl hs he z hc
      apply Ideal.mem_sup_left
      apply hsmall
      change l.incl.mapOs z (φ (s (l.incl z))) = 0
      rw [transverse_fixed_raw f hfix]
      obtain ⟨u,hfin,hdom,hu,_⟩ := line_restriction_degree f hf hp l.incl l.incl
        l.over l.over l.pull l.pull (by
          rintro _ ⟨w,rfl⟩
          rw [Scheme.Hom.comp_apply]
          exact hl.ge (mem_range_self _))
      have heq : (l.incl ≫ f).rawMap s = 0 := by
        rw [← hu, Scheme.Hom.comp_rawMap, RingHom.comp_apply, hz0, map_zero]
      rw [← Scheme.Hom.rawMap_apply, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, heq]
      rfl
    have hMN : M.map φ ≤ N := by
      rw [hpair, Ideal.map_sup, Ideal.map_span, Ideal.map_span]
      simp only [Set.image_singleton]
      exact sup_le (Ideal.span_le.mpr (singleton_subset_iff.mpr hsN))
        (Ideal.span_le.mpr (singleton_subset_iff.mpr htN))
    have hbound := line_ideal_bound hf hp l hl hs he p hc hlp
    have hbad : M^d ≤ N := hbound.trans (sup_le (hM ▸ hMN) le_sup_left)
    obtain ⟨z,hz⟩ := hlp
    subst p
    have := l.closed_immersion
    let ψ := l.incl.mapOs z
    have hsur : Function.Surjective ψ := l.incl.stalkMap_surjective z
    have hzc : IsClosed {z} := IntegralFibers.reflects_closed l.incl z hc
    have := Line.integral_source K
    have := (Line.source_smooth K).smooth
    have := (lineBase K).isRegularLocalRing z
    have := (lineBase K).isDomain_os z
    have hdim := (lineBase K).rdim_eq z
    rw [(Line.source_smooth K).rdim, height_zero_of_closed hzc, zero_add,
      Scheme.coheight_of_regular] at hdim
    have := dvr_of_embedding_dim ((source K).Os z) (Nat.cast_injective (R := ℕ∞) hdim.symm)
    have hsz : ψ (s (l.incl z)) = 0 := by
      rw [← Scheme.Hom.rawMap_apply, transverse_raw_zero l hs he]
      rfl
    have hmap : (M^d).map ψ ≤ (M^(d+1)).map ψ := by
      apply (Ideal.map_mono hbad).trans
      dsimp only [N]
      rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, hsz, Ideal.span_singleton_zero,
        bot_sup_eq]
    have hcontra : maximalIdeal ((source K).Os z)^d ≤ maximalIdeal ((source K).Os z)^(d+1) := by
      simpa only [Ideal.map_pow, M, ψ, map_maximalIdeal_of_surjective _ hsur] using hmap
    have hh := Order.coheight_anti hcontra
    rw [IsDiscreteValuationRing.coheight_pow_maximalIdeal,
      IsDiscreteValuationRing.coheight_pow_maximalIdeal] at hh
    have hh' : d+1 ≤ d := by exact_mod_cast hh
    omega
  refine ⟨c, hcunit, ?_⟩
  rw [← transverse_fixed_raw f hfix t, hbc']
  rw [add_sub_cancel_right]
  exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hb

set_option backward.isDefEq.respectTransparency false in
theorem transverse_mod_line {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ}
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l m : Line K) (hne : l.carrier ≠ m.carrier) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    {p : space K} (hc : IsClosed {p}) (hlp : p ∈ l.carrier) (hmp : p ∈ m.carrier)
    (hsing : (⇑f) ⁻¹' {p} = {p}) {s t : (space K).Raw}
    (hs : (hyperplane K).Reg s) (ht : (hyperplane K).Reg t)
    (he : ∀ z, ¬ IsUnit (s z) ↔ z ∈ l.carrier)
    (he' : ∀ z, ¬ IsUnit (t z) ↔ z ∈ m.carrier) :
    ∃ a : (space K).Os p, IsUnit a ∧
      f.rawMap t p - a * (t p)^d ∈ Ideal.span {s p} := by
  classical
  obtain ⟨z,hz⟩ := hlp
  subst p
  have := Line.integral_source K
  have := l.closed_immersion
  have hfix : f (l.incl z) = l.incl z := hsing.ge (mem_singleton _)
  have hzc : IsClosed {z} := IntegralFibers.reflects_closed l.incl z hc
  have hr : range (l.incl ≫ f) ⊆ range l.incl := by
    rintro _ ⟨w,rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hl.ge (mem_range_self _)
  obtain ⟨u,hfin,hdom,hu,hdeg⟩ := line_restriction_degree f hf hp l.incl l.incl
    l.over l.over l.pull l.pull hr
  have := hfin
  have := hdom
  have : Smooth (lineBase K) := inferInstance
  have : Flat u := u.flat_of_smooth_lqf (lineBase K) (lineBase K) (fun w => by
    change (prod.fst : source K ⟶ Sp K).rdim (u w) ≤ (prod.fst : source K ⟶ Sp K).rdim w
    rw [PSpace.rdim_fst, PSpace.rdim_fst])
  have : IsProjective (lineBase K) := inferInstance
  have huz : u z = z := by
    apply l.incl.isEmbedding.injective
    rw [← Scheme.Hom.comp_apply, hu, Scheme.Hom.comp_apply, hfix]
  have huf : (⇑u) ⁻¹' {u z} = {z} := by
    ext w
    constructor
    · intro hw
      apply mem_singleton_iff.mpr
      apply l.incl.isEmbedding.injective
      apply mem_singleton_iff.mp
      apply hsing.le
      change f (l.incl w) ∈ ({l.incl z} : Set _)
      rw [← Scheme.Hom.comp_apply, ← hu, Scheme.Hom.comp_apply, show u w = u z from hw, huz]
      rfl
    · intro hw
      rw [mem_singleton_iff.mp hw]
      rfl
  have hlen := singleton_length (lineBase K) u z (image_closed u hzc) huf
  rw [hdeg] at hlen
  have := (Line.source_smooth K).smooth
  have := (lineBase K).isRegularLocalRing z
  have := (lineBase K).isDomain_os z
  have hdim := (lineBase K).rdim_eq z
  rw [(Line.source_smooth K).rdim, height_zero_of_closed hzc, zero_add,
    Scheme.coheight_of_regular] at hdim
  have := dvr_of_embedding_dim ((source K).Os z) (Nat.cast_injective (R := ℕ∞) hdim.symm)
  let ψ := l.incl.mapOs z
  have hsur : Function.Surjective ψ := l.incl.stalkMap_surjective z
  have hsz : ψ (s (l.incl z)) = 0 := by
    change l.incl.mapOs z (s (l.incl z)) = 0
    rw [← Scheme.Hom.rawMap_apply, transverse_raw_zero l hs he]
    rfl
  have hmax : maximalIdeal ((source K).Os z) = Ideal.span {ψ (t (l.incl z))} := by
    rw [← map_maximalIdeal_of_surjective _ hsur,
      line_pair_germs l m hne hc (mem_range_self z) hmp hs ht he he',
      Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton,
      Set.image_singleton, hsz, Ideal.span_singleton_zero, bot_sup_eq]
  have hcomm : fixedStalk u huz (ψ (t (l.incl z))) = ψ (f.rawMap t (l.incl z)) := by
    change fixedStalk u huz (l.incl.rawMap t z) = l.incl.rawMap (f.rawMap t) z
    rw [transverse_fixed_raw]
    calc
      _ = (u ≫ l.incl).rawMap t z := by rw [Scheme.Hom.comp_rawMap]; rfl
      _ = (l.incl ≫ f).rawMap t z := by rw [hu]
      _ = _ := by rw [Scheme.Hom.comp_rawMap]; rfl
  have hI : fibreIdeal u z = Ideal.span {ψ (f.rawMap t (l.incl z))} := by
    rw [← fixedStalk_ideal u huz, hmax, Ideal.map_span, Set.image_singleton, hcomm]
  have hpow : fibreIdeal u z = maximalIdeal ((source K).Os z)^d := by
    have hh : Module.length ((source K).Os z) (((source K).Os z) ⧸ fibreIdeal u z) = (d : ℕ∞) := hlen
    apply le_antisymm
    · let e := IsDiscreteValuationRing.idealOrderIsoENat ((source K).Os z)
      by_contra hn
      have hle : maximalIdeal ((source K).Os z)^d ≤ fibreIdeal u z := power_of_length _ d hh.le
      have hlt : maximalIdeal ((source K).Os z)^d < fibreIdeal u z := lt_of_le_of_ne hle
        (fun h => hn h.ge)
      have h := Order.coheight_add_one_le hlt
      rw [IsDiscreteValuationRing.coheight_pow_maximalIdeal, ← Module.length_quotient, hh] at h
      have : d+1 ≤ d := by exact_mod_cast h
      omega
    · exact power_of_length _ d hh.le
  have has : Associated ((ψ (t (l.incl z)))^d) (ψ (f.rawMap t (l.incl z))) := by
    apply Ideal.span_singleton_eq_span_singleton.mp
    rw [← Ideal.span_singleton_pow, ← hmax, ← hpow, hI]
  obtain ⟨b,hb⟩ := has
  obtain ⟨a,ha⟩ := hsur (b : (source K).Os z)
  have hau : IsUnit a := IsUnit.of_map ψ a (ha ▸ b.isUnit)
  refine ⟨a,hau,?_⟩
  have hdiff : f.rawMap t (l.incl z) - a * (t (l.incl z))^d ∈ RingHom.ker ψ := by
    change ψ (_ - _) = 0
    rw [map_sub, map_mul, map_pow, ha, ← hb, mul_comm, sub_self]
  exact line_ker_le hf hp l hl hs he z hc hdiff

end DML.ProjectivePlane
