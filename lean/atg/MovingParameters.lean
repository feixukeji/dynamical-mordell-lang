import TransverseLinear
import MovingTransverse

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical DML.Extension
open scoped ENat

private theorem parameters_raw_zero {K : Type} [Field K] [IsAlgClosed K]
    (m : Line K) {t : (space K).Raw} (ht : (hyperplane K).Reg t)
    (he : ∀ z, ¬ IsUnit (t z) ↔ z ∈ m.carrier) : m.incl.rawMap t = 0 := by
  have := Line.integral_source K
  have hr := ht.pull m.incl
  have hg : (source K).atGen (m.incl.rawMap t) = 0 := by
    let _ := (source K).fieldGeneric
    have hn : ¬ IsUnit (m.incl.rawMap t (genericPoint (source K))) :=
      fun h => (he _).mpr (mem_range_self _) ((m.incl.isUnit_rawMap _ _).mp h)
    have hz : m.incl.rawMap t (genericPoint (source K)) = 0 :=
      not_ne_iff.mp (mt isUnit_iff_ne_zero.mpr hn)
    have hh := (hr (genericPoint (source K))).toFn
    rw [hz, map_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left
      ((m.incl.lineMap (hyperplane K)).coeff_ne_zero _)
  apply hr.eq_of_atGen_eq (LineBundle.reg_zero _)
  simpa using hg

private theorem moving_parameters_gen {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (l r : Line K) (hne : l.carrier ≠ r.carrier) (z : source K)
    (hc : IsClosed {l.incl z}) (hr : l.incl z ∈ r.carrier)
    {s t : (space K).Raw} (hs : (hyperplane K).Reg s) (ht : (hyperplane K).Reg t)
    (he : ∀ p, ¬ IsUnit (s p) ↔ p ∈ l.carrier)
    (he' : ∀ p, ¬ IsUnit (t p) ↔ p ∈ r.carrier) :
    maximalIdeal ((source K).Os z) = Ideal.span {l.incl.mapOs z (t (l.incl z))} := by
  have := l.closed_immersion
  have hsur : Function.Surjective (l.incl.mapOs z) := l.incl.stalkMap_surjective z
  have hz : l.incl.mapOs z (s (l.incl z)) = 0 := by
    rw [← Scheme.Hom.rawMap_apply]
    -- Restriction of a section to its line is zero.
    exact congrFun (parameters_raw_zero l hs he) z
  rw [← map_maximalIdeal_of_surjective _ hsur,
    line_pair_germs l r hne hc (mem_range_self _) hr hs ht he he',
    Ideal.map_sup, Ideal.map_span, Ideal.map_span, image_singleton, image_singleton,
    hz, Ideal.span_singleton_zero, bot_sup_eq]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
theorem moving_parameters {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) [IsFinite f] [IsDominant f] (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    {p : space K} (hs : Sole f p) (hn : ¬ FullAt f p)
    (l m r r' : Line K) (hl : (⇑f) ⁻¹' m.carrier = l.carrier)
    (hpl : p ∈ l.carrier) (hpr : p ∈ r.carrier) (hfr : f p ∈ r'.carrier)
    (hlr : l.carrier ≠ r.carrier) (hmr : m.carrier ≠ r'.carrier)
    {s t t' : (space K).Raw}
    (hs' : (hyperplane K).Reg s) (ht : (hyperplane K).Reg t)
    (ht' : (hyperplane K).Reg t')
    (es : ∀ z, ¬ IsUnit (s z) ↔ z ∈ l.carrier)
    (et : ∀ z, ¬ IsUnit (t z) ↔ z ∈ r.carrier)
    (et' : ∀ z, ¬ IsUnit (t' z) ↔ z ∈ r'.carrier) :
    ∃ a b : (space K).Os p, IsUnit a ∧ IsUnit b ∧
      f.rawMap t' p = a * (t p)^2 + s p * b := by
  classical
  have hc : IsClosed {p} := hs.1
  have hmc : f p ∈ m.carrier := hl.ge hpl
  obtain ⟨v,hv,ev⟩ := m.equation
  have hpow := moving_boundary_power hf (by decide : 1 < 2) hp l m hl hc hs' hv es ev
  obtain ⟨z,hz⟩ := hpl
  subst p
  have := Line.integral_source K
  have := l.closed_immersion
  have := m.closed_immersion
  have hzc : IsClosed {z} := IntegralFibers.reflects_closed l.incl z hc
  have hr : range (l.incl ≫ f) ⊆ m.carrier := pull_line_range hl
  obtain ⟨u,hfin,hdom,hu,hdeg⟩ := line_restriction_degree f hf hp l.incl m.incl
    l.over m.over l.pull m.pull hr
  have := hfin
  have := hdom
  have heval : m.incl (u z) = f (l.incl z) := by
    rw [← Scheme.Hom.comp_apply, hu, Scheme.Hom.comp_apply]
  have huf : (⇑u) ⁻¹' {u z} = {z} := by
    ext w
    constructor
    · intro hw
      apply mem_singleton_iff.mpr
      apply l.incl.isEmbedding.injective
      apply hs.eq
      have hh := congrArg (fun v : source K ⟶ space K => v w) hu
      have hh' := congrArg (fun v : source K ⟶ space K => v z) hu
      rw [Scheme.Hom.comp_apply, show u w = u z from hw] at hh
      exact hh.symm.trans hh'
    · intro hw
      rw [mem_singleton_iff.mp hw]
      rfl
  have : Smooth (lineBase K) := inferInstance
  have : Flat u := u.flat_of_smooth_lqf (lineBase K) (lineBase K) (fun x => by
    change (prod.fst : source K ⟶ Sp K).rdim (u x) ≤ (prod.fst : source K ⟶ Sp K).rdim x
    rw [PSpace.rdim_fst, PSpace.rdim_fst])
  have : IsProjective (lineBase K) := inferInstance
  have hlen := singleton_length (lineBase K) u z (image_closed u hzc) huf
  rw [hdeg] at hlen
  have := (lineBase K).isRegularLocalRing z
  have := (lineBase K).isDomain_os z
  have hdim := (lineBase K).rdim_eq z
  rw [(Line.source_smooth K).rdim, height_zero_of_closed hzc, zero_add,
    Scheme.coheight_of_regular] at hdim
  have := dvr_of_embedding_dim ((source K).Os z) (Nat.cast_injective (R := ℕ∞) hdim.symm)
  have hψ := moving_parameters_gen l r hlr z hc hpr hs' ht es et
  have hη := moving_parameters_gen m r' hmr (u z) (heval.symm ▸ image_closed f hc)
    (heval ▸ hfr) hv ht' ev et'
  let ψ := l.incl.mapOs z
  let η := m.incl.mapOs (u z)
  have hsur : Function.Surjective ψ := l.incl.stalkMap_surjective z
  have hcomm : u.mapOs z (η (t' (m.incl (u z)))) = ψ (f.rawMap t' (l.incl z)) := by
    have hh := congrArg (fun g => Scheme.Hom.rawMap g t') hu
    rw [Scheme.Hom.comp_rawMap u m.incl, Scheme.Hom.comp_rawMap l.incl f,
      RingHom.comp_apply, RingHom.comp_apply] at hh
    exact congrFun hh z
  have hI : fibreIdeal u z = Ideal.span {ψ (f.rawMap t' (l.incl z))} := by
    unfold fibreIdeal
    rw [hη, Ideal.map_span, Set.image_singleton, hcomm]
  have hpow' : fibreIdeal u z = maximalIdeal ((source K).Os z)^2 := by
    have hh : Module.length ((source K).Os z) (((source K).Os z) ⧸ fibreIdeal u z) = 2 := hlen
    apply le_antisymm
    · let e := IsDiscreteValuationRing.idealOrderIsoENat ((source K).Os z)
      by_contra hn
      have hle : maximalIdeal ((source K).Os z)^2 ≤ fibreIdeal u z := power_of_length _ 2 hh.le
      have hlt : maximalIdeal ((source K).Os z)^2 < fibreIdeal u z :=
        lt_of_le_of_ne hle (fun h => hn h.ge)
      have hh' := Order.coheight_add_one_le hlt
      rw [IsDiscreteValuationRing.coheight_pow_maximalIdeal, ← Module.length_quotient, hh] at hh'
      have : 2+1 ≤ 2 := by exact_mod_cast hh'
      omega
    · exact power_of_length _ 2 hh.le
  have has : Associated ((ψ (t (l.incl z)))^2) (ψ (f.rawMap t' (l.incl z))) := by
    apply Ideal.span_singleton_eq_span_singleton.mp
    rw [← Ideal.span_singleton_pow, ← hψ, ← hpow', hI]
  obtain ⟨w,hw⟩ := has
  obtain ⟨a,ha⟩ := hsur (w : (source K).Os z)
  have hau : IsUnit a := IsUnit.of_map ψ a (ha ▸ w.isUnit)
  have hdiff : f.rawMap t' (l.incl z) - a * (t (l.incl z))^2 ∈ RingHom.ker ψ := by
    change ψ (_ - _) = 0
    rw [map_sub, map_mul, map_pow, ha, ← hw, mul_comm, sub_self]
  have hid : (((𝟙 (space K) : space K ⟶ space K).lineMap
      (hyperplane K))).Isomorphic (hyperplane K ^ 1) := by
    rw [Scheme.Hom.id_lineMap, pow_one]
    exact LineBundle.Isomorphic.refl _
  have hli : (⇑(𝟙 (space K) : space K ⟶ space K)) ⁻¹' l.carrier = l.carrier := by simp
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp
    (line_ker_le (f := 𝟙 _) (by simp) hid l hli hs' es z hc hdiff)
  have heq : f.rawMap t' (l.incl z) = a * (t (l.incl z))^2 + s (l.incl z)*b := by
    rw [← hb, add_sub_cancel]
  have hbu : IsUnit b := by
    have := integral K
    have := (base K).isDomain_os (l.incl z)
    by_contra hnb
    apply hn
    apply (full_fibre_iff).mpr
    have hfst : f.rawMap v (l.incl z) ∈ maximalIdeal ((space K).Os (l.incl z))^2 := by
      have hh : Associated (f.rawMap v (l.incl z)) ((s (l.incl z))^2) := hpow
      have hh' : Ideal.span {f.rawMap v (l.incl z)} = Ideal.span {(s (l.incl z))^2} :=
        Ideal.span_singleton_eq_span_singleton.mpr hh
      apply (Ideal.span_singleton_le_iff_mem _).mp
      rw [hh']
      exact (Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.pow_mem_pow (mem_nonunits_iff.mpr ((es _).mpr (mem_range_self _))) _)
    have hsM : s (l.incl z) ∈ maximalIdeal ((space K).Os (l.incl z)) :=
      mem_nonunits_iff.mpr ((es _).mpr (mem_range_self _))
    have htM : t (l.incl z) ∈ maximalIdeal ((space K).Os (l.incl z)) :=
      mem_nonunits_iff.mpr ((et _).mpr hpr)
    have hsec : f.rawMap t' (l.incl z) ∈ maximalIdeal ((space K).Os (l.incl z))^2 := by
      rw [heq]
      apply Ideal.add_mem
      · exact (maximalIdeal _ ^ 2).mul_mem_left _ (Ideal.pow_mem_pow htM _)
      · rw [pow_two]
        exact Ideal.mul_mem_mul hsM (mem_nonunits_iff.mpr hnb)
    rw [fibreIdeal, line_pair_germs m r' hmr (image_closed f hc)
      (hl.ge (mem_range_self z)) hfr hv ht' ev et', Ideal.map_sup, Ideal.map_span,
      Ideal.map_span, image_singleton, image_singleton]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hfst)
      ((Ideal.span_singleton_le_iff_mem _).mpr hsec)
  exact ⟨a,b,hau,hbu,heq⟩

end DML.ProjectivePlane
