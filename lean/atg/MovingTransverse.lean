import FullTransverse
import LinePairGerms
import RayCancellation

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical DML.Extension
open scoped ENat

private theorem moving_raw_zero {K : Type} [Field K] [IsAlgClosed K]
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

set_option backward.isDefEq.respectTransparency false in
private theorem moving_parameter {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (l r : Line K) (hne : l.carrier ≠ r.carrier) (z : source K)
    (hc : IsClosed {l.incl z}) (hr : l.incl z ∈ r.carrier)
    {s t : (space K).Raw} (hs : (hyperplane K).Reg s) (ht : (hyperplane K).Reg t)
    (he : ∀ p, ¬ IsUnit (s p) ↔ p ∈ l.carrier)
    (he' : ∀ p, ¬ IsUnit (t p) ↔ p ∈ r.carrier) :
    maximalIdeal ((source K).Os z) = Ideal.span {l.incl.mapOs z (t (l.incl z))} := by
  have := l.closed_immersion
  have hsur : Function.Surjective (l.incl.mapOs z) := l.incl.stalkMap_surjective z
  have hz : l.incl.mapOs z (s (l.incl z)) = 0 := by
    rw [← Scheme.Hom.rawMap_apply, moving_raw_zero l hs he]
    rfl
  rw [← map_maximalIdeal_of_surjective _ hsur,
    line_pair_germs l r hne hc (mem_range_self _) hr hs ht he he',
    Ideal.map_sup, Ideal.map_span, Ideal.map_span, image_singleton, image_singleton,
    hz, Ideal.span_singleton_zero, bot_sup_eq]

set_option backward.isDefEq.respectTransparency false in
theorem moving_transverse_mod_line {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ}
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l m r : Line K) (_hlm : (⇑f) ⁻¹' l.carrier = m.carrier)
    (hml : (⇑f) ⁻¹' m.carrier = l.carrier)
    (hlr : l.carrier ≠ r.carrier) (hmr : m.carrier ≠ r.carrier)
    {p : space K} (hc : IsClosed {p}) (hlp : p ∈ l.carrier)
    (hrp : p ∈ r.carrier) (hrfp : f p ∈ r.carrier)
    (hsing : (⇑f) ⁻¹' {f p} = {p})
    {s t : (space K).Raw} (hs : (hyperplane K).Reg s) (ht : (hyperplane K).Reg t)
    (he : ∀ z, ¬ IsUnit (s z) ↔ z ∈ l.carrier)
    (he' : ∀ z, ¬ IsUnit (t z) ↔ z ∈ r.carrier) :
    ∃ a : (space K).Os p, IsUnit a ∧
      f.rawMap t p - a * (t p)^d ∈ Ideal.span {s p} := by
  classical
  obtain ⟨z,hz⟩ := hlp
  subst p
  have := Line.integral_source K
  have := l.closed_immersion
  have := m.closed_immersion
  have hzc : IsClosed {z} := IntegralFibers.reflects_closed l.incl z hc
  have hr : range (l.incl ≫ f) ⊆ m.carrier := by
    rintro _ ⟨w,rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hml.ge (mem_range_self _)
  obtain ⟨u,hfin,hdom,hu,hdeg⟩ := line_restriction_degree f hf hp l.incl m.incl
    l.over m.over l.pull m.pull hr
  have := hfin
  have := hdom
  have : Smooth (lineBase K) := inferInstance
  have : Flat u := u.flat_of_smooth_lqf (lineBase K) (lineBase K) (fun x => by
    change (prod.fst : source K ⟶ Sp K).rdim (u x) ≤ (prod.fst : source K ⟶ Sp K).rdim x
    rw [PSpace.rdim_fst, PSpace.rdim_fst])
  have : IsProjective (lineBase K) := inferInstance
  have heval : m.incl (u z) = f (l.incl z) := by
    rw [← Scheme.Hom.comp_apply, hu, Scheme.Hom.comp_apply]
  have huf : (⇑u) ⁻¹' {u z} = {z} := by
    ext w
    constructor
    · intro hw
      apply mem_singleton_iff.mpr
      apply l.incl.isEmbedding.injective
      apply mem_singleton_iff.mp
      apply hsing.le
      change f (l.incl w) ∈ ({f (l.incl z)} : Set _)
      rw [← heval, ← show m.incl (u w) = f (l.incl w) from
        (Scheme.Hom.comp_apply _ _ _).symm.trans ((congrArg (fun g => g w) hu).trans
          (Scheme.Hom.comp_apply _ _ _)), show u w = u z from hw]
      rfl
    · intro hw
      rw [mem_singleton_iff.mp hw]
      rfl
  have hlen := singleton_length (lineBase K) u z (image_closed u hzc) huf
  rw [hdeg] at hlen
  have := (lineBase K).isRegularLocalRing z
  have := (lineBase K).isDomain_os z
  have hdim := (lineBase K).rdim_eq z
  rw [(Line.source_smooth K).rdim, height_zero_of_closed hzc, zero_add,
    Scheme.coheight_of_regular] at hdim
  have := dvr_of_embedding_dim ((source K).Os z) (Nat.cast_injective (R := ℕ∞) hdim.symm)
  have ψmax := moving_parameter l r hlr z hc hrp hs ht he he'
  obtain ⟨s',hs',he''⟩ := m.equation
  have ηmax := moving_parameter m r hmr (u z) (heval.symm ▸ image_closed f hc)
    (heval ▸ hrfp) hs' ht he'' he'
  let ψ := l.incl.mapOs z
  let η := m.incl.mapOs (u z)
  have hsur : Function.Surjective ψ := l.incl.stalkMap_surjective z
  have hcomm : u.mapOs z (η (t (m.incl (u z)))) = ψ (f.rawMap t (l.incl z)) := by
    have hh := congrArg (fun g => Scheme.Hom.rawMap g t) hu
    rw [Scheme.Hom.comp_rawMap u m.incl, Scheme.Hom.comp_rawMap l.incl f,
      RingHom.comp_apply, RingHom.comp_apply] at hh
    exact congrFun hh z
  have hI : fibreIdeal u z = Ideal.span {ψ (f.rawMap t (l.incl z))} := by
    unfold fibreIdeal
    rw [ηmax, Ideal.map_span, Set.image_singleton, hcomm]
  have hpow' : fibreIdeal u z = maximalIdeal ((source K).Os z)^d := by
    have hh : Module.length ((source K).Os z) (((source K).Os z) ⧸ fibreIdeal u z) = (d : ℕ∞) :=
      hlen
    apply le_antisymm
    · let e := IsDiscreteValuationRing.idealOrderIsoENat ((source K).Os z)
      by_contra hn
      have hle : maximalIdeal ((source K).Os z)^d ≤ fibreIdeal u z := power_of_length _ d hh.le
      have hlt : maximalIdeal ((source K).Os z)^d < fibreIdeal u z :=
        lt_of_le_of_ne hle (fun h => hn h.ge)
      have h' := Order.coheight_add_one_le hlt
      rw [IsDiscreteValuationRing.coheight_pow_maximalIdeal, ← Module.length_quotient, hh] at h'
      have : d+1 ≤ d := by exact_mod_cast h'
      omega
    · exact power_of_length _ d hh.le
  have has : Associated ((ψ (t (l.incl z)))^d) (ψ (f.rawMap t (l.incl z))) := by
    apply Ideal.span_singleton_eq_span_singleton.mp
    rw [← Ideal.span_singleton_pow, ← ψmax, ← hpow', hI]
  obtain ⟨b,hb⟩ := has
  obtain ⟨a,ha⟩ := hsur (b : (source K).Os z)
  have hau : IsUnit a := IsUnit.of_map ψ a (ha ▸ b.isUnit)
  refine ⟨a,hau,?_⟩
  have hdiff : f.rawMap t (l.incl z) - a * (t (l.incl z))^d ∈ RingHom.ker ψ := by
    change ψ (_ - _) = 0
    rw [map_sub, map_mul, map_pow, ha, ← hb, mul_comm, sub_self]
  have hid : (((𝟙 (space K) : space K ⟶ space K).lineMap
      (hyperplane K))).Isomorphic (hyperplane K ^ 1) := by
    rw [Scheme.Hom.id_lineMap, pow_one]
    exact LineBundle.Isomorphic.refl _
  have hli : (⇑(𝟙 (space K) : space K ⟶ space K)) ⁻¹' l.carrier = l.carrier := by simp
  exact line_ker_le (f := 𝟙 (space K)) (by simp) hid l hli hs he z hc hdiff

end DML.ProjectivePlane
