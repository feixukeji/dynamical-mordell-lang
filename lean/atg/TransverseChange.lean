import ResidueCycle
import RayPairOrder

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification

private theorem same_ray_associated {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {p : space K} (hc : IsClosed {p}) {l : Line K}
    {s t : (space K).Raw} (hs : (hyperplane K).Reg s) (ht : (hyperplane K).Reg t)
    (hsl : ∀ z, ¬ IsUnit (s z) ↔ z ∈ l.carrier)
    (htl : ∀ z, ¬ IsUnit (t z) ↔ z ∈ l.carrier) (hl : p ∈ l.carrier) :
    Associated (s p) (t p) := by
  have hsp := ray_prime hc (show RayAt p s from ⟨hs,l,hl,hsl⟩)
  have htp := ray_prime hc (show RayAt p t from ⟨ht,l,hl,htl⟩)
  have : (Ideal.span {s p}).IsPrime := (Ideal.span_singleton_prime hsp.ne_zero).mpr hsp
  obtain ⟨x,hpx,hI⟩ := prime_support (Ideal.span {s p})
  have hx : ¬ IsUnit (s x) := (section_mem_P hpx hs).mp
    (hI ▸ Ideal.mem_span_singleton_self _)
  have ht' := (section_mem_P hpx ht).mpr ((htl x).mpr ((hsl x).mp hx))
  have hd : s p ∣ t p := Ideal.mem_span_singleton.mp (hI.symm ▸ ht')
  have := integral K
  have := (base K).isRegularLocalRing p
  have : IsDomain ((space K).Os p) := IsRegularLocalRing.isDomain _
  exact hsp.irreducible.associated_of_dvd htp.irreducible hd

private theorem zero_on_ray {K : Type} [Field K] [IsAlgClosed K]
    (l : Line K) {s : (space K).Raw} (hs : (hyperplane K).Reg s)
    (hsl : ∀ z, ¬ IsUnit (s z) ↔ z ∈ l.carrier) : l.incl.rawMap s = 0 := by
  have := Line.integral_source K
  have ht := hs.pull l.incl
  have hg : (source K).atGen (l.incl.rawMap s) = 0 := by
    let _ := (source K).fieldGeneric
    have hn : ¬ IsUnit (l.incl.rawMap s (genericPoint (source K))) :=
      fun h => (hsl _).mpr (mem_range_self _) ((l.incl.isUnit_rawMap _ _).mp h)
    have hz : l.incl.rawMap s (genericPoint (source K)) = 0 :=
      not_ne_iff.mp (mt isUnit_iff_ne_zero.mpr hn)
    have hh := (ht (genericPoint (source K))).toFn
    rw [hz, map_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left
      ((l.incl.lineMap (hyperplane K)).coeff_ne_zero _)
  apply ht.eq_of_atGen_eq (LineBundle.reg_zero _)
  simpa using hg

set_option backward.isDefEq.respectTransparency false in
theorem transverse_change {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {p : space K} (hc : IsClosed {p}) (l m m' : Line K)
    (hlm : l.carrier ≠ m.carrier) (hlm' : l.carrier ≠ m'.carrier)
    (hpl : p ∈ l.carrier) (hpm : p ∈ m.carrier) (hpm' : p ∈ m'.carrier)
    {s s' t t' : (space K).Raw}
    (hs : (hyperplane K).Reg s) (hs' : (hyperplane K).Reg s')
    (ht : (hyperplane K).Reg t) (ht' : (hyperplane K).Reg t')
    (es : ∀ z, ¬ IsUnit (s z) ↔ z ∈ l.carrier)
    (es' : ∀ z, ¬ IsUnit (s' z) ↔ z ∈ l.carrier)
    (et : ∀ z, ¬ IsUnit (t z) ↔ z ∈ m.carrier)
    (et' : ∀ z, ¬ IsUnit (t' z) ↔ z ∈ m'.carrier) :
    Prime (s p) ∧ ¬ s p ∣ t p ∧
      ∃ L A B : (space K).Os p, IsUnit L ∧ IsUnit A ∧
        s' p = L * s p ∧ t' p = A*t p + B*s p := by
  classical
  have hsp := ray_prime hc (show RayAt p s from ⟨hs,l,hpl,es⟩)
  have htp := ray_prime hc (show RayAt p t from ⟨ht,m,hpm,et⟩)
  have := integral K
  have := (base K).isRegularLocalRing p
  have : IsDomain ((space K).Os p) := IsRegularLocalRing.isDomain _
  obtain ⟨u,hu⟩ := same_ray_associated hc hs hs' es es' hpl
  have hM := line_pair_germs l m hlm hc hpl hpm hs ht es et
  have htp' : t' p ∈ maximalIdeal ((space K).Os p) := mem_nonunits_iff.mpr ((et' p).mpr hpm')
  rw [hM] at htp'
  obtain ⟨v,hv,w,hw,he⟩ := Submodule.mem_sup.mp htp'
  obtain ⟨B,hB⟩ := Ideal.mem_span_singleton.mp hv
  obtain ⟨A,hA⟩ := Ideal.mem_span_singleton.mp hw
  have heq : t' p = A*t p + B*s p := by rw [← he, hB, hA]; ring
  have hnd : ¬ s p ∣ t p := by
    intro hd
    obtain ⟨z,hz⟩ := hpl
    subst p
    have hh := line_section_not_square l m hlm hc (mem_range_self z) hpm rfl ht et
    apply hh
    obtain ⟨w,hw⟩ := hd
    rw [Scheme.Hom.rawMap_apply, hw, map_mul]
    have hs0 : l.incl.mapOs z (s (l.incl z)) = 0 := congrFun (zero_on_ray l hs es) z
    rw [hs0, zero_mul]
    exact (maximalIdeal _ ^ 2).zero_mem
  have hAu : IsUnit A := by
    by_contra hAu
    obtain ⟨z,hz⟩ := hpl
    have hzero := zero_on_ray l hs es
    have hh := line_section_not_square l m' hlm' hc ⟨z,hz⟩ hpm' hz ht' et'
    apply hh
    subst p
    have hmemA : l.incl.mapOs z A ∈ maximalIdeal ((source K).Os z) := by
      apply mem_nonunits_iff.mpr
      intro hu
      exact hAu (IsUnit.of_map _ _ hu)
    have hmemt : l.incl.mapOs z (t (l.incl z)) ∈ maximalIdeal ((source K).Os z) :=
      map_maximalIdeal_le _ (Ideal.mem_map_of_mem _ (mem_nonunits_iff.mpr
        ((et _).mpr hpm)))
    rw [Scheme.Hom.rawMap_apply, heq, map_add, map_mul, map_mul]
    have hsz : l.incl.mapOs z (s (l.incl z)) = 0 := congrFun hzero z
    rw [hsz, mul_zero, add_zero, pow_two]
    exact Ideal.mul_mem_mul hmemA hmemt
  refine ⟨hsp,hnd,↑u,A,B, u.isUnit, hAu, ?_,heq⟩
  rw [← hu, mul_comm]

end DML.ProjectivePlane
