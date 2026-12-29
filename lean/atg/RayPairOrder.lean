import RayFactorisation

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
theorem ray_pair_order {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {p : space K} (hc : IsClosed {p}) {a b : (space K).Raw}
    (ha : RayAt p a) (hb : RayAt p b) (hne : ¬ Associated (a p) (b p)) :
    maximalIdeal ((space K).Os p) = Ideal.span {a p} ⊔ Ideal.span {b p} := by
  classical
  have := integral K
  have := (base K).isRegularLocalRing p
  have : IsDomain ((space K).Os p) := IsRegularLocalRing.isDomain _
  obtain ⟨l,hl,he⟩ := ha.2
  obtain ⟨m,hm,he'⟩ := hb.2
  have hlm : l.carrier ≠ m.carrier := by
    intro e
    have hpa := ray_prime hc ha
    have hpb := ray_prime hc hb
    have : (Ideal.span {a p}).IsPrime := (Ideal.span_singleton_prime hpa.ne_zero).mpr hpa
    obtain ⟨x,hpx,hI⟩ := prime_support (Ideal.span {a p})
    have hax : ¬ IsUnit (a x) := (section_mem_P hpx ha.1).mp
      (hI ▸ Ideal.mem_span_singleton_self _)
    have hbx : ¬ IsUnit (b x) := (he' x).mpr (e ▸ (he x).mp hax)
    have hd : a p ∣ b p := Ideal.mem_span_singleton.mp (hI.symm ▸
      ((section_mem_P hpx hb.1).mpr hbx))
    exact hne (hpa.irreducible.associated_of_dvd hpb.irreducible hd)
  exact line_pair_germs l m hlm hc hl hm ha.1 hb.1 he he'

end DML.ProjectivePlane
