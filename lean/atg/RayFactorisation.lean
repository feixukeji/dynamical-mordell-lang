import LinePairGerms
import PencilFrame
import RaySimple
import OAI.NumberTheory.Transcendence.Geo.Smooth.Regular

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification

def RayAt {K : Type} [Field K] (p : space K) (t : (space K).Raw) : Prop :=
  (hyperplane K).Reg t ∧ ∃ l : Line K, p ∈ l.carrier ∧
    ∀ z, ¬ IsUnit (t z) ↔ z ∈ l.carrier

theorem ray_prime {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {p : space K} (hc : IsClosed {p}) {t : (space K).Raw} (ht : RayAt p t) :
    Prime (t p) := by
  classical
  have := integral K
  have := (base K).isRegularLocalRing p
  obtain ⟨l,hl,he⟩ := ht.2
  obtain ⟨m,hm,hn⟩ := other_direction hc l hl
  have hns := section_not_square m l hn.symm hc hm hl ht.1 he
  have h0 : t p ≠ 0 := fun hh => hns (by rw [hh]; exact (maximalIdeal _ ^ 2).zero_mem)
  have hmi : t p ∈ maximalIdeal ((space K).Os p) :=
    mem_nonunits_iff.mpr ((he p).mpr hl)
  have : IsRegularLocalRing (((space K).Os p) ⧸ Ideal.span {t p}) :=
    IsRegularLocalRing.quotient_singleton hmi hns
  have : IsDomain (((space K).Os p) ⧸ Ideal.span {t p}) := IsRegularLocalRing.isDomain _
  exact (Ideal.span_singleton_prime h0).mp
    ((Ideal.Quotient.isDomain_iff_prime _).mp inferInstance)

theorem ray_prime_factor {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {p : space K} {f : space K ⟶ space K} [IsFinite f] [IsDominant f] {d : ℕ}
    (hc : IsClosed {p}) (h : Pencil f p d) {t : (space K).Raw} (ht : RayAt p t)
    {q : (space K).Os p} (hq : Prime q) (hd : q ∣ f.rawMap t p) :
    ∃ r : (space K).Raw, RayAt p r ∧ Associated q (r p) := by
  classical
  have := integral K
  have := (base K).isRegularLocalRing p
  have : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
  obtain ⟨x,hpx,hI⟩ := prime_support (Ideal.span {q})
  have hfx : f x ∈ ht.2.choose.carrier := by
    have hm : f.rawMap t p ∈ P x p hpx := by
      rw [← hI]
      exact Ideal.mem_span_singleton.mpr hd
    have hh := (section_mem_P hpx (ht.1.pull f)).mp hm
    exact (ht.2.choose_spec.2 _).mp (fun hu => hh ((f.isUnit_rawMap _ _).mpr hu))
  obtain ⟨l,hl,hlx⟩ := radial_preimage hc h ht.2.choose ht.2.choose_spec.1 x hfx
  obtain ⟨u⟩ := PencilFrame.exists_frame hc
  obtain ⟨α,β,hab,he⟩ := radial_line_equation hc u.a u.b u.vanish u.independent l hl
  have hdiv : q ∣ u.form α β p := by
    rw [← Ideal.mem_span_singleton, hI]
    exact (section_mem_P hpx (u.reg _ _)).mpr ((he x).mpr hlx)
  obtain ⟨v,hv⟩ := hdiv
  have hvu : IsUnit v := by
    by_contra hn
    apply u.simple hc hab
    rw [hv, pow_two]
    exact Ideal.mul_mem_mul (mem_nonunits_iff.mpr hq.not_isUnit) (mem_nonunits_iff.mpr hn)
  refine ⟨u.form α β,⟨u.reg _ _,l,hl,he⟩,?_⟩
  rw [hv]
  exact associated_mul_unit_right q v hvu

end DML.ProjectivePlane
