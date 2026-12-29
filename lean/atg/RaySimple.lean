module

public import RadialFactors

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

set_option backward.isDefEq.respectTransparency false in
private theorem ray_simple_aux {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {p : space K} {f : space K ⟶ space K} [IsFinite f] [IsDominant f] {d : ℕ}
    (hc : IsClosed {p}) (h : Pencil f p d) (hfix : f p = p)
    (u : PencilFrame p) {α β : K} (hn : α ≠ 0 ∨ β ≠ 0)
    (l : Line K) {z : source K} (hz : l.incl z = p)
    (s : (space K).Os p) (hs : s = germ f p hfix (u.form α β p))
    (hns : l.incl.mapOs' z p hz s ≠ 0) {q : (space K).Os p}
    (hq : Prime q) (hdiv : q ∣ s) :
    l.incl.mapOs' z p hz q ∉ maximalIdeal ((source K).Os z)^2 := by
  classical
  have := integral K
  have := (base K).isRegularLocalRing p
  have := l.closed_immersion
  have : IsDomain ((source K).Os z) := by
    have := Line.integral_source K
    infer_instance
  have : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
  obtain ⟨x,hpx,hI⟩ := prime_support (Ideal.span {q})
  have hsP : germ f p hfix (u.form α β p) ∈ P x p hpx := by
    rw [← hI, ← hs]
    exact Ideal.mem_span_singleton.mpr hdiv
  obtain ⟨m,hm,hxm⟩ := u.pull_direction hc h hfix hn hpx hsP
  obtain ⟨a,b,hab,he⟩ := radial_line_equation hc u.a u.b u.vanish u.independent m hm
  let t := u.form a b
  have ht : t p ∉ maximalIdeal ((space K).Os p)^2 := u.simple hc hab
  have htq : q ∣ t p := by
    rw [← Ideal.mem_span_singleton, hI]
    exact (section_mem_P hpx (u.reg a b)).mpr ((he x).mpr hxm)
  obtain ⟨v,hv⟩ := htq
  have hvu : IsUnit v := by
    by_contra hv'
    apply ht
    rw [hv, pow_two]
    exact Ideal.mul_mem_mul (mem_nonunits_iff.mpr hq.not_isUnit) (mem_nonunits_iff.mpr hv')
  have hne : l.carrier ≠ m.carrier := by
    intro hlm
    have ht0 : l.incl.rawMap t = 0 := by
      have := Line.integral_source K
      by_contra ht0
      have ht' := (u.reg a b).pull l.incl
      let η := genericPoint (source K)
      have hval : l.incl.rawMap t η ≠ 0 := (reg_ne_zero_iff ht' η).mp ht0
      have hfield : IsField ((source K).Os η) := Scheme.isField_os_of_isMax
        (show IsMax η from fun w _ => genericPoint_specializes w)
      have hu : ¬ IsUnit (l.incl.rawMap t η) := by
        intro hu
        have hm' : l.incl η ∈ m.carrier := hlm.le ⟨η,rfl⟩
        exact (he _).mpr hm' ((l.incl.isUnit_rawMap t η).mp hu)
      exact hu (isUnit_iff_exists_inv.mpr (hfield.mul_inv_cancel hval))
    have ht' : l.incl.mapOs' z p hz (t p) = 0 := by
      rw [linePsi_rawMap]
      exact congrFun ht0 z
    have hq' : l.incl.mapOs' z p hz q = 0 := by
      rw [hv, map_mul] at ht'
      exact (hvu.map _).mul_left_eq_zero.mp ht'
    apply hns
    obtain ⟨w,hw⟩ := hdiv
    rw [hw,map_mul,hq',zero_mul]
  have hpl : p ∈ l.carrier := ⟨z,hz⟩
  have hljet := line_section_not_square l m hne hc hpl hm hz (u.reg a b) he
  intro hbad
  apply hljet
  rw [← linePsi_rawMap l z p hz (u.form a b)]
  change l.incl.mapOs' z p hz (t p) ∈ maximalIdeal ((source K).Os z)^2
  rw [hv, map_mul]
  exact Ideal.mul_mem_right _ _ hbad

theorem ray_simple {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {p : space K} {f : space K ⟶ space K} [IsFinite f] [IsDominant f] {d : ℕ}
    (hc : IsClosed {p}) (h : Pencil f p d) (hfix : f p = p)
    (u : PencilFrame p) {α β : K} (hn : α ≠ 0 ∨ β ≠ 0)
    (l : Line K) {z : source K} (hz : l.incl z = p)
    (hns : l.incl.mapOs' z p hz (germ f p hfix (u.form α β p)) ≠ 0) :
    ∀ q : (space K).Os p, Prime q → q ∣ germ f p hfix (u.form α β p) →
      l.incl.mapOs' z p hz q ∉ maximalIdeal ((source K).Os z)^2 := by
  intro q hq hd
  exact ray_simple_aux hc h hfix u hn l hz _ rfl hns hq hd

end DML.ProjectivePlane
