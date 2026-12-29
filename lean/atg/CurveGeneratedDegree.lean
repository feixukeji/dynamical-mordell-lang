import RelativePicard
import PointDegree
import ProductPrimeOrbit

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open ModSh
open scoped nonZeroDivisors

variable {K : Type} [Field K] [IsAlgClosed K]
    {C : Scheme.{0}} [AlgebraicGeometry.IsIntegral C]
    (π : C ⟶ Sp K) [IsProjective π] (w : SmoothN π 1)

set_option backward.isDefEq.respectTransparency false in
omit [IsAlgClosed K] in
theorem hd_le_of_point_vanishing {L P : C.Line} {s : C.Raw} (hs : P.Reg s) (hn : s ≠ 0)
    {x : C} (hu : ∀ y, y ≠ x → IsUnit (s y))
    (hcut : Ideal.span {s x} = maximalIdeal (C.Os x))
    (hvan : ∀ t : C.Raw, L.Reg t → ¬ IsUnit (t x)) :
    hd π L ≤ hd π (L/P) := by
  have hreg : ((L/P)⁻¹ * L).Reg s := by rw [inv_div,div_mul_cancel]; exact hs
  let f : (L/P).toMod.Hom L.toMod := homOfLine s (fun x _ => hreg x)
  let g : S π (L/P).toMod →ₗ[K] S π L.toMod :=
    { toFun := f.sections
      map_add' := map_add _
      map_smul' c t := f.sections.map_smul (π.spSections c) t }
  have hg : Function.Surjective g := by
    intro a
    change L.toMod.Sections at a
    let t : C.Raw := fun y => a.app y ()
    have ht : L.Reg t := L.reg_sections a
    have hdiv (y : C) : ∃ b : C.Os y, t y = s y * b := by
      by_cases h : y = x
      · subst y
        exact Ideal.mem_span_singleton.mp (hcut.symm ▸ mem_nonunits_iff.mpr (hvan t ht))
      · exact (hu y h).dvd
    choose b hb using hdiv
    have hmul : s * b = t := funext fun y => (hb y).symm
    have hnon (y : C) : s y ∈ (C.Os y)⁰ :=
      mem_nonZeroDivisors_iff_ne_zero.mpr ((reg_ne_zero_iff hs y).mp hn)
    have hbreg : (L/P).Reg b := by
      apply hs.div hnon
      rw [hmul,mul_comm,div_mul_cancel]
      exact ht
    refine ⟨(L/P).sectionOfReg b hbreg,?_⟩
    change f.sections ((L/P).sectionOfReg b hbreg) = a
    ext y
    change (f.sections ((L/P).sectionOfReg b hbreg)).app y () = a.app y ()
    rw [show (f.sections ((L/P).sectionOfReg b hbreg)).app y () = f y (b y) from rfl,
      homOfLine_apply]
    rw [smul_eq_mul,mul_comm]
    exact (hb y).symm
  have := finite_S π L.fp
  have := finite_S π (L/P).fp
  change (Module.finrank K (S π L.toMod) : ℤ) ≤ Module.finrank K (S π (L/P).toMod)
  exact_mod_cast LinearMap.finrank_le_finrank_of_surjective hg

include w

set_option backward.isDefEq.respectTransparency false in
theorem large_degree_generated [CharZero K] :
    ∃ b : ℤ, ∀ L : C.Line, b < degree L → L.GloballyGenerated := by
  obtain ⟨b,c,hb⟩ := section_difference π (dim_curve w)
  obtain ⟨d,hd⟩ := DML.Marked.large_effective π (dim_curve w)
  refine ⟨max (b+1) d,fun L hL y => ?_⟩
  by_cases h : y = genericPoint C
  · subst y
    obtain ⟨t,ht,z,hz⟩ := hd L ((le_max_right _ _).trans_lt hL)
    have hn : t ≠ 0 := fun e => hz.ne_zero (congrFun e _)
    exact ⟨t,ht,gen_unit_of_ne ht hn⟩
  · have hcl : IsClosed {y} := DML.Product.curve_closed_of_ne_generic π w h
    obtain ⟨P,s,hs,hn,hdeg,hu,hcut⟩ := degree_one_at w hcl
    by_contra! hc
    have he := hd_le_of_point_vanishing π hs (fun e => hn (by rw [e]; exact map_zero _)) hu hcut hc
    have hL' : b < degree (L/P) := by rw [degree_div π (dim_curve w),hdeg]; omega
    have hL'' : b < degree L := (show b ≤ max (b+1) d by omega).trans_lt hL
    rw [hb L hL'',hb (L/P) hL',degree_div π (dim_curve w),hdeg] at he
    omega

theorem positive_curve_line_ample [CharZero K] {L : C.Line} (hL : 0 < degree L) : L.IsAmple := by
  have := IsProjective.isProper π
  obtain ⟨A,ha⟩ := IsProjective.exists_isAmple π
  obtain ⟨b,hb⟩ := large_degree_generated π w
  let n := (b + degree A).natAbs + 1
  have hgg : (L^n / A).GloballyGenerated := by
    apply hb
    rw [degree_div π (dim_curve w),DML.Numeric.power_degree π (dim_curve w)]
    have hn : b + degree A < (n:ℤ) := by unfold n; omega
    exact (lt_sub_iff_add_lt.mpr (hn.trans_le (le_mul_of_one_le_right
      (Int.natCast_nonneg _) (by omega))))
  have he := ha.mul_globallyGenerated hgg
  rw [mul_comm,div_mul_cancel] at he
  exact (isAmple_pow_iff (by unfold n; omega : 0 < n)).mp he

end DML.Ramification
