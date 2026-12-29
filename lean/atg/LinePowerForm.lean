import ConicExclusion

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial IsLocalRing Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification
attribute [local instance] integral

private theorem power_line_closure {K : Type} [Field K] (l : Line K) :
    closure {l.incl (genericPoint (source K))} = l.carrier := by
  have := Line.integral_source K
  have := l.closed_immersion
  have h := (genericPoint_spec (source K)).image l.incl.continuous
  rw [image_univ, l.incl.isClosedMap.isClosed_range.closure_eq] at h
  exact h

private theorem power_line_height {K : Type} [Field K] (l : Line K) :
    Order.height (l.incl (genericPoint (source K))) = 1 := by
  have := Line.integral_source K
  have := l.closed_immersion
  rw [l.incl.height_of_isClosedImmersion]
  have h := Scheme.dim_eq_height (x := genericPoint (source K))
    (fun w => genericPoint_specializes w)
  exact WithBot.coe_eq_coe.mp (h.symm.trans (Line.source_dim K))

theorem line_power_form {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier) (g : PlaneForms f d) :
    ∃ (a : Triple K) (c : K), a ≠ 0 ∧ c ≠ 0 ∧
      g.subst (linForm a) = C c * (linForm a)^d ∧ zeroSet (linForm a) = l.carrier := by
  classical
  let x := l.incl (genericPoint (source K))
  have hx : Order.height x = 1 := power_line_height l
  have hc : closure {x} = l.carrier := power_line_closure l
  have hs : (⇑f) ⁻¹' {x} = {x} := by
    have hfx : f x = x := by
      apply prime_eq_of_mem hx ((height_image (base K) f x).trans hx)
      rw [hc]
      have hxc : x ∈ l.carrier := hc.le (subset_closure (mem_singleton _))
      exact hl.ge hxc
    ext z
    constructor
    · intro hz
      have hz' : f z = x := hz
      have hzh : Order.height z = 1 := (height_image (base K) f z).symm.trans (hz' ▸ hx)
      apply mem_singleton_iff.mpr
      apply prime_eq_of_mem hx hzh
      rw [hc, ← hl]
      change f z ∈ l.carrier
      rw [hz', ← hc]
      exact subset_closure (mem_singleton _)
    · intro hz
      rw [mem_singleton_iff.mp hz]
      exact hfx
  obtain ⟨m,P,c,hm,hP,h,hcn,hcut,he⟩ := prime_power_identity hf (by omega) hp hx hs g
  obtain ⟨s,hreg,hsline⟩ := l.equation
  have := IsProjective.isProper (base K)
  have := QuasiCompact.compactSpace_of_compactSpace (base K)
  obtain ⟨p,_,hpc⟩ := isClosed_univ.exists_closed_singleton (univ_nonempty (α := space K))
  obtain ⟨u,hu⟩ := Axes.exists_centered p hpc
  obtain ⟨L,hL,hLs⟩ := section_form hu 1 s (by simpa using hreg)
  have hLset : zeroSet L = l.carrier := by
    ext z
    change (¬ IsUnit (PSpace.poly L z)) ↔ _
    rw [hLs]
    exact hsline z
  have hLn : L ≠ 0 := by
    intro heL
    have hx' : x ∈ zeroSet L := hLset.ge (hc.le (subset_closure (mem_singleton _)))
    have hz' : genericPoint (space K) ∈ zeroSet L := by rw [heL]; simp [zeroSet]
    have hg : genericPoint (space K) ∈ closure {x} := hc.ge (hLset.le hz')
    have heq : x = genericPoint (space K) :=
      ((specializes_iff_mem_closure.mpr hg).antisymm (genericPoint_specializes x)).eq
    have hh := generic_height (surface K)
    rw [← heq, hx] at hh
    exact (by decide : (1 : ℕ∞) ≠ 2) hh
  have hxL : ¬ IsUnit (PSpace.poly L x) := by
    change x ∈ zeroSet L
    rw [hLset, ← hc]
    exact subset_closure (mem_singleton _)
  obtain ⟨Q,hQ⟩ := prime_form_dvd hx hm hP h hcut hL hLn hxL
  have hmle : m ≤ 1 := by
    have hQn : Q ≠ 0 := right_ne_zero_of_mul (hQ.symm.trans_ne hLn)
    have hh := congrArg MvPolynomial.totalDegree hQ
    rw [hL.totalDegree hLn, MvPolynomial.totalDegree_mul_of_isDomain h.ne_zero hQn,
      hP.totalDegree h.ne_zero] at hh
    omega
  have hm1 : m = 1 := by omega
  subst m
  obtain ⟨a,rfl⟩ := exists_linear_row P hP
  have ha : a ≠ 0 := by
    intro ha
    apply h.ne_zero
    simp [linForm, ha]
  have hset : zeroSet (linForm a) = l.carrier := by
    ext z
    have hu' : IsUnit (PSpace.poly (linForm a) z) ↔ z ∉ closure {x} := by
      rw [← Ideal.span_singleton_eq_top, hcut,
        (cuts_cartier (prime_cartier (rank_two (base K) (surface K)) x hx)).stalk,
        Ideal.span_singleton_eq_top]
      exact prime_equation_unit (rank_two (base K) (surface K)) hx z
    change (¬ IsUnit (PSpace.poly (linForm a) z)) ↔ _
    rw [hu', not_not, hc]
  exact ⟨a,c,ha,hcn,he,hset⟩

end DML.ProjectivePlane
