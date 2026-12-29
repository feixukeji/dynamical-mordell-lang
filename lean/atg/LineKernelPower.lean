import LinePowerForm

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification
open AlgebraicGeometry.Scheme.IdealSheafData

theorem line_kernel_power {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ}
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier) (z : source K) :
    ∃ a : (space K).Os (l.incl z), RingHom.ker (l.incl.mapOs z) = Ideal.span {a} ∧
      (Ideal.span {a})^d ≤ DML.Extension.fibreIdeal f (l.incl z) := by
  classical
  have := integral K
  have := Line.integral_source K
  have := l.closed_immersion
  let x := l.incl (genericPoint (source K))
  have hc : closure {x} = l.carrier := by
    have h := (genericPoint_spec (source K)).image l.incl.continuous
    rw [image_univ, l.incl.isClosedMap.isClosed_range.closure_eq] at h
    exact h
  have hx : Order.height x = 1 := by
    rw [show x = l.incl (genericPoint (source K)) from rfl,
      l.incl.height_of_isClosedImmersion]
    have h := Scheme.dim_eq_height (x := genericPoint (source K))
      (fun w => genericPoint_specializes w)
    exact WithBot.coe_eq_coe.mp (h.symm.trans (Line.source_dim K))
  have hs : (⇑f) ⁻¹' {x} = {x} := by
    have hfx : f x = x := by
      apply prime_eq_of_mem hx ((height_image (base K) f x).trans hx)
      rw [hc]
      exact hl.ge (hc.le (subset_closure (mem_singleton _)))
    ext w
    constructor
    · intro hw
      have hw' : f w = x := hw
      have hwh : Order.height w = 1 := (height_image (base K) f w).symm.trans (hw' ▸ hx)
      apply mem_singleton_iff.mpr
      apply prime_eq_of_mem hx hwh
      rw [hc, ← hl]
      change f w ∈ l.carrier
      rw [hw', ← hc]
      exact subset_closure (mem_singleton _)
    · intro hw
      rw [mem_singleton_iff.mp hw]
      exact hfx
  have hr : range l.incl = range (incl x) := by
    rw [locus_range, hc]
    rfl
  obtain ⟨u,hu,he⟩ := presentation_iso hr
  have := hu
  have sq : IsPullback u l.incl (incl x) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simpa using he⟩
  have hker : l.incl.ker = (incl x).ker := by
    have hh := Scheme.IdealSheafData.ker_of_closed_pullback sq.flip
    simpa using hh
  have hcut := cuts_cartier (prime_cartier (rank_two (base K) (surface K)) x hx)
  let a := primeEquation x (l.incl z)
  have ha : RingHom.ker (l.incl.mapOs z) = Ideal.span {a} := by
    rw [← l.incl.stalk_ker, hker, hcut.stalk]
  refine ⟨a,ha,?_⟩
  have ha' : Ideal.span {a} = (incl x).ker.stalk (l.incl z) := (hcut.stalk _).symm
  rw [ha', ← prime_pullback_ideal f hf hp hx hs (l.incl z)]
  apply Ideal.map_mono
  change (incl x).ker.stalk (f (l.incl z)) ≤ maximalIdeal _
  apply le_maximalIdeal
  apply (mem_support_iff_stalk_ne_top _).mp
  rw [(incl x).mem_support_ker, locus_range, hc]
  exact hl.ge ⟨z,rfl⟩

end DML.ProjectivePlane
