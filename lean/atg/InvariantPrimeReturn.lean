import PlaneChartObstruction

/-! The invariant-curve case in Theorem 1.5 reduces to one prime
curve with singleton generic fibre under a positive iterate. The
original closed set may have lower-dimensional components. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set DML.Ramification
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) [IsFinite f] [IsDominant f]

omit [IsAlgClosed K] [CharZero K] in
theorem prime_return_of_invariant (h : InvariantCurve f) :
    ∃ (x : space K) (n : ℕ), Order.height x = 1 ∧ 0 < n ∧
      (⇑(morphismIterate f n)) ⁻¹' {x} = {x} := by
  obtain ⟨Z,hZ,hne,hi,x,hx,h1⟩ := h
  have := LocallyOfFiniteType.isLocallyNoetherian (base K)
  have := IsProjective.isProper (base K)
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (base K)
  have hg : genericPoint (space K) ∉ Z := fun h => hne (Set.eq_univ_of_forall fun z =>
    (genericPoint_specializes z).mem_closed hZ h)
  have hfin := finite_primes_in (base K) (surface K) hZ hg
  have he (z) : f z ∈ Z ↔ z ∈ Z := Set.ext_iff.mp hi z
  obtain ⟨n,hn,hfix,hu⟩ := finite_invariant_cycle _ f.surjective hfin
    (fun z => and_congr (he z) (by rw [height_image (base K) f])) (x := x) ⟨hx,h1⟩
  refine ⟨x,n,h1,hn,?_⟩
  ext y
  rw [mem_preimage,mem_singleton_iff,mem_singleton_iff,iterate_apply]
  exact ⟨hu y,fun h => h ▸ hfix⟩

omit [IsDominant f] [IsAlgClosed K] [CharZero K] in
theorem closure_singleton_fibre {x : space K} (h : (⇑f) ⁻¹' {x} = {x}) :
    (⇑f) ⁻¹' closure {x} = closure {x} := by
  have hdim := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun z => by rw [hdim.rdim,hdim.rdim])
  have hf : f x = x := h.ge (mem_singleton _)
  ext y
  rw [mem_preimage,← specializes_iff_mem_closure,← specializes_iff_mem_closure]
  constructor
  · intro hy
    obtain ⟨z,hz,he⟩ := Flat.generalizingMap f hy
    have e : z = x := h.le he
    exact e ▸ hz
  · intro hy
    simpa only [hf] using hy.map f.continuous

theorem invariant_iff_prime_return : InvariantCurve f ↔
    ∃ (x : space K) (n : ℕ), Order.height x = 1 ∧ 0 < n ∧
      (⇑(morphismIterate f n)) ⁻¹' {x} = {x} := by
  refine ⟨prime_return_of_invariant f,?_⟩
  rintro ⟨x,n,hx,hn,hs⟩
  have hdim := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun z => by rw [hdim.rdim,hdim.rdim])
  have := (finite_flat_iterate f n).1
  apply invariantCurve_of_iterate f n hn
  refine ⟨closure {x},isClosed_closure,?_,closure_singleton_fibre _ hs,x,
    subset_closure (mem_singleton x),hx⟩
  intro he
  have h : x ⤳ genericPoint (space K) :=
    specializes_iff_mem_closure.mpr (he.ge (mem_univ _))
  have e := h.antisymm (genericPoint_specializes x)
  rw [e.eq,generic_height (surface K)] at hx
  exact (by decide : (2:ℕ∞) ≠ 1) hx

end DML.ProjectivePlane
