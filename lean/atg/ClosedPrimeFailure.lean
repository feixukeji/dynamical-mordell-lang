import PlaneThreeCases

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set TopologicalSpace Order Filter Function
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical

private theorem singleton_visits {X : Type} (f : X → X) (z q : X) :
    Visits f z {q} := by
  by_contra bad
  have h := (Set.finite_singleton q).preimage (Visits.injective_of_not bad).injOn
  exact bad (PeriodicTail.of_eventually_not (Filter.eventually_atTop.mpr (by
    obtain ⟨a,ha⟩ := h.bddAbove
    exact ⟨a+1,fun n hn hm => (Nat.not_succ_le_self a) (hn.trans (ha hm))⟩)))

private theorem finite_visits {X : Type} (f : X → X) (z : X)
    (S : Set (Set X)) (hs : S.Finite) (h : ∀ t ∈ S, Visits f z t) :
    Visits f z (⋃₀ S) := by
  classical
  induction S, hs using Set.Finite.induction_on with
  | empty =>
    exact ⟨1, by omega, Filter.Eventually.of_forall (by simp)⟩
  | @insert t S ht hs ih =>
    have hu := (h t (mem_insert _ _)).union (ih (fun u hu => h u (mem_insert_of_mem _ hu)))
    simpa only [sUnion_insert, Visits, mem_union] using hu

theorem closed_prime_failure {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) (bad : ¬ SchemeDML f) :
    ∃ z x : space K, IsClosed {z} ∧ Order.height x = 1 ∧ ¬ Visits f z (closure {x}) := by
  classical
  have := IsProjective.isProper (base K)
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (base K)
  unfold SchemeDML at bad
  push Not at bad
  obtain ⟨y,Y,hY,hbad⟩ := bad
  obtain ⟨m,hz,hbz⟩ := DML.closed_tail (surface K).le f hY hbad
  let z := (⇑f)^[m] y
  obtain ⟨S,hs,hsc,hsr,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hY
  have pick : ∃ t ∈ S, ¬ Visits f z t := by
    by_contra! hh
    apply hbz
    rw [he]
    exact finite_visits _ _ _ hs hh
  obtain ⟨t,ht,hbt⟩ := pick
  let C : IrreducibleCloseds (space K) := ⟨t,hsr _ ht,hsc _ ht⟩
  obtain ⟨x,hx,hxc⟩ := C.isClosed.exists_closed_singleton C.isIrreducible.nonempty
  have hne : C ≠ (⟨univ,IrreducibleSpace.isIrreducible_univ _,isClosed_univ⟩ :
      IrreducibleCloseds (space K)) := by
    intro hh
    have ht' : t = univ := congrArg (fun c : IrreducibleCloseds (space K) => (c : Set (space K))) hh
    apply hbt
    rw [ht']
    exact ⟨1, by omega, Filter.Eventually.of_forall (by simp)⟩
  let g := C.isIrreducible.genericPoint
  have hg : closure {g} = t := C.isIrreducible.genericPoint_closure_eq.trans C.isClosed.closure_eq
  have hxg : x < g := by
    apply lt_iff_le_not_ge.mpr
    constructor
    · exact Scheme.le_iff_specializes.mpr
        (specializes_iff_closure_subset.mpr (hg ▸ closure_minimal (singleton_subset_iff.mpr hx) C.isClosed))
    · intro e
      have sub : t ⊆ {x} := hg ▸ ((specializes_iff_closure_subset.mp (Scheme.le_iff_specializes.mp e))) |>.trans_eq hxc.closure_eq
      have : t = {x} := le_antisymm sub (singleton_subset_iff.mpr hx)
      exact hbt (this.symm ▸ singleton_visits (⇑f) z x)
  have hgt : g < genericPoint (space K) := by
    have := integral K
    apply lt_iff_le_not_ge.mpr
    constructor
    · exact Scheme.le_iff_specializes.mpr (genericPoint_specializes g)
    · intro e
      have ht' : t = univ := eq_univ_of_forall (fun w => by
        have hw : w ≤ g := (Scheme.le_iff_specializes.mpr (genericPoint_specializes w)).trans e
        exact hg ▸ (specializes_iff_closure_subset.mp (Scheme.le_iff_specializes.mp hw)) (subset_closure (mem_singleton w)))
      exact hne (SetLike.ext' ht')
  have := integral K
  have hgen := DML.Ramification.generic_height (surface K)
  have hu : Order.height g ≤ 1 := by
    have hh := height_add_one_le hgt
    rw [hgen] at hh
    exact (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hh
  have hl : 1 ≤ Order.height g := by
    have hh := height_add_one_le hxg
    exact le_trans (by simp : (1 : ℕ∞) ≤ Order.height x + 1) hh
  exact ⟨z,g,hz,le_antisymm hu hl, by rw [hg]; exact hbt⟩

end DML.ProjectivePlane
