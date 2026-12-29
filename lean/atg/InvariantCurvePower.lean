module
public import PowerSupport
public import PencilDegreeMap

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
theorem invariantCurve_of_iterate {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) [IsDominant f] (n : ℕ) (hn : 0 < n)
    (h : InvariantCurve (DML.morphismIterate f n)) : InvariantCurve f := by
  classical
  have := integral K
  obtain ⟨Z,hZ,hZU,hZf,x,hx,hx1⟩ := h
  have hZn : (⇑f)^[n] ⁻¹' Z = Z := by
    ext y
    simpa only [Set.mem_preimage, DML.iterate_apply] using Set.ext_iff.mp hZf y
  let S : Set (space K) := ⋃ i : Fin n, (⇑f)^[i.val] ⁻¹' Z
  have hS (y : space K) : y ∈ S ↔ ∃ i : ℕ, i < n ∧ (⇑f)^[i] y ∈ Z := by
    simp only [S, Set.mem_iUnion, Set.mem_preimage]
    exact ⟨fun ⟨i,hi⟩ => ⟨i.val,i.isLt,hi⟩,
      fun ⟨i,hi,hy⟩ => ⟨⟨i,hi⟩,hy⟩⟩
  have hcS : IsClosed S :=
    isClosed_iUnion_of_finite fun i => hZ.preimage (f.continuous.iterate _)
  have hg : genericPoint (space K) ∉ Z := by
    intro hh
    apply hZU
    exact Set.eq_univ_of_forall fun y => (genericPoint_specializes y).mem_closed hZ hh
  have hη (i : ℕ) : (⇑f)^[i] (genericPoint (space K)) = genericPoint (space K) := by
    exact Function.iterate_fixed f.genericPoint_map i
  have hpS : S ≠ Set.univ := by
    intro hh
    obtain ⟨i,_,hi⟩ := (hS _).mp (hh.ge (Set.mem_univ (genericPoint (space K))))
    exact hg ((hη i) ▸ hi)
  have hiS : (⇑f) ⁻¹' S = S := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,hi,hy⟩ := (hS (f y)).mp hy
      rw [← Function.iterate_succ_apply] at hy
      by_cases hlt : i+1 < n
      · exact (hS y).mpr ⟨i+1,hlt,hy⟩
      · have he : i.succ = n := by omega
        rw [he] at hy
        have hy' : y ∈ Z := hZn.le hy
        exact (hS y).mpr ⟨0,hn,by simpa using hy'⟩
    · intro hy
      obtain ⟨i,hi,hy⟩ := (hS y).mp hy
      cases i with
      | zero =>
        have hy' : y ∈ Z := by simpa using hy
        have hyn : (⇑f)^[n] y ∈ Z := hZn.ge hy'
        apply (hS (f y)).mpr
        refine ⟨n-1,by omega,?_⟩
        rwa [← Function.iterate_succ_apply, show (n-1).succ=n by omega]
      | succ i =>
        exact (hS (f y)).mpr ⟨i,by omega,by simpa only [Function.iterate_succ_apply] using hy⟩
  exact ⟨S,hcS,hpS,hiS,x,(hS x).mpr ⟨0,hn,by simpa using hx⟩,hx1⟩

theorem invariantCurve_of_iterate_line {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) [IsDominant f] (n : ℕ) (hn : 0 < n)
    (l : Line K) (hl : (⇑(DML.morphismIterate f n)) ⁻¹' l.carrier = l.carrier) :
    InvariantCurve f := by
  apply invariantCurve_of_iterate f n hn
  have := Line.integral_source K
  have := l.closed_immersion
  let x := l.incl (genericPoint (source K))
  have hx : Order.height (genericPoint (source K)) = 1 := by
    have he := Scheme.dim_eq_height (x := genericPoint (source K))
      (fun z => genericPoint_specializes z)
    exact WithBot.coe_eq_coe.mp (he.symm.trans (Line.source_dim K))
  exact ⟨l.carrier,l.closed,l.proper,hl,x,⟨_,rfl⟩,
    (l.incl.height_of_isClosedImmersion _).trans hx⟩

end DML.ProjectivePlane
