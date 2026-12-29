import TriangleCover
import OrbitThree
import TriangleOrder

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set Function Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification

private theorem invariant_of_swapped_line {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} {p : space K} (hc : IsClosed {p}) (hne : p ≠ f p)
    (h2 : f (f p) = p) (l : Line K) (hl : SingleLine f l)
    (hp : p ∈ l.carrier) (hq : f p ∈ l.carrier) : InvariantCurve f := by
  obtain ⟨m,hm⟩ := hl
  have hmp : p ∈ m.carrier := h2 ▸ (show f (f p) ∈ m.carrier from hm.ge hq)
  have hmq : f p ∈ m.carrier := hm.ge hp
  have he := Line.pair_unique l m hc hne hp hq hmp hmq
  have hi : (⇑f) ⁻¹' l.carrier = l.carrier := by rwa [← he] at hm
  have := Line.integral_source K
  have := l.closed_immersion
  have hgen : Order.height (genericPoint (source K)) = 1 := by
    have h := Scheme.dim_eq_height (x := genericPoint (source K))
      (fun w => genericPoint_specializes w)
    exact WithBot.coe_eq_coe.mp (h.symm.trans (Line.source_dim K))
  exact ⟨l.carrier,l.closed,l.proper,hi,
    l.incl (genericPoint (source K)),mem_range_self _,
    (l.incl.height_of_isClosedImmersion _).trans hgen⟩

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem orbit_pair_geometry {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    (hnc : ¬ InvariantCurve f) {p : space K} (hp0 : p ∈ maximalCycles f 2)
    (hn : ¬ FullAt f p) (hfp : f p ≠ p) :
    f (f p) = p ∧ ¬ FullAt f (f p) ∧
      ∃ l m : Line K, SingleLine f l ∧ p ∈ l.carrier ∧ SingleLine f m ∧
        f p ∈ m.carrier ∧ l.carrier ≠ m.carrier := by
  classical
  have := integral K
  have hdim := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K)
    (fun z => by rw [hdim.rdim,hdim.rdim])
  have : IsProjective (base K) := inferInstance
  have hr := polarized_rank (base K) (surface K) f hf (ample K) (by decide : 1 < (2:ℕ)) hp
  let E := exceptionalPoints f
  have hmap : (⇑f) '' E ⊆ E := by
    rintro _ ⟨x,hx,rfl⟩
    simpa using (exceptional_stable f hx 1)
  have hinj : Set.InjOn (⇑f) E := by
    intro x hx y hy hxy
    exact unique_before f (hmap ⟨x,hx,rfl⟩) rfl hxy.symm
  have he0 : p ∈ E := maximal_subset f 2 hp0
  have he1 : f p ∈ E := hmap ⟨p,he0,rfl⟩
  have sp := sole_of_exceptional he0
  obtain ⟨l,hl,hpl⟩ := single_line_exists hf hp he0 hn
  have hout : ∃ q ∈ E, q ∉ l.carrier := by
    by_contra! hall
    have hq : f (f p) ∈ E := hmap ⟨f p,he1,rfl⟩
    have htri := line_three_fibres hf (by decide : 1 < (2:ℕ)) hp
      l hl.choose (by
        rintro _ ⟨z,hz,rfl⟩
        exact hl.choose_spec.ge hz)
      sp.1 he1.1 hq.1 hpl (hall _ he1) (hall _ hq)
      sp.2 (sole_of_exceptional he1).2 (sole_of_exceptional hq).2
    have he : f (f p) = p := by
      rcases htri with h | h | h
      · exact (hfp h.symm).elim
      · exact h.symm
      · have h' := hinj he0 he1 h
        exact (hfp h'.symm).elim
    exact hnc (invariant_of_swapped_line sp.1 hfp.symm he l hl hpl (hall _ he1))
  obtain ⟨q,hq,hql⟩ := hout
  have sq := sole_of_exceptional hq
  have hnq : ¬ FullAt f q := by
    intro h
    have hqp : q ≠ p := fun e => hql (e ▸ hpl)
    obtain ⟨n,hqn,hpn⟩ := Line.through sq.1 sp.1 hqp
    have hsn := h.join hp sq sp hqp hqn hpn
    have he := single_line_unique hf hp sp hn n l hpn hpl hsn hl
    exact hql (he.le hqn)
  obtain ⟨m,hm,hqm⟩ := single_line_exists hf hp hq hnq
  have hlm : l.carrier ≠ m.carrier := fun e => hql (e.symm ▸ hqm)
  obtain ⟨w,⟨hw,hwl,hwm⟩,_⟩ := lines_intersect l m hlm
  have fw := single_cross_full hf hp hl hm hlm hw hwl hwm
  have hpw : p ≠ w := fun e => hn (e.symm ▸ fw)
  have hqw : q ≠ w := fun e => hnq (e.symm ▸ fw)
  have hpq : p ≠ q := fun e => hql (e ▸ hpl)
  have hsub := triangle_cover hf hp l m hl hm hlm he0 hq hn hnq hpl hqm hw hwl hwm
  rcases orbit_three (⇑f) E hpq hpw hqw hmap hinj he0 hq hsub hfp with h | ⟨hwE,h | h | h⟩
  · exact ⟨by rw [h.1,h.2],by rwa [h.1],l,m,hl,hpl,hm,h.1 ▸ hqm,hlm⟩
  · have he : f (f p) = p := by rw [h.1,h.2]
    exact (hnc (invariant_of_swapped_line sp.1 hfp.symm he l hl hpl (h.1.symm ▸ hwl))).elim
  · exact (triangle_excluded hf hp h.1 h.2.1 h.2.2 hp0 sq hw hn hnq hl hm hlm
      hpl hqm hwl hwm).elim
  · have hmaxq : q ∈ maximalCycles f 2 := by
      have h' := maximal_forward f (base K) (surface K) (by decide : 1 < (2:ℕ)) hr hp0
      have h'' := maximal_forward f (base K) (surface K) (by decide : 1 < (2:ℕ)) hr h'
      rw [h.1,h.2.1] at h''
      exact h''
    exact (triangle_excluded hf hp h.2.2 h.1 h.2.1 hmaxq sp hw hnq hn
      hm hl hlm.symm hqm hpl hwm hwl).elim

end DML.ProjectivePlane
