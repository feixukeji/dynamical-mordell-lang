module

public import FullAttraction
public import LineImageDegree

/-! A degree-d restriction on every line of the pencil. If a second
point has a singleton fixed fibre then the joining line is totally
invariant, including at its nonclosed points. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Ramification

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (f : space K ⟶ space K) [IsFinite f] (hf : f ≫ base K = base K) {d : ℕ}
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {p : space K} (hc : IsClosed {p}) (hs : (⇑f) ⁻¹' {p} = {p})
    (ho : localIdeal f p 1 ≤ maximalIdeal ((space K).Os p)^d)

def Pencil (f : space K ⟶ space K) (p : space K) (d : ℕ) : Prop :=
  letI := Line.integral_source K
  ∀ l : Line K, p ∈ l.carrier →
    ∃ m : Line K, p ∈ m.carrier ∧ f '' l.carrier = m.carrier ∧
      ∃ u : source K ⟶ source K, IsFinite u ∧ ∃ _ : IsDominant u,
        u ≫ lineBase K = lineBase K ∧ u ≫ m.incl = l.incl ≫ f ∧ coverDegree u = d

include hf hp hc hs ho in
theorem pencil_of_full : Pencil f p d := by
  have := Line.integral_source K
  intro l hl
  obtain ⟨m,hm,he⟩ := full_line_image f hp hc hs ho l hl
  have := l.closed_immersion
  have := m.closed_immersion
  obtain ⟨u,hfin,hdom,hu,hd⟩ := line_restriction_degree f hf hp l.incl m.incl
    l.over m.over l.pull m.pull he
  refine ⟨m,hm,line_image_eq f l m he,u,hfin,hdom,?_,hu,hd⟩
  calc
    u ≫ lineBase K = u ≫ m.incl ≫ base K := by rw [m.over]
    _ = lineBase K := by rw [← Category.assoc,hu,Category.assoc,hf,l.over]

omit [CharZero K] [IsAlgClosed K] [IsFinite f] in
theorem Line.proper (l : Line K) : l.carrier ≠ univ := by
  have := integral K
  have := l.closed_immersion
  intro eq
  obtain ⟨v,hv⟩ := eq.ge (mem_univ (genericPoint (space K)))
  have hh := l.incl.height_of_isClosedImmersion v
  rw [hv,generic_height (surface K)] at hh
  have he : Order.height (genericPoint (source K)) = 1 := by
    have e := Scheme.dim_eq_height (x := genericPoint (source K)) (fun z => genericPoint_specializes z)
    exact WithBot.coe_eq_coe.mp (e.symm.trans (Line.source_dim K))
  have hle : Order.height v ≤ 1 := (Order.height_mono (show v ≤ genericPoint (source K) from genericPoint_specializes v)).trans_eq he
  exact (by decide : ¬ (2 : ℕ∞) ≤ 1) (hh.trans_le hle)

omit [CharZero K] [IsAlgClosed K] [IsFinite f] in
theorem Line.preimage_le_of_closed (l : Line K)
    (h : ∀ z : space K, IsClosed {z} → f z ∈ l.carrier → z ∈ l.carrier) :
    (⇑f) ⁻¹' l.carrier ⊆ l.carrier := by
  have := LocallyOfFiniteType.jacobsonSpace (base K)
  have he := l.closed.preimage f.continuous
  have eq := (JacobsonSpace.closure_inter_closedPoints_eq_closure he.isLocallyClosed).trans
    he.closure_eq
  rw [← eq]
  exact closure_minimal (fun z hz => h z hz.2 hz.1) l.closed

include hp hc hs ho in
theorem second_vertex {q : space K} (hq : IsClosed {q}) (hne : p ≠ q)
    (ht : (⇑f) ⁻¹' {q} = {q}) :
    ∃ l : Line K, p ∈ l.carrier ∧ q ∈ l.carrier ∧ (⇑f) ⁻¹' l.carrier = l.carrier := by
  obtain ⟨l,hl,hl'⟩ := Line.through hc hq hne
  have hq' : f q = q := ht.ge (mem_singleton _)
  have him : f '' l.carrier = l.carrier := by
    obtain ⟨m,hm,e⟩ := full_pencil f hp hc hs ho l hl
    exact e.trans (Line.pair_unique m l hc hne hm (e.le ⟨q,hl',hq'⟩) hl hl')
  refine ⟨l,hl,hl',Subset.antisymm (Line.preimage_le_of_closed f l ?_)
    (fun z hz => him.le (mem_image_of_mem _ hz))⟩
  intro z hz hz'
  by_cases ep : p = z
  · rwa [← ep]
  obtain ⟨m,hm,hm'⟩ := Line.through hc hz ep
  obtain ⟨r,hr,he⟩ := full_pencil f hp hc hs ho m hm
  have hfp : p ≠ f z := fun h => ep (show z = p from hs.le h.symm).symm
  have eq := Line.pair_unique r l hc hfp hr (he.le (mem_image_of_mem _ hm')) hl hz'
  obtain ⟨t,ht',et⟩ := he.ge (eq.ge hl')
  have hq'' : t = q := ht.le et
  have em := Line.pair_unique m l hc hne hm (hq'' ▸ ht') hl hl'
  exact em.le hm'

end DML.ProjectivePlane
