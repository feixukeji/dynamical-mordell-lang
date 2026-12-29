module

public import PencilVertex
public import TransversalLine
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-! A finite plane endomorphism is open. In a pencil, every closed
preimage away from the vertex lies on a line above the chosen direction. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {p : space K}

variable {f : space K ⟶ space K} {d : ℕ} [IsFinite f]

omit [IsAlgClosed K] [CharZero K] in
theorem plane_open (f : space K ⟶ space K) [IsFinite f] : IsOpenMap f := by
  have := integral K
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (base K)
  have w := rank_two (base K) (surface K)
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun x => by rw [w.rdim,w.rdim])
  exact f.isOpenMap

omit [CharZero K] in
theorem other_direction (hc : IsClosed {p}) (l : Line K) (hl : p ∈ l.carrier) :
    ∃ m : Line K, p ∈ m.carrier ∧ l.carrier ≠ m.carrier := by
  have := LocallyOfFiniteType.jacobsonSpace (base K)
  have hh : l.carrierᶜ.Nonempty := by
    by_contra hn
    exact l.proper (eq_univ_of_univ_subset fun x _ => Classical.byContradiction fun hx => hn ⟨x,hx⟩)
  obtain ⟨q,hq,hc'⟩ := nonempty_inter_closedPoints
    hh l.closed.isOpen_compl.isLocallyClosed
  obtain ⟨m,h₁,h₂⟩ := Line.through hc hc' (fun e => hq (e ▸ hl))
  exact ⟨m,h₁,fun e => hq (e.ge h₂)⟩

theorem line_above_point (h : Pencil f p d) (hc : IsClosed {p})
    (m : Line K) (hm : p ∈ m.carrier) (x : space K) (hx : IsClosed {f x})
    (hne : f x ≠ p) (hy : f x ∈ m.carrier) :
    ∃ l : Line K, (p ∈ l.carrier ∧ l.carrier ⊆ (⇑f) ⁻¹' m.carrier) ∧ x ∈ l.carrier := by
  have hfix := pencil_fixes_vertex f p hc h
  obtain ⟨l,hp,hx'⟩ := Line.through hc (IntegralFibers.reflects_closed f _ hx)
    (fun e => hne (e ▸ hfix))
  obtain ⟨n,hn,he,_⟩ := h l hp
  have eq := n.pair_unique m hc hne.symm hn (he.le (mem_image_of_mem f hx')) hm hy
  exact ⟨l,⟨hp,fun z hz => (he.trans eq).le (mem_image_of_mem _ hz)⟩,hx'⟩

end DML.ProjectivePlane
