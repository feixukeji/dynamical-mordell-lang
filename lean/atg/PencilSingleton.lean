module

public import PencilOpen
public import LinesInClosed
public import PencilBase

/-! Total invariance of the vertex follows from incidence and openness.
Given a target line, the source lines above it form a closed union.
An extra preimage of the vertex must belong to such a line in every
direction. Two different image lines give a contradiction. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {p : space K}

variable {f : space K ⟶ space K} {d : ℕ} [IsFinite f] [IsDominant f]
    (hc : IsClosed {p}) (h : Pencil f p d)

include hc h

theorem line_above_vertex (m : Line K) (hm : p ∈ m.carrier)
    (x : space K) (hx : f x = p) :
    ∃ l : Line K, (p ∈ l.carrier ∧ l.carrier ⊆ (⇑f) ⁻¹' m.carrier) ∧ x ∈ l.carrier := by
  let Z := (⇑f) ⁻¹' m.carrier
  have hz : IsClosed Z := m.closed.preimage f.continuous
  have hne : Z ≠ univ := by
    intro he
    apply m.proper
    apply eq_univ_of_univ_subset
    intro y _
    obtain ⟨z,rfl⟩ := f.surjective y
    exact he.ge (mem_univ z)
  let T := ⋃ (l : Line K) (_ : p ∈ l.carrier ∧ l.carrier ⊆ Z), l.carrier
  have ht : IsClosed T := line_union_through_closed Z hz hne p
  suffices x ∈ T by simpa only [T,mem_iUnion,exists_prop] using this
  by_contra hnot
  obtain ⟨y,hy,hcy,hm',z,hz',he⟩ := line_closed_point_in_open m p hm (f '' Tᶜ)
    (plane_open f _ ht.isOpen_compl) ⟨x,hnot,hx⟩
  subst y
  obtain ⟨l,hl,hl'⟩ := line_above_point h hc m hm z hcy hy hm'
  exact hz' (mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨hl,hl'⟩⟩)

theorem pencil_singleton : (⇑f) ⁻¹' {p} = {p} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr (pencil_fixes_vertex f p hc h))
  intro x hx
  have ex : f x = p := hx
  have hcx := IntegralFibers.reflects_closed f x (by rw [ex]; exact hc)
  by_contra hn
  have hne : p ≠ x := Ne.symm (show x ≠ p from hn)
  obtain ⟨l,hl,hx'⟩ := Line.through hc hcx hne
  obtain ⟨m,hm,he,_⟩ := h l hl
  obtain ⟨n,hn',hmn⟩ := other_direction hc m hm
  obtain ⟨r,⟨hr,hrn⟩,hrx⟩ := line_above_vertex hc h n hn' x ex
  have hs : m.carrier ⊆ n.carrier := by
    rw [← he, l.pair_unique r hc hne hl hx' hr hrx]
    exact image_subset_iff.mpr hrn
  obtain ⟨y,hy,hy',_⟩ := m.second_image hc hm
  exact hmn (m.pair_unique n hc hy'.symm hm hy hn' (hs hy))

theorem pencil_dynamics (hf : f ≫ base K = base K) (hd : 0 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d)) :
    Nonempty (PencilBase f hc d) :=
  pencil_base hf hd hp hc (pencil_singleton hc h) h

end DML.ProjectivePlane
