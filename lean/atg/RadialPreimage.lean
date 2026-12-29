module

public import PencilSingleton

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set TopologicalSpace Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {p : space K}
    {f : space K ⟶ space K} {d : ℕ} [IsFinite f] [IsDominant f]
    (hc : IsClosed {p}) (h : Pencil f p d)

include hc h in
theorem radial_preimage (m : Line K) (hm : p ∈ m.carrier)
    (q : space K) (hq : f q ∈ m.carrier) :
    ∃ l : Line K, p ∈ l.carrier ∧ q ∈ l.carrier := by
  classical
  have := IsProjective.isProper (base K)
  have := LocallyOfFiniteType.jacobsonSpace (base K)
  let Z := (⇑f) ⁻¹' m.carrier
  have hz : IsClosed Z := m.closed.preimage f.continuous
  have hn : Z ≠ univ := by
    intro he
    apply m.proper
    apply eq_univ_of_univ_subset
    intro y _
    obtain ⟨z,rfl⟩ := f.surjective y
    exact he.ge (mem_univ z)
  let T := ⋃ (l : Line K) (_ : p ∈ l.carrier ∧ l.carrier ⊆ Z), l.carrier
  have ht : IsClosed T := line_union_through_closed Z hz hn p
  have hsub : Z ⊆ T := by
    rw [← hz.closure_eq, ← JacobsonSpace.closure_inter_closedPoints_eq_closure hz.isLocallyClosed]
    apply closure_minimal _ ht
    rintro x ⟨hx,hxc⟩
    have hfx : IsClosed {f x} := by simpa using f.isClosedMap _ hxc
    by_cases he : f x = p
    · obtain ⟨l,hl,hlx⟩ := line_above_vertex hc h m hm x he
      exact mem_iUnion₂.mpr ⟨l,hl,hlx⟩
    · obtain ⟨l,hl,hlx⟩ := line_above_point h hc m hm x hfx he hx
      exact mem_iUnion₂.mpr ⟨l,hl,hlx⟩
  obtain ⟨l,hl,hlq⟩ := mem_iUnion₂.mp (hsub hq)
  exact ⟨l,hl.1,hlq⟩

include hc h in
theorem radial_prime_image {q : space K} (hq : Order.height q = 1)
    (hpq : p ∈ closure {q}) : f q ∉ ({p} : Set (space K)) ∧ p ∈ closure {f q} := by
  have hs := pencil_singleton hc h
  have hfix := pencil_fixes_vertex f p hc h
  have hn : q ≠ p := by
    intro e
    rw [e, height_zero_of_closed hc] at hq
    exact zero_ne_one hq
  refine ⟨fun he => hn (hs.le he), ?_⟩
  have hh := (specializes_iff_mem_closure.mpr hpq).map f.continuous
  rw [hfix] at hh
  exact specializes_iff_mem_closure.mp hh

end DML.ProjectivePlane
