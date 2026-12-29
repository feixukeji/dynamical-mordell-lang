import BoundaryCriterion

/-! A prescribed pair of lines need not be fixed individually. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open DML.Extension
variable {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (e : Sp F ⟶ Sp K)
    {f : space K ⟶ space K} {g : space F ⟶ space F} {d : ℕ}
    (he : g ≫ dropPlane e = dropPlane e ≫ f)
    {l : Line K} {m : Line F} (hl : (⇑(dropPlane e)) ⁻¹' l.carrier = m.carrier)

def PermutesPair (f : space K ⟶ space K) (l m : Line K) : Prop :=
  ((⇑f) ⁻¹' l.carrier = l.carrier ∧ (⇑f) ⁻¹' m.carrier = m.carrier) ∨
  ((⇑f) ⁻¹' l.carrier = m.carrier ∧ (⇑f) ⁻¹' m.carrier = l.carrier)

include hl in
omit [CharZero K] [CharZero F] [IsAlgClosed K] [IsAlgClosed F] in
theorem lines_distinct_change {s : Line K} {t : Line F}
    (hs : (⇑(dropPlane e)) ⁻¹' s.carrier = t.carrier) :
    m.carrier ≠ t.carrier ↔ l.carrier ≠ s.carrier := by
  rw [← hl,← hs]
  exact (drop_plane_surjective e).preimage_injective.ne_iff

include he hl in
omit [CharZero K] [CharZero F] [IsAlgClosed K] [IsAlgClosed F] in
theorem pair_change {s : Line K} {t : Line F}
    (hs : (⇑(dropPlane e)) ⁻¹' s.carrier = t.carrier) :
    PermutesPair g m t ↔ PermutesPair f l s := by
  have aux (A : Set (space K)) :
      (⇑g) ⁻¹' ((⇑(dropPlane e)) ⁻¹' A) = (⇑(dropPlane e)) ⁻¹' ((⇑f) ⁻¹' A) := by
    ext z
    simp only [mem_preimage,← Scheme.Hom.comp_apply,he]
  unfold PermutesPair
  rw [← hl,← hs,aux,aux]
  simp only [(drop_plane_surjective e).preimage_injective.eq_iff]

omit [CharZero K] [IsAlgClosed K] in
theorem pair_union {s : Line K} (h : PermutesPair f l s) :
    (⇑f) ⁻¹' (l.carrier ∪ s.carrier) = l.carrier ∪ s.carrier := by
  rw [preimage_union]
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,h₂]
  rw [h₁,h₂,union_comm]

end DML.ProjectivePlane
