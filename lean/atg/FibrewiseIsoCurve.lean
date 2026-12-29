import FibrewiseIsoCriterion
import SmoothFibreData

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem iso_of_fibrewise_iso_curve {K : Type} [Field K] {X Y B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral B] (π : X ⟶ Sp K) [Smooth π] (τ : Y ⟶ Sp K) [Smooth τ]
    (ρ : B ⟶ Sp K) [IsProjective ρ] (hρ : SmoothN ρ 1)
    (p : X ⟶ B) (q : Y ⟶ B) (r : X ⟶ Y) [IsProper r] (hr : r ≫ q = p)
    (hd : ∀ x : X, τ.rdim (r x) ≤ π.rdim x)
    (hgen : IsIso (overFibreMap p q r hr (B.fromSpecResidueField (genericPoint B))))
    (hcl : ∀ b : B, IsClosed {b} → IsIso (overFibreMap p q r hr (B.fromSpecResidueField b))) :
    IsIso r := by
  have := IsProjective.isProper ρ
  have := LocallyOfFiniteType.jacobsonSpace ρ
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType ρ
  apply iso_of_fibrewise_iso π τ p q r hr hd
  intro b
  by_cases hb : b = genericPoint B
  · subst b
    exact hgen
  · apply hcl
    have hn : closure {b} ≠ (univ : Set B) := fun hh =>
      hb ((show IsGenericPoint b univ from hh).eq (genericPoint_spec B))
    exact (OAI.NumberTheory.Transcendence.MixedTate.finite_closed_curve
      (dim_curve hρ) isClosed_closure hn).2 (subset_closure (mem_singleton _))

end DML.Ramification
