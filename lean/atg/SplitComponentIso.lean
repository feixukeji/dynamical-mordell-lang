module

public import SplitCoverComponents

@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
theorem split_component_projection_iso {P D : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral D] (q : P ⟶ D) [IsFinite q]
    {r : ℕ} (w : Fin r → (D ⟶ P)) (hw : ∀ i, w i ≫ q = 𝟙 _)
    (hcover : ∀ x : P, ∃ i : Fin r, ∃ y : D, w i y = x)
    (x : P) (hx : closure {x} ∈ irreducibleComponents P) :
    IsIso (incl x ≫ q) := by
  obtain ⟨i,hi⟩ := components_of_section_cover q w hw hcover _ hx
  have : IsSeparated q := inferInstance
  have : IsClosedImmersion (w i ≫ q) := by rw [hw]; infer_instance
  have : IsClosedImmersion (w i) := IsClosedImmersion.of_comp _ q
  obtain ⟨u,hu,he⟩ := presentation_iso ((locus_range x).trans hi)
  have : IsIso u := hu
  have he' : incl x ≫ q = u := by
    rw [← he,Category.assoc,hw,Category.comp_id]
  rw [he']
  infer_instance

end DML.Ramification
