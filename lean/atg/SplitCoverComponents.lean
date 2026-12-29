module

public import SplitCoverImage

@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set

set_option backward.isDefEq.respectTransparency false in
theorem components_of_section_cover {P D : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral D] (q : P ⟶ D) [IsFinite q]
    {r : ℕ} (w : Fin r → (D ⟶ P)) (hw : ∀ i, w i ≫ q = 𝟙 _)
    (hcover : ∀ x : P, ∃ i : Fin r, ∃ y : D, w i y = x)
    (Z : Set P) (hZ : Z ∈ irreducibleComponents P) :
    ∃ i : Fin r, Z = Set.range (⇑(w i)) := by
  classical
  have : IsSeparated q := inferInstance
  have hclosed (i : Fin r) : IsClosed (Set.range (⇑(w i))) := by
    have : IsClosedImmersion (w i ≫ q) := by rw [hw]; infer_instance
    have : IsClosedImmersion (w i) := IsClosedImmersion.of_comp _ q
    simpa only [Set.image_univ] using (w i).isClosedMap _ isClosed_univ
  have hirr (i : Fin r) : IsIrreducible (Set.range (⇑(w i))) := by
    have : IrreducibleSpace D := inferInstance
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ D).image (w i) (w i).continuous.continuousOn
  let S : Finset (Set P) := Finset.univ.image (fun i => Set.range (⇑(w i)))
  have hS : ∀ V ∈ S, IsClosed V := by
    intro V hV
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hV
    exact hclosed i
  have hsub : Z ⊆ ⋃₀ (↑S : Set (Set P)) := by
    intro x _
    obtain ⟨i,y,hy⟩ := hcover x
    exact Set.mem_sUnion.mpr ⟨_,Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),⟨y,hy⟩⟩
  obtain ⟨V,hV,hZV⟩ := (isIrreducible_iff_sUnion_isClosed.mp hZ.1) S hS hsub
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hV
  exact ⟨i,le_antisymm hZV (hZ.2 (hirr i) hZV)⟩

end DML.Ramification
