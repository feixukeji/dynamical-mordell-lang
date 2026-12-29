module

public import SplitComponentIso

@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set

set_option backward.isDefEq.respectTransparency false in
theorem section_range_eq_of_subset {P D : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral D] (q : P ⟶ D) [IsFinite q]
    (u v : D ⟶ P) (hu : u ≫ q = 𝟙 _) (hv : v ≫ q = 𝟙 _)
    (h : Set.range (⇑u) ⊆ Set.range (⇑v)) : u = v := by
  have : IsSeparated q := inferInstance
  have : IsClosedImmersion (v ≫ q) := by rw [hv]; infer_instance
  have : IsClosedImmersion v := IsClosedImmersion.of_comp _ q
  obtain ⟨a,ha⟩ := IsClosedImmersion.exists_lift_of_reduced u v h
  have ha' : a = 𝟙 _ := by
    calc
      a = a ≫ v ≫ q := by rw [hv,Category.comp_id]
      _ = 𝟙 _ := by rw [← Category.assoc,ha,hu]
  simpa only [ha',Category.id_comp] using ha.symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem section_ranges_are_components {P D : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral D] (q : P ⟶ D) [IsFinite q]
    {r : ℕ} (w : Fin r → (D ⟶ P)) (hw : ∀ i, w i ≫ q = 𝟙 _)
    (hi : Function.Injective w)
    (hcover : ∀ x : P, ∃ i : Fin r, ∃ y : D, w i y = x) :
    (∀ i, Set.range (⇑(w i)) ∈ irreducibleComponents P) ∧
      Function.Injective (fun i => Set.range (⇑(w i))) := by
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
  have hle {i j : Fin r} (h : Set.range (⇑(w i)) ⊆ Set.range (⇑(w j))) : i = j :=
    hi (section_range_eq_of_subset q (w i) (w j) (hw i) (hw j) h)
  refine ⟨?_,fun i j h => hle h.le⟩
  intro i
  refine ⟨hirr i,?_⟩
  intro Z hZ hiZ
  let S : Finset (Set P) := Finset.univ.image (fun j => Set.range (⇑(w j)))
  have hS : ∀ V ∈ S, IsClosed V := by
    intro V hV
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hV
    exact hclosed j
  have hsub : Z ⊆ ⋃₀ (↑S : Set (Set P)) := by
    intro x _
    obtain ⟨j,y,hy⟩ := hcover x
    exact Set.mem_sUnion.mpr ⟨_,Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩),⟨y,hy⟩⟩
  obtain ⟨V,hV,hZV⟩ := (isIrreducible_iff_sUnion_isClosed.mp hZ) S hS hsub
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hV
  have hij : i = j := hle (hiZ.trans hZV)
  subst j
  exact hZV

end DML.Ramification
