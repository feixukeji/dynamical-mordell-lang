import ThreeSectionsProductIso

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem fibre_iso_of_base_iso {X Y B T T' : Scheme.{0}} (p : X ⟶ B) (q : Y ⟶ B)
    (r : X ⟶ Y) (hr : r ≫ q = p) (i : T ⟶ B) (d : T' ≅ T)
    (h : IsIso (overFibreMap p q r hr i)) :
    IsIso (overFibreMap p q r hr (d.hom ≫ i)) := by
  have aux (Z : Scheme.{0}) (f : Z ⟶ B) :
      IsIso (pullback.map f (d.hom ≫ i) f i (𝟙 _) d.hom (𝟙 _)
        (by simp) (by simp)) := by
    let v := pullback.map f (d.hom ≫ i) f i (𝟙 _) d.hom (𝟙 _) (by simp) (by simp)
    have hv₁ : v ≫ pullback.fst f i = pullback.fst f (d.hom ≫ i) := by
      simp [v]
    have hv₂ : v ≫ pullback.snd f i = pullback.snd f (d.hom ≫ i) ≫ d.hom := by
      simp [v]
    have hv : IsPullback v (pullback.snd f (d.hom ≫ i)) (pullback.snd f i) d.hom := by
      refine .mk' hv₂ ?_ ?_
      · intro W a b h₁ h₂
        apply pullback.hom_ext
        · simpa only [Category.assoc, hv₁] using congrArg (fun g => g ≫ pullback.fst f i) h₁
        · exact h₂
      · intro W a b hab
        let l : W ⟶ (pullback f (d.hom ≫ i) : Scheme) :=
          pullback.lift (a ≫ pullback.fst f i) b
            (by
              rw [Category.assoc, pullback.condition, ← Category.assoc, hab, Category.assoc])
        refine ⟨l,?_,pullback.lift_snd ..⟩
        apply pullback.hom_ext
        · rw [Category.assoc, hv₁]
          exact pullback.lift_fst ..
        · rw [Category.assoc, hv₂, ← Category.assoc]
          exact (congrArg (fun f => f ≫ d.hom) (pullback.lift_snd ..)).trans hab.symm
    exact MorphismProperty.of_isPullback hv.flip (inferInstance : IsIso d.hom)
  have := aux X p
  have := aux Y q
  have := h
  have he : overFibreMap p q r hr (d.hom ≫ i) ≫
      pullback.map q (d.hom ≫ i) q i (𝟙 _) d.hom (𝟙 _) (by simp) (by simp) =
      pullback.map p (d.hom ≫ i) p i (𝟙 _) d.hom (𝟙 _) (by simp) (by simp) ≫
        overFibreMap p q r hr i := by
    apply pullback.hom_ext
    · simp [Category.assoc]
    · simp [Category.assoc, pullback.map, overFibreMap_snd]
      rw [← Category.assoc, overFibreMap_snd]
  have : IsIso (overFibreMap p q r hr (d.hom ≫ i) ≫
      pullback.map q (d.hom ≫ i) q i (𝟙 _) d.hom (𝟙 _) (by simp) (by simp)) := by
    rw [he]
    infer_instance
  let v := pullback.map q (d.hom ≫ i) q i (𝟙 _) d.hom (𝟙 _) (by simp) (by simp)
  have : IsIso v := aux Y q
  exact IsIso.of_isIso_comp_right _ v

end DML.Ramification
