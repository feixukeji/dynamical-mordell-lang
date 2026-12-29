module

public import SplitSectionsField

@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem sections_cover_finite_flat {P D : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral D] (q : P ⟶ D) [IsFinite q] [Flat q]
    {r : ℕ} (hr : ∀ y : D, q.finrank y = r)
    (w : Fin r → (D ⟶ P)) (hw : ∀ i, w i ≫ q = 𝟙 _)
    (hi : Function.Injective w) :
    ∀ x : P, ∃ i : Fin r, ∃ y : D, w i y = x := by
  classical
  let Ω := AlgebraicClosure D.Fn
  let z : Sp Ω ⟶ D := Sp.map (algebraMap D.Fn Ω) ≫ D.ptFn.hom
  have hz : IsDominant z := by
    have : IsDominant (Sp.map (algebraMap D.Fn Ω)) := inferInstance
    exact inferInstanceAs (IsDominant (Sp.map (algebraMap D.Fn Ω) ≫ D.ptFn.hom))
  have : IsSchemeTheoreticallyDominant z :=
    .of_isDominant z
  have : QuasiCompact z := inferInstance
  let a := pullback.fst q z
  let t := pullback.snd q z
  have : IsFinite t := inferInstanceAs (IsFinite (pullback.snd q z))
  let v (i : Fin r) : Sp Ω ⟶ (pullback q z : Scheme) :=
    pullback.lift (z ≫ w i) (𝟙 _) (by rw [Category.assoc,hw,Category.comp_id,Category.id_comp])
  have hv (i : Fin r) : v i ≫ t = 𝟙 _ := pullback.lift_snd ..
  have hv' (i : Fin r) : v i ≫ a = z ≫ w i := pullback.lift_fst ..
  have hvI : Function.Injective v := by
    intro i j h
    apply hi
    apply ext_of_isDominant_of_isSeparated q _ z
    · rw [← hv',← hv',h]
    · rw [hw,hw]
  have ht : t.finrank (IsLocalRing.closedPoint Ω) = r := by
    dsimp only [t]
    rw [Scheme.Hom.finrank_pullback_snd,hr]
  have hs := sections_cover_over_algClosed t v hv hvI ht
  have ha : IsSchemeTheoreticallyDominant a := inferInstanceAs
    (IsSchemeTheoreticallyDominant (pullback.fst q z))
  have : QuasiCompact a := inferInstanceAs (QuasiCompact (pullback.fst q z))
  have : IsDominant a := inferInstance
  have : IsSeparated q := inferInstance
  have hclosed (i : Fin r) : IsClosedImmersion (w i) := by
    have : IsClosedImmersion (w i ≫ q) := by rw [hw]; infer_instance
    exact IsClosedImmersion.of_comp (w i) q
  let S : Set P := ⋃ i, Set.range (⇑(w i))
  have hS : IsClosed S := isClosed_iUnion_of_finite fun i => by
    have := hclosed i
    simpa only [Set.image_univ] using (w i).isClosedMap _ isClosed_univ
  have hsub : Set.range (⇑a) ⊆ S := by
    rintro x ⟨x',rfl⟩
    obtain ⟨i,hi⟩ := hs x'
    refine Set.mem_iUnion.mpr ⟨i,?_⟩
    exact ⟨z (IsLocalRing.closedPoint Ω),by
      rw [← hi,← Scheme.Hom.comp_apply,← hv',Scheme.Hom.comp_apply]⟩
  have hall : Set.univ ⊆ S := by
    rw [← a.denseRange.closure_range]
    exact closure_minimal hsub hS
  intro x
  obtain ⟨i,y,hy⟩ := Set.mem_iUnion.mp (hall (Set.mem_univ x))
  exact ⟨i,y,hy⟩

end DML.Ramification
