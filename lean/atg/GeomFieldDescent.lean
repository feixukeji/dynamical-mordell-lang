import FieldAmalgam

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem integral_after_common_field {F K E M : Type}
    [Field F] [Field K] [Field E] [Field M]
    {Z : Scheme.{0}} (q : Z ⟶ Sp F)
    (a : Sp K ⟶ Sp F) (e : Sp E ⟶ Sp F)
    (b : Sp M ⟶ Sp K) (c : Sp M ⟶ Sp E) (h : b ≫ a = c ≫ e)
    [GeometricallyIntegral (pullback.snd q a)] :
    AlgebraicGeometry.IsIntegral (pullback q e : Scheme) := by
  classical
  let qK := pullback.snd q a
  let qE := pullback.snd q e
  let d := pullback.fst qK b
  let t := pullback.snd qK b
  have : AlgebraicGeometry.IsIntegral (pullback qK b : Scheme) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback ..)
  let j : (pullback qK b : Scheme) ⟶ (pullback q e : Scheme) :=
    pullback.lift (d ≫ pullback.fst q a) (t ≫ c) (by
      calc
        (d ≫ pullback.fst q a) ≫ q = (t ≫ b) ≫ a := by
          rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition]
        _ = (t ≫ c) ≫ e := by rw [Category.assoc, h, ← Category.assoc])
  have hj₁ : j ≫ pullback.fst q e = d ≫ pullback.fst q a := pullback.lift_fst ..
  have hj₂ : j ≫ qE = t ≫ c := pullback.lift_snd ..
  have sq : IsPullback j t qE c := by
    refine .mk' hj₂ ?_ ?_
    · intro T x y hx hy
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · have hh := congrArg (· ≫ pullback.fst q e) hx
          simpa only [Category.assoc, hj₁] using hh
        · have hh := congrArg (· ≫ b) hy
          change x ≫ d ≫ qK = y ≫ d ≫ qK
          rw [pullback.condition]
          simpa only [Category.assoc] using hh
      · exact hy
    · intro T x y hxy
      let l : T ⟶ (pullback q a : Scheme) :=
        pullback.lift (x ≫ pullback.fst q e) (y ≫ b) (by
          rw [Category.assoc, pullback.condition, ← Category.assoc, hxy,
            Category.assoc, ← h, ← Category.assoc])
      have hl : l ≫ qK = y ≫ b := pullback.lift_snd ..
      let m := pullback.lift l y hl
      have hm : m ≫ d = l := pullback.lift_fst ..
      have hm' : m ≫ t = y := pullback.lift_snd ..
      refine ⟨m,?_,hm'⟩
      apply pullback.hom_ext
      · rw [Category.assoc,hj₁,← Category.assoc,hm]
        exact pullback.lift_fst ..
      · change (m ≫ j) ≫ qE = x ≫ qE
        rw [Category.assoc,hj₂,← Category.assoc,hm',hxy]
  have hcflat : Flat c := by
    let _ := (Sp.pre c).toAlgebra
    rw [← Sp.map_pre c]
    exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hcsur : AlgebraicGeometry.Surjective c := ⟨Function.surjective_to_subsingleton _⟩
  have : Flat j := MorphismProperty.of_isPullback sq.flip hcflat
  have : AlgebraicGeometry.Surjective j := MorphismProperty.of_isPullback sq.flip hcsur
  exact integral_of_flat_surjective j

end DML.Product
