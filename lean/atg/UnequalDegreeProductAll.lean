import ProductModelSquare
import AbsoluteDML

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence.Spread OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 300000 in
theorem unequal_degree_product_field_dml_all {K : Type} [Field K] [CharZero K]
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) [IsProjective π] [IsProjective ρ]
    [Smooth π] [Smooth ρ] [GeometricallyIntegral π] [GeometricallyIntegral ρ]
    (w : SmoothN π 1) (w' : SmoothN ρ 1)
    (u : X ⟶ X) [IsFinite u] [IsDominant u] (v : Y ⟶ Y) [IsFinite v] [IsDominant v]
    (hu : u ≫ π = π) (hv : v ≫ ρ = ρ) (hab : coverDegree v < coverDegree u) :
    DML.FieldDML (pullback.fst π ρ ≫ π) (productMap π ρ u v hu hv) (by
      dsimp [productMap]
      rw [Category.assoc, ← Category.assoc (rightMap π ρ v hv), right_fst,
        ← Category.assoc, left_fst, Category.assoc, hu]) := by
  classical
  have := IsProjective.isProper π
  have := IsProjective.isProper ρ
  let S := (RingTower.alg ℚ K).spec
  have : IsFP (show X ⟶ S.obj ⊤ from π) := (⟨⟩ : IsFP π)
  have : IsFP (show Y ⟶ S.obj ⊤ from ρ) := (⟨⟩ : IsFP ρ)
  obtain ⟨i,hi,Z,W,q,r,j,k,U,V,hq,hr,hqs,hrs,sq,sk,hU,hV,hju,hkv⟩ :=
    smooth_pair_model S π ρ u v hu hv
  lift i to Finset K using hi
  let E := IntermediateField.adjoin ℚ (i : Set K)
  let a := Sp.map (algebraMap E K)
  have sq' : IsPullback j π q a := sq
  have sk' : IsPullback k ρ r a := sk
  have : IsProjective q := hq
  have : IsProjective r := hr
  have : Smooth q := hqs
  have : Smooth r := hrs
  have : GeometricallyIntegral q := geometricallyIntegral_of_field_square π q j sq'
  have : GeometricallyIntegral r := geometricallyIntegral_of_field_square ρ r k sk'
  let q₀ : Z ⟶ Sp E := q
  let r₀ : W ⟶ Sp E := r
  have : IsProjective q₀ := hq
  have : IsProjective r₀ := hr
  have : Smooth q₀ := hqs
  have : Smooth r₀ := hrs
  have sq₀ : IsPullback j π q₀ a := sq'
  have sk₀ : IsPullback k ρ r₀ a := sk'
  have hU₀ : U ≫ q₀ = q₀ := hU
  have hV₀ : V ≫ r₀ = r₀ := hV
  have : AlgebraicGeometry.IsIntegral Z := GeometricallyIntegral.isIntegral_of_subsingleton q₀
  have : AlgebraicGeometry.IsIntegral W := GeometricallyIntegral.isIntegral_of_subsingleton r₀
  have aflat : Flat a := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have asur : AlgebraicGeometry.Surjective a := ⟨Function.surjective_to_subsingleton _⟩
  have : Flat j := MorphismProperty.of_isPullback sq₀.flip aflat
  have : Flat k := MorphismProperty.of_isPullback sk₀.flip aflat
  have : AlgebraicGeometry.Surjective j := MorphismProperty.of_isPullback sq₀.flip asur
  have : AlgebraicGeometry.Surjective k := MorphismProperty.of_isPullback sk₀.flip asur
  have : IsDominant j := ⟨(AlgebraicGeometry.Surjective.surj (f := j)).denseRange⟩
  have : IsDominant k := ⟨(AlgebraicGeometry.Surjective.surj (f := k)).denseRange⟩
  have : IsDominant (j ≫ U) := by rw [hju]; infer_instance
  have : IsDominant (k ≫ V) := by rw [hkv]; infer_instance
  have : IsDominant U := IsDominant.of_comp j U
  have : IsDominant V := IsDominant.of_comp k V
  have dq (z : Z) : q₀.rdim z = 1 := by
    obtain ⟨x,rfl⟩ := (AlgebraicGeometry.Surjective.surj (f := j)) z
    exact (Scheme.Hom.rdim_baseChange sq₀ x).symm.trans (w.rdim x)
  have dr (z : W) : r₀.rdim z = 1 := by
    obtain ⟨x,rfl⟩ := (AlgebraicGeometry.Surjective.surj (f := k)) z
    exact (Scheme.Hom.rdim_baseChange sk₀ x).symm.trans (w'.rdim x)
  have wq : SmoothN q₀ 1 := ⟨inferInstance,dq⟩
  have wr : SmoothN r₀ 1 := ⟨inferInstance,dr⟩
  have : IsFinite U := dominant_curve_finite q₀ (dim_curve wq) q₀ (dim_curve wq) U hU₀
  have : IsFinite V := dominant_curve_finite r₀ (dim_curve wr) r₀ (dim_curve wr) V hV₀
  have : Flat U := flat_curve_target wq U
  have : Flat V := flat_curve_target wr V
  have : Flat u := flat_curve_target w u
  have : Flat v := flat_curve_target w' v
  have sb : IsPullback j u U j := IsPullback.of_bot
    (by rw [hU₀,hu]; exact sq₀) hju sq₀
  have sb' : IsPullback k v V k := IsPullback.of_bot
    (by rw [hV₀,hv]; exact sk₀) hkv sk₀
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian ρ
  have := LocallyOfFiniteType.isLocallyNoetherian q₀
  have := LocallyOfFiniteType.isLocallyNoetherian r₀
  have : LocallyOfFinitePresentation u := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation v := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation U := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation V := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have huD : coverDegree u = coverDegree U := by
    rw [← rank_eq_degree u (genericPoint X),
      Scheme.Hom.finrank_of_isPullback _ _ _ _ sb, rank_eq_degree]
  have hvD : coverDegree v = coverDegree V := by
    rw [← rank_eq_degree v (genericPoint Y),
      Scheme.Hom.finrank_of_isPullback _ _ _ _ sb', rank_eq_degree]
  have hdeg : coverDegree V < coverDegree U := by rw [← huD, ← hvD]; exact hab
  have hfg : (⊤ : IntermediateField ℚ E).FG :=
    IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr
      (IntermediateField.fg_adjoin_finset i))
  obtain ⟨A,hA⟩ := IsProjective.exists_isAmple q₀
  obtain ⟨B,hB⟩ := IsProjective.exists_isAmple r₀
  have hmodel := unequal_degree_product_field_dml hfg q₀ r₀ wq wr U V hU₀ hV₀ hdeg hA hB
  let m := pairModelMap π ρ q₀ r₀ a j k sq₀ sk₀
  have ms : IsPullback m (pullback.fst π ρ ≫ π) (pullback.fst q₀ r₀ ≫ q₀) a :=
    pairModelSquare π ρ q₀ r₀ a j k sq₀ sk₀
  have hF : productMap π ρ u v hu hv ≫ (pullback.fst π ρ ≫ π) = pullback.fst π ρ ≫ π := by
    dsimp [productMap]
    rw [Category.assoc, ← Category.assoc (rightMap π ρ v hv), right_fst,
      ← Category.assoc, left_fst, Category.assoc, hu]
  have hm : productMap π ρ u v hu hv ≫ m = m ≫ productMap q₀ r₀ U V hU₀ hV₀ := by
    have f₁ : productMap π ρ u v hu hv ≫ pullback.fst π ρ = pullback.fst π ρ ≫ u := by
      dsimp [productMap]; rw [Category.assoc,right_fst,left_fst]
    have f₂ : productMap π ρ u v hu hv ≫ pullback.snd π ρ = pullback.snd π ρ ≫ v := by
      dsimp [productMap]; rw [Category.assoc,right_snd,← Category.assoc,left_snd]
    have g₁ : productMap q₀ r₀ U V hU₀ hV₀ ≫ pullback.fst q₀ r₀ = pullback.fst q₀ r₀ ≫ U := by
      dsimp [productMap]; rw [Category.assoc,right_fst,left_fst]
    have g₂ : productMap q₀ r₀ U V hU₀ hV₀ ≫ pullback.snd q₀ r₀ = pullback.snd q₀ r₀ ≫ V := by
      dsimp [productMap]; rw [Category.assoc,right_snd,← Category.assoc,left_snd]
    have m₁ : m ≫ pullback.fst q₀ r₀ = pullback.fst π ρ ≫ j := pairModelMap_fst ..
    have m₂ : m ≫ pullback.snd q₀ r₀ = pullback.snd π ρ ≫ k := pairModelMap_snd ..
    apply pullback.hom_ext
    · calc
        (productMap π ρ u v hu hv ≫ m) ≫ pullback.fst q₀ r₀ =
            (pullback.fst π ρ ≫ u) ≫ j := by
          rw [Category.assoc,m₁,← Category.assoc,f₁]
        _ = (pullback.fst π ρ ≫ j) ≫ U := by rw [Category.assoc,← hju,← Category.assoc]
        _ = m ≫ (pullback.fst q₀ r₀ ≫ U) := by rw [← Category.assoc,m₁,Category.assoc]
        _ = (m ≫ productMap q₀ r₀ U V hU₀ hV₀) ≫ pullback.fst q₀ r₀ := by
          rw [Category.assoc,g₁]
    · calc
        (productMap π ρ u v hu hv ≫ m) ≫ pullback.snd q₀ r₀ =
            (pullback.snd π ρ ≫ v) ≫ k := by
          rw [Category.assoc,m₂,← Category.assoc,f₂]
        _ = (pullback.snd π ρ ≫ k) ≫ V := by rw [Category.assoc,← hkv,← Category.assoc]
        _ = m ≫ (pullback.snd q₀ r₀ ≫ V) := by rw [← Category.assoc,m₂,Category.assoc]
        _ = (m ≫ productMap q₀ r₀ U V hU₀ hV₀) ≫ pullback.snd q₀ r₀ := by
          rw [Category.assoc,g₂]
  exact DML.FieldDML.ascend ms hF hm hmodel

end DML.Product
