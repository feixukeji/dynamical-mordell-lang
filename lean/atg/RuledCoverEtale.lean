import ProductMissingSection
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.ProjectivePlane

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem etale_curve_of_trivial_cover {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {C X B D : Scheme.{0}} [AlgebraicGeometry.IsIntegral C] [AlgebraicGeometry.IsIntegral B]
    [AlgebraicGeometry.IsIntegral D] (ρ : B ⟶ Sp K) (w : SmoothN ρ 1)
    (p : X ⟶ B) (a : D ⟶ B) [IsFinite a] [IsDominant a] [IsProjective (a ≫ ρ)]
    (c : C ⟶ X) [IsClosedImmersion c] [IsFinite (c ≫ p)] [IsDominant (c ≫ p)]
    (e : (pullback p a : Scheme) ≅ (pullback (a ≫ ρ) (lineBase K) : Scheme))
    (he : e.hom ≫ pullback.fst (a ≫ ρ) (lineBase K) = pullback.snd p a)
    (s : D ⟶ (pullback p a : Scheme)) (hs : s ≫ pullback.snd p a = 𝟙 _)
    (k : Sp K ⟶ source K) (hk : k ≫ lineBase K = 𝟙 _)
    (hs₂ : s ≫ e.hom ≫ pullback.snd (a ≫ ρ) (lineBase K) = (a ≫ ρ) ≫ k)
    (hdis : Disjoint (range (⇑(s ≫ pullback.fst p a))) (range (⇑c))) :
    Etale (c ≫ p) := by
  let j := pullback.fst p a
  let δ := a ≫ ρ
  let r := pullback.snd δ (lineBase K)
  let T := pullback c j
  let m := pullback.snd c j
  let l := pullback.fst c j
  let q := m ≫ pullback.snd p a
  have sq : IsPullback l q (c ≫ p) a :=
    (IsPullback.of_hasPullback c j).paste_vert (IsPullback.of_hasPullback p a)
  have : IsClosedImmersion m := MorphismProperty.of_isPullback (IsPullback.of_hasPullback c j) inferInstance
  have : AlgebraicGeometry.IsReduced (pullback (c ≫ p) a : Scheme) :=
    finite_curve_reduced_change ρ w (c ≫ p) a
  have : AlgebraicGeometry.IsReduced T := isReduced_of_isOpenImmersion sq.isoPullback.hom
  have : Flat (c ≫ p) := flat_curve_target w _
  have : Flat q := MorphismProperty.of_isPullback sq inferInstance
  have : IsFinite q := MorphismProperty.of_isPullback sq inferInstance
  have : IsClosedImmersion (m ≫ e.hom) := inferInstance
  have hq : (m ≫ e.hom) ≫ pullback.fst δ (lineBase K) = q := by rw [Category.assoc,he]
  have hsp : (s ≫ e.hom) ≫ pullback.fst δ (lineBase K) = 𝟙 _ := by rw [Category.assoc,he,hs]
  have ho : IsPullback ((s ≫ e.hom) ≫ pullback.fst δ (lineBase K)) δ δ (k ≫ lineBase K) := by
    rw [hsp,hk]
    exact .of_id_fst
  have sqs : IsPullback (s ≫ e.hom) δ r k :=
    IsPullback.of_right ho (by rw [Category.assoc]; exact hs₂)
      (IsPullback.of_hasPullback δ (lineBase K))
  have hmiss : k (closedPoint K) ∉ range (⇑((m ≫ e.hom) ≫ r)) := by
    rintro ⟨t,ht⟩
    have hm : e.hom (m t) ∈ range (⇑(s ≫ e.hom)) := by
      rw [range_fst_of_isPullback sqs]
      exact ⟨closedPoint K,by simpa only [Scheme.Hom.comp_apply] using ht.symm⟩
    obtain ⟨d,hd⟩ := hm
    have hdm : s d = m t := e.hom.isEmbedding.injective (by simpa only [Scheme.Hom.comp_apply] using hd)
    have hcc : j (m t) = c (l t) := by
      rw [← Scheme.Hom.comp_apply,← pullback.condition,Scheme.Hom.comp_apply]
    have hj : j (m t) ∈ range (⇑(s ≫ j)) := ⟨d,by rw [Scheme.Hom.comp_apply,hdm]⟩
    exact disjoint_left.mp hdis hj ⟨l t,hcc.symm⟩
  have : Etale q := etale_of_product_missing_point δ q (m ≫ e.hom) hq _ hmiss
  have : Flat a := flat_curve_target w a
  have : AlgebraicGeometry.Surjective a :=
    surjective_of_isDominant_of_isClosed_range a a.isClosedMap.isClosed_range
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @Etale)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sq.flip
    ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩ (inferInstance : Etale q)

end DML.Ramification
