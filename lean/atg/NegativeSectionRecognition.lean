import NegativeHorizontal
import SectionProductNonnegative
import SplitCurveCoverComponents
import ReducedCartierPresentation
import FiniteSurfaceProjection
import RuledCoverSections
import ExpandingDegree

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
theorem negative_horizontal_degree_one {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsDominant p] [Smooth p] [IsProjective p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (eη : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅
      ProjectiveLine (Sp B.Fn))
    (heη : eη.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    {z : X} (hz : Order.height z = 1) (hn : weight (primeLine z) z < 0) :
    IsIso (incl z ≫ p) := by
  classical
  have hgen := negative_prime_horizontal π dim ρ w p hp hz hn
  obtain ⟨_,_⟩ := horizontal_prime_finite π ρ w p hp hz hgen
  let u := incl z ≫ p
  obtain ⟨D,_,a,_,_,_,wa,hred,v,hv,hvc,hvi,hcomp,hiso⟩ :=
    split_curve_cover_components ρ w u
  let Y := pullback p a
  let j := pullback.fst p a
  let q := pullback.snd p a
  let δ := a ≫ ρ
  let τ := q ≫ δ
  have hτX : j ≫ π = τ := by
    dsimp only [τ,δ]
    rw [← hp,← Category.assoc,pullback.condition,Category.assoc]
  obtain ⟨_,hproj,hτ,hτdim⟩ := ruled_cover_surface π dim ρ w p hp a wa
  have : IsProjective τ := hproj
  have : Smooth τ := hτ.smooth
  have : Smooth q := MorphismProperty.of_isPullback (IsPullback.of_hasPullback p a) inferInstance
  have : IsProjective q := IsProjective.of_isPullback (IsPullback.of_hasPullback p a) inferInstance
  have : GeometricallyIntegral q := inferInstanceAs (GeometricallyIntegral (pullback.snd p a))
  have : Flat a := flat_curve_target w a
  have : Flat j := MorphismProperty.of_isPullback (IsPullback.of_hasPullback p a).flip inferInstance
  have : IsFinite j := MorphismProperty.of_isPullback (IsPullback.of_hasPullback p a).flip inferInstance
  have : AlgebraicGeometry.Surjective a :=
    surjective_of_isDominant_of_isClosed_range a a.isClosedMap.isClosed_range
  have : AlgebraicGeometry.Surjective j :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback p a).flip inferInstance
  have : IsDominant j := ⟨j.surjective.denseRange⟩
  let T := pullback (incl z) j
  let m := pullback.snd (incl z) j
  let l := pullback.fst (incl z) j
  have sq : IsPullback l (m ≫ q) u a :=
    (IsPullback.of_hasPullback (incl z) j).paste_vert (IsPullback.of_hasPullback p a)
  have : IsClosedImmersion m :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (incl z) j) inferInstance
  have : AlgebraicGeometry.IsReduced (pullback u a : Scheme) := hred
  have : AlgebraicGeometry.IsReduced T := isReduced_of_isOpenImmersion sq.isoPullback.hom
  let k : (pullback u a : Scheme) ⟶ Y := sq.isoPullback.inv ≫ m
  have : IsClosedImmersion k := inferInstance
  have hk : k ≫ q = pullback.snd u a := by
    dsimp [k]
    rw [Category.assoc]
    exact sq.isoPullback_inv_snd
  let S (i : Fin (coverDegree u)) := v i ≫ k
  have hS (i : Fin (coverDegree u)) : S i ≫ q = 𝟙 _ := by
    dsimp [S]; rw [Category.assoc,hk,hv]
  have hSclosed (i : Fin (coverDegree u)) : IsClosedImmersion (S i) := by
    have := hvc i
    exact inferInstanceAs (IsClosedImmersion (v i ≫ k))
  have hprime (i : Fin (coverDegree u)) : Order.height (S i (genericPoint D)) = 1 ∧
      range (⇑(S i)) = closure {S i (genericPoint D)} := by
    have := hSclosed i
    exact section_prime_data δ wa (S i)
  have hinj : Function.Injective (fun i => S i (genericPoint D)) := by
    intro i j hij
    change S i (genericPoint D) = S j (genericPoint D) at hij
    apply hvi
    have he : range (⇑(S i)) = range (⇑(S j)) := by rw [(hprime i).2,(hprime j).2,hij]
    have hke : Function.Injective (⇑k) := k.isEmbedding.injective
    apply (Set.image_injective.mpr hke)
    have eq (i : Fin (coverDegree u)) : (⇑(S i)) = (⇑k) ∘ (⇑(v i)) := by
      funext x
      exact Scheme.Hom.comp_apply _ _ _
    rw [eq,eq,Set.range_comp,Set.range_comp] at he
    exact he
  have hcut := flat_cut_pullback j (incl z) m l (IsPullback.of_hasPullback (incl z) j).flip
    (prime_curve_cut π dim z hz)
  have hne : j.rawMap (primeEquation z) ≠ 0 := fun h =>
    (hcut.regular (genericPoint Y)).ne_zero (congrFun h (genericPoint Y))
  obtain ⟨F,hF,hL⟩ := reduced_cut_presentation τ hτdim m hcut hne
  have hF' (x : Y) : x ∈ F ↔ ∃ i : Fin (coverDegree u), S i (genericPoint D) = x := by
    constructor
    · intro hx
      obtain ⟨hx',t,ht⟩ := (hF x).mp hx
      let y := sq.isoPullback.hom t
      have hy : k y = x := by
        dsimp [k,y]
        rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,Iso.hom_inv_id_assoc]
        exact ht
      obtain ⟨i,hi,_⟩ := hcomp (irreducibleComponent y) (irreducibleComponent_mem_irreducibleComponents y)
      have hyr : y ∈ range (⇑(v i)) := hi.le mem_irreducibleComponent
      obtain ⟨t',ht'⟩ := hyr
      have hxS : x ∈ range (⇑(S i)) := ⟨t',by rw [Scheme.Hom.comp_apply,ht',hy]⟩
      have hxcl := (hprime i).2.le hxS
      exact ⟨i,(prime_eq_of_mem (hprime i).1 hx' hxcl).symm⟩
    · rintro ⟨i,rfl⟩
      apply (hF _).mpr
      refine ⟨(hprime i).1,?_⟩
      exact ⟨sq.isoPullback.inv (v i (genericPoint D)),rfl⟩
  have hsec (x : Y) (hx : x ∈ F) :
      ∃ s : D ⟶ Y, IsClosedImmersion s ∧ s ≫ q = 𝟙 _ ∧ s (genericPoint D) = x := by
    obtain ⟨i,hi⟩ := (hF' x).mp hx
    exact ⟨S i,hSclosed i,hS i,hi⟩
  have hcard : F.card = coverDegree u := by
    have h : F = Finset.univ.image (fun i => S i (genericPoint D)) := by
      ext x
      simp only [Finset.mem_image,Finset.mem_univ,true_and,hF']
    rw [h,Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]
  have hprojI := finite_surface_projection_formula π dim τ hτdim j hτX (primeLine z) (primeLine z)
  rw [intersection_prime π dim hz] at hprojI
  have hneg : intersection τ hτdim (j.lineMap (primeLine z)) (j.lineMap (primeLine z)) < 0 := by
    rw [hprojI]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast finite_cover_degree_pos j) hn
  have hdeg : coverDegree u ≤ 1 := by
    by_contra! hh
    obtain ⟨e',he'⟩ := ruled_generic_change p a eη heη
    have hnn := section_product_nonnegative τ hτdim δ wa q rfl e' he' F
      (fun x hx => ((hF x).mp hx).1) hsec (by omega)
    rw [intersection_iso_left τ hτdim hL,intersection_comm τ hτdim _ _,
      intersection_iso_left τ hτdim hL] at hnn
    exact hneg.not_ge hnn
  have := w.smooth
  exact degree_one_iso (normal_of_smooth ρ) u hdeg

end DML.Ramification
