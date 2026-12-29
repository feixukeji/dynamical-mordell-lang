module

public import PencilBase
public import CurveNormalization
public import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs
public import OAI.NumberTheory.Vojta.Geometry.Birational.IsomorphismLocus

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Vojta.Geometry DML.Ramification

set_option backward.isDefEq.respectTransparency false in
private theorem extend_line_from_open {K : Type} [Field K] {D : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral D] (q : D ⟶ Sp K) [IsProjective q] (h : SmoothN q 1)
    (U : D.Opens) (hx : genericPoint D ∈ U) (g : U.toScheme ⟶ source K)
    (hg : g ≫ lineBase K = U.ι ≫ q) :
    ∃ v : D ⟶ source K, v ≫ lineBase K = q ∧ U.ι ≫ v = g := by
  have := IsProjective.isProper q
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType q
  have : Nonempty U.toScheme := ⟨⟨genericPoint D,hx⟩⟩
  have := isIntegral_of_isOpenImmersion U.ι
  have : IsDominant U.ι := Opens.isDominant_ι (U.isOpen.dense ⟨_,hx⟩)
  let j : U.toScheme ⟶ D ⨯ PSpace (Fin 2) := prod.lift U.ι (g ≫ prod.snd)
  have hj : j ≫ prod.fst = U.ι := prod.lift_fst ..
  have : QuasiCompact (j ≫ prod.fst) := by rw [hj]; infer_instance
  have : QuasiCompact j := .of_comp j prod.fst
  have := isIntegral_image j
  let r : j.image ⟶ D := j.imageι ≫ prod.fst
  have hr : j.toImage ≫ r = U.ι := by
    dsimp [r]
    rw [← Category.assoc, j.toImage_imageι, hj]
  have : IsProper r := by
    dsimp [r]
    infer_instance
  have : IsSeparated r := inferInstance
  have : IsDominant j.toImage := inferInstance
  have hb : Birat r := Birat.of_dominant_section hr
  have hall (x : D) : x ∈ isoLocus r := by
    have : ValuationRing (D.presheaf.stalk x) := DML.Ramification.curve_valuation h x
    exact hb.mem_isoLocus_of_valuationRing x
  have : IsIso r := isIso_of_range_subset_isoLocus (IsPullback.of_id_fst (f := r))
    (fun _ _ => hall _)
  let v : D ⟶ source K := prod.lift q (inv r ≫ j.imageι ≫ prod.snd)
  have hv : v ≫ lineBase K = q := prod.lift_fst ..
  have hr' : U.ι ≫ inv r = j.toImage := by
    rw [← hr, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  refine ⟨v,hv,?_⟩
  apply prod.hom_ext
  · change (U.ι ≫ v) ≫ prod.fst = g ≫ prod.fst
    rw [Category.assoc, hv, ← hg]
  · change (U.ι ≫ v) ≫ prod.snd = g ≫ prod.snd
    rw [Category.assoc, show v ≫ prod.snd = _ from prod.lift_snd ..,
      ← Category.assoc, hr', ← Category.assoc, j.toImage_imageι]
    exact prod.lift_snd ..

set_option backward.isDefEq.respectTransparency false in
theorem extend_projection {K : Type} [Field K] {D : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral D] (q : D ⟶ Sp K) [IsProjective q] (h : SmoothN q 1)
    {p : space K} {hc : IsClosed {p}} (ρ : Projection hc) (ν : D ⟶ space K)
    (hν : ν ≫ base K = q) (hn : ν (genericPoint D) ≠ p) :
    ∃ v : D ⟶ source K, v ≫ lineBase K = q ∧
      ∀ x : D, ∀ z : (punctured hc).toScheme, ν x = (punctured hc).ι z → v x = ρ.map z := by
  let U : D.Opens := ν ⁻¹ᵁ punctured hc
  have hx : genericPoint D ∈ U := hn
  have hs : Set.range (U.ι ≫ ν) ⊆ Set.range (punctured hc).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact x.property
  let a := IsOpenImmersion.lift (punctured hc).ι (U.ι ≫ ν) hs
  have ha : a ≫ (punctured hc).ι = U.ι ≫ ν := IsOpenImmersion.lift_fac ..
  let g := a ≫ ρ.map
  have hg : g ≫ lineBase K = U.ι ≫ q := by
    dsimp [g]
    rw [Category.assoc, ρ.over, puncturedBase, ← Category.assoc, ha, Category.assoc, hν]
  obtain ⟨v,hv,he⟩ := extend_line_from_open q h U hx g hg
  refine ⟨v,hv,?_⟩
  intro x z heq
  have hx' : x ∈ U := by
    change ν x ∈ punctured hc
    rw [heq]
    exact z.property
  let t : U.toScheme := ⟨x,hx'⟩
  have ht : a t = z := by
    apply (punctured hc).ι.isEmbedding.injective
    rw [← Scheme.Hom.comp_apply, ha, Scheme.Hom.comp_apply]
    exact heq
  have hh := congrArg (fun w : U.toScheme ⟶ source K => w t) he
  change v x = ρ.map z
  simpa only [Scheme.Hom.comp_apply, g, ht, show U.ι t = x from rfl] using hh

end DML.ProjectivePlane
