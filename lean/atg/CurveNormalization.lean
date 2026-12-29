module

public import SplitDegree
public import OAI.NumberTheory.Vojta.Geometry.Birational.ResolutionTransport
public import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs

/-! Normalize each image curve and lift the maps. The lift through
a finite birational map is obtained by taking the graph closure and
using that every smooth curve stalk is a valuation ring. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Order IsLocalRing
open OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {X A B C : Scheme.{0}}

theorem curve_valuation [AlgebraicGeometry.IsIntegral A] {p : A ⟶ Sp K} (a : SmoothN p 1) (x : A) :
    ValuationRing (A.Os x) := by
  have := a.smooth
  have := p.isRegularLocalRing x
  have := p.isDomain_os x
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (A.Os x)).out 6 2).mp
  have e := p.rdim_eq x
  rw [a.rdim,Scheme.coheight_of_regular] at e
  have h : (embeddingDim (A.Os x) : ℕ∞) ≤ ↑(1:ℕ) := le_add_self.trans e.ge
  exact_mod_cast h

theorem lift_normalization [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B]
    [AlgebraicGeometry.IsIntegral C] {p : A ⟶ Sp K} (a : SmoothN p 1)
    (j : C ⟶ B) [IsFinite j] (hj : Birat j) (f : A ⟶ B) [IsFinite f] [IsDominant f] :
    ∃ u : A ⟶ C, IsFinite u ∧ IsDominant u ∧ u ≫ j = f := by
  have := a.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := hj.isDominant
  obtain ⟨D,b,g,_,_,hb,he⟩ := exists_birat_lift j f
    ⟨genericPoint A,by rw [f.genericPoint_map]; exact hj.genericPoint_mem_isoLocus⟩
  have : IsIso b := isIso_of_range_subset_isoLocus .of_id_fst (by
    intro x _
    have : ValuationRing (A.presheaf.stalk x) := curve_valuation a x
    exact hb.mem_isoLocus_of_valuationRing x)
  let u := inv b ≫ g
  have h : u ≫ j = f := by unfold u; rw [Category.assoc,he,IsIso.inv_hom_id_assoc]
  have : IsFinite (u ≫ j) := by rw [h]; infer_instance
  exact ⟨u,IsFinite.of_comp u j,dominant_factor u j f h,h⟩

structure CurveModel (π : X ⟶ Sp K) (x : X) where
  C : Scheme.{0}
  [integral : AlgebraicGeometry.IsIntegral C]
  j : C ⟶ locus x
  [finite : IsFinite j]
  birat : Birat j
  [projective : IsProjective ((j ≫ incl x) ≫ π)]
  smooth : SmoothN ((j ≫ incl x) ≫ π) 1

attribute [instance] CurveModel.integral CurveModel.finite CurveModel.projective

namespace CurveModel

variable {π : X ⟶ Sp K} {x y : X}

abbrev map (c : CurveModel π x) : c.C ⟶ X := c.j ≫ incl x

theorem generic (c : CurveModel π x) : c.map (genericPoint c.C) = x := by
  have := c.birat.isDominant
  rw [map,Scheme.Hom.comp_apply,c.j.genericPoint_map,locus_generic]

theorem exists_model [CharZero K] (π : X ⟶ Sp K) [IsProjective π]
    (x : X) (hx : height x = 1) : Nonempty (CurveModel π x) := by
  have := IsProjective.of_isClosedImmersion (incl x)
  have := IsProjective.comp (incl x) π
  obtain ⟨D,_,j,_,hj,proj,sm⟩ := normalize_curve (incl x ≫ π) (locus_dim x hx)
  rw [← Category.assoc] at proj sm
  exact ⟨⟨D,j,hj,sm⟩⟩

theorem next (c : CurveModel π x) (e : CurveModel π y) (f : X ⟶ X) [IsFinite f]
    (h : f x = y) :
    ∃ u : c.C ⟶ e.C, IsFinite u ∧ IsDominant u ∧ u ≫ e.map = c.map ≫ f := by
  subst y
  obtain ⟨g,_,_,hg⟩ := between x f
  have := c.birat.isDominant
  obtain ⟨u,hu,hd,he⟩ := lift_normalization c.smooth e.j e.birat (c.j ≫ g)
  exact ⟨u,hu,hd,by rw [map,map,← Category.assoc,he,Category.assoc,hg,Category.assoc]⟩

end CurveModel
end DML.Ramification
