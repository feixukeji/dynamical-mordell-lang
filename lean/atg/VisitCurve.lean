module

public import Remaining
public import OAI.NumberTheory.Vojta.Geometry.Scheme.GeometricIntegrality

/-! The closed curves on the backward chain carry reduced integral
subscheme structures. A rational starting point gives dense rational
points on each of them. -/
@[expose] public section
namespace DML
open AlgebraicGeometry CategoryTheory TopologicalSpace Set Order Filter
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Vojta.Geometry

theorem lift_field_point {K : Type} [Field K] {X : Scheme.{0}}
    (u : Sp K ⟶ X) (Z : Closeds X) (hu : range u ⊆ Z) :
    ∃ w : Sp K ⟶ (vanishingIdeal Z).subscheme, w ≫ (vanishingIdeal Z).subschemeι = u := by
  have h : vanishingIdeal Z ≤ u.ker := by
    rw [← Scheme.IdealSheafData.map_bot,← Scheme.nilradical_eq_bot,← vanishingIdeal_top,map_vanishingIdeal]
    apply vanishingIdeal_antimono
    apply Closeds.closure_le.mpr
    exact (image_subset_range _ _).trans hu
  have he : (vanishingIdeal Z).subschemeι.ker ≤ u.ker := by rw [ker_subschemeι]; exact h
  exact ⟨_,IsClosedImmersion.lift_fac _ _ he⟩

theorem dimension_upper {X Y : Scheme.{0}} (j : Y ⟶ X) [IsClosedImmersion j]
    (Z : IrreducibleCloseds X) (he : range j = (Z : Set X)) :
    topologicalKrullDim Y ≤ (height Z : WithBot ℕ∞) := by
  rw [topologicalKrullDim,krullDim_eq_iSup_height]
  refine iSup_le fun B => WithBot.coe_le_coe.mpr ?_
  have sm := IrreducibleCloseds.map_strictMono_of_isInducing j.isEmbedding.isInducing
  refine (height_le_height_apply_of_strictMono _ sm B).trans (height_mono ?_)
  exact closure_minimal ((image_subset_range _ _).trans he.le) Z.isClosed

namespace Candidate
variable {K : Type} [Field K] [CharZero K] (c : Candidate K)

theorem orbit_sections (u : sectionsOf c.π) (z : Sp K) (hx : u.val z = c.x)
    (n : ℕ) : ∃ s : sectionsOf c.π, s.val z = (⇑c.f)^[n] c.x := by
  refine ⟨⟨u.val ≫ morphismIterate c.f n,by rw [Category.assoc,iterate_over c.f c.π c.over,
    u.property]⟩,?_⟩
  exact (Scheme.Hom.comp_apply _ _ _).trans (by rw [iterate_apply,hx])

theorem visit_curve (u : sectionsOf c.π) (z : Sp K) (hx : u.val z = c.x)
    (i : ℕ) : ∃ (C : Scheme.{0}) (j : C ⟶ c.X), IsClosedImmersion j ∧
      range j = (c.chain.layer i).carrier ∧ AlgebraicGeometry.IsIntegral C ∧
      IsQuasiProjective (j ≫ c.π) ∧ GeometricallyIntegral (j ≫ c.π) ∧
      topologicalKrullDim C = 1 ∧
      ∀ n : ℕ, (⇑c.f)^[n] c.x ∈ (c.chain.layer i).carrier →
        ∃ w : sectionsOf (j ≫ c.π), j (w.val z) = (⇑c.f)^[n] c.x := by
  let A := c.chain.layer i
  let Z : Closeds c.X := ⟨A.carrier,A.minimal.closed⟩
  let C := (vanishingIdeal Z).subscheme
  let j : C ⟶ c.X := (vanishingIdeal Z).subschemeι
  have hr : range j = A.carrier := (range_subschemeι _).trans (coe_support_vanishingIdeal Z)
  have hC : AlgebraicGeometry.IsIntegral C := integral_support Z A.minimal.irreducible
  have hq := IsQuasiProjective.of_isImmersion j
  have hqp : IsQuasiProjective (j ≫ c.π) := inferInstance
  have lift (n : ℕ) (hn : (⇑c.f)^[n] c.x ∈ A.carrier) :
      ∃ w : sectionsOf (j ≫ c.π), j (w.val z) = (⇑c.f)^[n] c.x := by
    obtain ⟨s,hs⟩ := c.orbit_sections u z hx n
    have hsub : range s.val ⊆ Z := by
      rintro _ ⟨b,rfl⟩
      rw [Subsingleton.elim b z,hs]
      exact hn
    obtain ⟨w,hw⟩ := lift_field_point s.val Z hsub
    change w ≫ j = s.val at hw
    exact ⟨⟨w,by rw [← Category.assoc,hw,s.property]⟩,
      (Scheme.Hom.comp_apply w j z).symm.trans (by rw [hw,hs])⟩
  have hdense : Dense {y : C | ∃ s : Sp K ⟶ C, s ≫ j ≫ c.π = 𝟙 _ ∧ y ∈ range s} := by
    let B := {y : C | ∃ s : Sp K ⟶ C, s ≫ j ≫ c.π = 𝟙 _ ∧ y ∈ range s}
    have sub : A.carrier ⊆ j '' closure B := by
      apply A.minimal.small _ (j.isClosedMap _ isClosed_closure)
        ((image_subset_range _ _).trans hr.le)
      apply A.minimal.hits.mono
      intro n hn
      obtain ⟨w,hw⟩ := lift n hn
      exact ⟨_,subset_closure ⟨w.val,w.property,z,rfl⟩,hw⟩
    intro y
    obtain ⟨w,hw,he⟩ := sub (hr.le (mem_range_self y))
    exact (j.injective he) ▸ hw
  have hg := geom_integral_of_dense (j ≫ c.π) hdense
  have dim : topologicalKrullDim C = 1 := by
    have upper := dimension_upper j A.closed hr
    rw [c.curves i] at upper
    refine le_antisymm upper ?_
    obtain ⟨n,hn⟩ := A.minimal.hits.exists
    obtain ⟨m,hm,hmem⟩ := frequently_atTop.mp A.minimal.hits (n+1)
    obtain ⟨a,ha⟩ := lift n hn
    obtain ⟨b,hb⟩ := lift m hmem
    have ne : a.val z ≠ b.val z := fun he => (show n ≠ m by omega)
      (c.distinct (ha.symm.trans ((congrArg j he).trans hb)))
    have sep := IsQuasiProjective.isSeparated (j ≫ c.π)
    have ha' : IsClosedImmersion (a.val ≫ j ≫ c.π) := by rw [a.property]; infer_instance
    have := IsClosedImmersion.of_comp a.val (j ≫ c.π)
    let B : IrreducibleCloseds C := ⟨_,(IrreducibleSpace.isIrreducible_univ _).image
      a.val a.val.continuous.continuousOn,a.val.isClosedMap _ isClosed_univ⟩
    let T : IrreducibleCloseds C := ⟨univ,IrreducibleSpace.isIrreducible_univ C,isClosed_univ⟩
    have lt : B < T := by
      refine lt_of_le_not_ge (show B ≤ T from subset_univ _) ?_
      intro h
      obtain ⟨w,_,he⟩ := h (show b.val z ∈ T from trivial)
      exact ne ((congrArg a.val (Subsingleton.elim z w)).trans he)
    exact le_trans (show (1 : WithBot ℕ∞) ≤ ↑(height T) from WithBot.coe_le_coe.mpr
      ((le_add_self : 1 ≤ height B + 1).trans (height_add_one_le lt))) (height_le_krullDim T)
  exact ⟨C,j,inferInstance,hr,hC,hqp,hg,dim,lift⟩

end Candidate
end DML
