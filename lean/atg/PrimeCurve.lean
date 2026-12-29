module

public import GeometricFiberBound

/-! The reduced curve at a height-one point, its degree in an ambient
polarization, and the induced morphism to its next image curve. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Order TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {X : Scheme.{0}} (x : X)

abbrev locus := (vanishingIdeal (Closeds.closure {x})).subscheme
abbrev incl : locus x ⟶ X := (vanishingIdeal (Closeds.closure {x})).subschemeι

theorem locus_range : range (incl x) = closure {x} :=
  (range_subschemeι _).trans (coe_support_vanishingIdeal _)

theorem locus_generic : incl x (genericPoint (locus x)) = x := by
  have h := (genericPoint_spec (locus x)).image (incl x).continuous
  rw [image_univ,locus_range,isClosed_closure.closure_eq] at h
  exact h.eq (show IsGenericPoint x (closure {x}) from rfl)

theorem locus_dim (hx : height x = 1) : topologicalKrullDim (locus x) = 1 := by
  rw [Scheme.dim_eq_height (x := genericPoint (locus x)) (fun y => genericPoint_specializes y),
    ← (incl x).height_of_isClosedImmersion,locus_generic,hx,WithBot.coe_one]

theorem lift_locus {Ω : Type} [Field Ω] (w : X.pt Ω) (hw : w.support = x) :
    ∃ b : (locus x).pt Ω, (incl x).pt b = w := by
  have hs : range w.hom ⊆ closure {x} := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (show Sp Ω from IsLocalRing.closedPoint Ω)]
    exact subset_closure (show w.support = x from hw)
  obtain ⟨b,hb⟩ := lift_field_point w.hom (Closeds.closure {x}) hs
  exact ⟨⟨b⟩,Scheme.pt.ext hb⟩

theorem between (f : X ⟶ X) [IsFinite f] :
    ∃ g : locus x ⟶ locus (f x), IsFinite g ∧ IsDominant g ∧
      g ≫ incl (f x) = incl x ≫ f := by
  let I := vanishingIdeal (Closeds.closure {x})
  let J := vanishingIdeal (Closeds.closure {f x})
  have h : J ≤ I.map f := by
    unfold I J
    rw [map_vanishingIdeal]
    apply vanishingIdeal_antimono
    apply Closeds.closure_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr hy).map f.continuous)
  let g := subschemeMap I J f h
  have he : g ≫ incl (f x) = incl x ≫ f := subschemeMap_subschemeι I J f h
  have : IsFinite (g ≫ incl (f x)) := by rw [he]; infer_instance
  refine ⟨g,IsFinite.of_comp g (incl (f x)),⟨?_⟩,he⟩
  have hg : g (genericPoint (locus x)) = genericPoint (locus (f x)) := by
    apply (incl (f x)).isEmbedding.injective
    rw [← Scheme.Hom.comp_apply,he,Scheme.Hom.comp_apply,locus_generic,locus_generic]
  intro y
  exact (genericPoint_specializes y).mem_closed isClosed_closure (subset_closure ⟨_,hg⟩)

def weight (H : X.Line) (z : X) : ℤ := degree ((incl z).lineMap H)

theorem weight_pos {k : Type} [Field k] [IsAlgClosed k] (π : X ⟶ Sp k)
    [IsProjective π] (hx : height x = 1) {H : X.Line} (ha : H.IsAmple) :
    0 < weight H x := by
  have := IsProjective.of_isClosedImmersion (incl x)
  have := IsProjective.comp (incl x) π
  let C := locus x
  let L := (incl x).lineMap H
  have hL := ha.pull_affine (incl x)
  let z := genericPoint C
  have : ∃ y : C, ¬ y ⤳ z := by
    by_contra! h
    have he := Scheme.dim_eq_height (x := z) (fun y => genericPoint_specializes y)
    have hm : IsMin z := fun y _ => h y
    rw [height_eq_zero.mpr hm,WithBot.coe_zero,locus_dim x hx] at he
    exact one_ne_zero he
  obtain ⟨y,hy⟩ := this
  let U : C.Opens := ⟨(closure {y})ᶜ,isClosed_closure.isOpen_compl⟩
  have hz : z ∈ U := fun h => hy (specializes_iff_mem_closure.mpr h)
  obtain ⟨n,_,s,hs,hu,_,hle⟩ := hL.exists_unitOpen_le hz
  have hne : s ≠ 0 := fun he => (hs.mem_unitOpen.mp hu).ne_zero (congrFun he z)
  have hu' : ¬ IsUnit (s y) := fun h => hle (hs.mem_unitOpen.mpr h) (subset_closure rfl)
  have hp := (finiteZeros (incl x ≫ π) (locus_dim x hx).le hs hne).pos y hu'
  have he := degree_eq_zeros (incl x ≫ π) (locus_dim x hx) hs hne
  rw [Numeric.power_degree (incl x ≫ π) (locus_dim x hx)] at he
  have pos : 0 < (n : ℤ) * degree L := by rw [he]; exact_mod_cast hp
  exact pos_of_mul_pos_right pos (Int.natCast_nonneg _)

end DML.Ramification
