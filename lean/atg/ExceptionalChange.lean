module

public import InvariantProjection

/-! On algebraically closed fibres, exceptional points ascend along
singletons. In the polarized case the periodic support theorem gives
descent as well. -/
@[expose] public noncomputable section
namespace DML.Extension
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification

variable {K F : Type} [Field K] [Field F] {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) (q : Y ⟶ Sp F) (j : Y ⟶ X) (e : Sp F ⟶ Sp K)
    (sq : IsPullback j q π e)
    (f : X ⟶ X) (hf : f ≫ π = π) (g : Y ⟶ Y) (hg : g ≫ q = q)
    (he : g ≫ j = j ≫ f)

include he in
theorem over_iterate (n : ℕ) (z : Y) : j ((⇑g)^[n] z) = (⇑f)^[n] (j z) := by
  rw [← iterate_apply,← Scheme.Hom.comp_apply,iterate_compatible j he,
    Scheme.Hom.comp_apply,iterate_apply]

variable [IsProjective π] [IsAlgClosed K]

include sq he in
theorem exceptional_up {z : Y} (h : j z ∈ exceptionalPoints f) :
    z ∈ exceptionalPoints g := by
  obtain ⟨hc,n,hn,het,hu⟩ := h
  have hcl := (fiber_finite_closed π q j e sq _ hc).2 z rfl
  have unique (w : Y) (hw : j w = j z) : w = z := by
    have h₁ : w ∈ (⇑j) ⁻¹' {j z} := hw
    have h₂ : z ∈ (⇑j) ⁻¹' {j z} := rfl
    rw [fiber_eq_singleton π q j e sq _ hc] at h₁ h₂
    exact (mem_singleton_iff.mp h₁).trans (mem_singleton_iff.mp h₂).symm
  refine ⟨hcl,n,hn,unique _ ((over_iterate j f g he n z).trans het),?_⟩
  intro w hw
  exact unique _ (hu _ ((over_iterate j f g he n w).symm.trans (congrArg j hw)))

include sq he in
theorem disjoint_down {s : Set Y} {t : Set X} (hs : s = j ⁻¹' t)
    (hd : Disjoint s (exceptionalPoints g)) : Disjoint t (exceptionalPoints f) := by
  apply Set.disjoint_left.mpr
  intro z hz hez
  obtain ⟨w,hw,_⟩ := Scheme.exists_preimage_of_isPullback sq z
    (Classical.ofNonempty : Sp F) (Subsingleton.elim ..)
  subst z
  exact Set.disjoint_left.mp hd (hs.ge hz) (exceptional_up π q j e sq f g he hez)

variable [CharZero K] [IsAlgClosed F] [AlgebraicGeometry.IsIntegral X] [Smooth π]
    (dim : topologicalKrullDim X = 2) {H : X.Line} (ha : H.IsAmple)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap H).Isomorphic (H^d))
    (y : X) (hy : Order.height y = 1)

include sq hf hg he dim ha hd hp hy

theorem exceptional_down {z : Y} (h : z ∈ exceptionalPoints g) :
    j z ∈ exceptionalPoints f := by
  obtain ⟨hc,a,hpos,hz,hu⟩ := h
  have hcl := closed_image_periodic π q j e sq f hf g hg he dim ha hd hp y hy hc hpos hz
  refine ⟨hcl,a,hpos,(over_iterate j f g he a z).symm.trans (congrArg j hz),?_⟩
  intro w hw
  have p := dynamic_square π q j e sq _ (iterate_over f π hf a) _ (iterate_over g q hg a)
    (iterate_compatible j he a)
  obtain ⟨v,hv,hg'⟩ := Scheme.exists_preimage_of_isPullback p w z ((iterate_apply f a w).trans hw)
  have hz' := hu v ((iterate_apply g a v).symm.trans hg')
  exact hv.symm.trans (congrArg j hz')

theorem exceptional_change :
    exceptionalPoints g = j ⁻¹' exceptionalPoints f := by
  ext z
  exact ⟨exceptional_down π q j e sq f hf g hg he dim ha hd hp y hy,
    exceptional_up π q j e sq f g he⟩

end DML.Extension
