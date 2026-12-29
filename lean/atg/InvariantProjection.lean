module

public import GeometricSquare
public import FixedSupport

/-! Across an arbitrary extension of algebraically closed fields, finite
totally invariant point sets project to finite totally invariant point sets.
Closedness of their images uses the polarization. -/
@[expose] public noncomputable section
namespace DML.Extension
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification

variable {K F : Type} [Field K] [Field F] {X Y : Scheme.{0}}
    (π : X ⟶ Sp K) (q : Y ⟶ Sp F) (j : Y ⟶ X) (e : Sp F ⟶ Sp K)
    (sq : IsPullback j q π e) (f : X ⟶ X) (hf : f ≫ π = π)
    (g : Y ⟶ Y) (hg : g ≫ q = q) (he : g ≫ j = j ≫ f)

include sq hf hg he in
theorem image_invariant {S : Set Y} (h : (⇑g) ⁻¹' S = S) :
    (⇑f) ⁻¹' (j '' S) = j '' S := by
  have p := dynamic_square π q j e sq f hf g hg he
  ext z
  constructor
  · rintro ⟨y,hy,hyz⟩
    obtain ⟨u,hu,hg'⟩ := Scheme.exists_preimage_of_isPullback p z y hyz.symm
    exact ⟨u,h.le (show g u ∈ S from hg'.symm ▸ hy),hu⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨g y,h.ge hy,by rw [← Scheme.Hom.comp_apply,he,Scheme.Hom.comp_apply]⟩

variable [CharZero K] [IsAlgClosed K] [IsAlgClosed F]
    [AlgebraicGeometry.IsIntegral X] [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) {H : X.Line} (ha : H.IsAmple)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap H).Isomorphic (H^d))
    (y : X) (hy : Order.height y = 1)

include sq hf hg he dim ha hd hp hy

theorem closed_image_periodic {z : Y} (hz : IsClosed {z})
    {a : ℕ} (ha' : 0 < a) (hep : (⇑g)^[a] z = z) : IsClosed {j z} := by
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have := IsProjective.isProper q
  let u := pointOfClosedPoint q z hz
  have hu : u ≫ q = 𝟙 _ := pointOfClosedPoint_comp ..
  let v := u ≫ j
  have heu : u ≫ morphismIterate g a = u := by
    apply equal_on_sections q _ _ _ hu (Classical.ofNonempty : Sp F)
    · rw [Scheme.Hom.comp_apply,pointOfClosedPoint_apply,iterate_apply,hep]
    · rw [Category.assoc,iterate_over g q hg,hu]
  have hv : v ≫ morphismIterate f a = v := by
    unfold v
    rw [Category.assoc,← iterate_compatible j he,← Category.assoc,heu]
  have hc := fixed_support_closed π dim (morphismIterate f a) (iterate_over f π hf a)
    ha (one_lt_pow₀ hd ha'.ne') (polarized_iterate f hp a) y hy v hv
  have hz' : (⟨v⟩ : X.pt F).support = j z := by
    change (u ≫ j) (show Sp F from IsLocalRing.closedPoint F) = j z
    rw [Scheme.Hom.comp_apply,pointOfClosedPoint_apply]
  rwa [hz'] at hc

theorem finite_projection [AlgebraicGeometry.Surjective f]
    (h : HasFiniteSet g) : HasFiniteSet f := by
  obtain ⟨S,hfin,hne,hcl,hinv⟩ := h
  have : AlgebraicGeometry.Surjective g := MorphismProperty.of_isPullback
    (dynamic_square π q j e sq f hf g hg he) (inferInstance : AlgebraicGeometry.Surjective f)
  refine ⟨j '' S,hfin.image j,hne.image j,?_,image_invariant π q j e sq f hf g hg he hinv⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨a,ha',hep,_⟩ := finite_invariant_cycle g g.surjective hfin
    (fun w => Set.ext_iff.mp hinv w) hz
  exact closed_image_periodic π q j e sq f hf g hg he dim ha hd hp y hy (hcl z hz) ha' hep

end DML.Extension
