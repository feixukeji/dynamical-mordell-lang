module

public import GeometricDescent
public import AttractionChange

/-! Field DML is unchanged under extensions of the ground field.
The point over a further field may be read as a scheme point by
passing to its residue field. -/
@[expose] public section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Vojta.Geometry Extension

variable {K L : Type} [Field K] [Field L] {X Y : Scheme.{0}}
    {π : X ⟶ Sp K} {q : Y ⟶ Sp L} {j : Y ⟶ X} {e : Sp L ⟶ Sp K}
    {f : X ⟶ X} {g : Y ⟶ Y} {hf : f ≫ π = π}
    (sq : IsPullback j q π e) (hg : g ≫ q = q) (he : g ≫ j = j ≫ f)

include sq hg he in
theorem FieldDML.scheme_change (h : FieldDML π f hf) : SchemeDML g := by
  intro y T ht
  let M := Y.residueField y
  let v : Sp M ⟶ Y := Y.fromSpecResidueField y
  let P := v ≫ j
  let i := pullback.fst π (P ≫ π)
  let r := pullback.snd π (P ≫ π)
  let a := sq.lift i (r ≫ v ≫ q) (by
    rw [Category.assoc r _ e,Category.assoc v q e,← sq.w,← Category.assoc v j π]
    exact pullback.condition)
  have ha : a ≫ j = i := sq.lift_fst ..
  have hr : a ≫ q = r ≫ v ≫ q := sq.lift_snd ..
  have hv (n : ℕ) : iteratePoint π f hf P n ≫ a = v ≫ morphismIterate g n := by
    apply sq.hom_ext
    · rw [Category.assoc _ a j,ha,Category.assoc v _ j,Ramification.iterate_compatible j he,← Category.assoc v j _]
      exact pullback.lift_fst ..
    · rw [Category.assoc _ a q,hr,← Category.assoc _ r _,Category.assoc v _ q,iterate_over g q hg]
      unfold iteratePoint r
      rw [pullback.lift_snd,Category.id_comp]
  let z : Sp M := Classical.ofNonempty
  have hv' (n : ℕ) : iteratePoint π f hf P n z ∈ (⇑a) ⁻¹' T ↔ (⇑g)^[n] y ∈ T := by
    rw [mem_preimage,← Scheme.Hom.comp_apply,hv,Scheme.Hom.comp_apply,iterate_apply,
      show v z = y from Y.fromSpecResidueField_apply y z]
  have h' := h M P z _ (ht.preimage a.continuous)
  simp only [hv'] at h'
  exact h'

include sq hg he in
theorem FieldDML.ascend (h : FieldDML π f hf) : FieldDML q g hg := by
  apply FieldDML.of_extension
  intro F _ b
  have sq' : IsPullback (pullback.fst q b) (pullback.snd q b) q b := .of_hasPullback ..
  exact FieldDML.scheme_change (sq'.paste_horiz sq) (over q g hg b)
    (by rw [← Category.assoc,← (square q g hg b).w,Category.assoc,he,Category.assoc]) h

theorem field_iff_all_changes :
    FieldDML π f hf ↔ ∀ (F : Type) [Field F] (b : Sp F ⟶ Sp K), SchemeDML (baseMap π f hf b) :=
  ⟨fun h _ _ b => FieldDML.scheme_change (.of_hasPullback ..) (over π f hf b)
    (square π f hf b).w.symm h,FieldDML.of_extension π f hf⟩

end DML
