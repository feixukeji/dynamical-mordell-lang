import LineTowerPolarized
import ExtensionEquivalence

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem line_dynamic_square {E K : Type} [Field E] [Field K]
    (a : Sp K ⟶ Sp E) (f : source K ⟶ source K) (g : source E ⟶ source E)
    (hf : f ≫ lineBase K = lineBase K) (hg : g ≫ lineBase E = lineBase E)
    (he : f ≫ dropLine a = dropLine a ≫ g) :
    IsPullback f (dropLine a) (dropLine a) g := by
  let j := dropLine a
  have sq : IsPullback j (lineBase K) (lineBase E) a := lineSquare a
  have hj : j ≫ lineBase E = lineBase K ≫ a := sq.w
  refine .mk' he ?_ ?_
  · intro T u v h₁ h₂
    apply sq.hom_ext
    · exact h₂
    · have hh := congrArg (fun z => z ≫ lineBase K) h₁
      simpa only [Category.assoc, hf] using hh
  · intro T u v h
    have hv : v ≫ lineBase E = (u ≫ lineBase K) ≫ a := by
      rw [Category.assoc, ← hj, ← Category.assoc, h, Category.assoc, hg]
    let l := sq.lift v (u ≫ lineBase K) hv
    have hl : l ≫ j = v := sq.lift_fst ..
    have hl' : l ≫ lineBase K = u ≫ lineBase K := sq.lift_snd ..
    refine ⟨l,?_,hl⟩
    apply sq.hom_ext
    · rw [Category.assoc, he, ← Category.assoc, hl]
      exact h.symm
    · rw [Category.assoc, hf, hl']

theorem line_field_dml_change_iff {E K : Type} [Field E] [Field K]
    (a : Sp K ⟶ Sp E) (f : source K ⟶ source K) (g : source E ⟶ source E)
    (hf : f ≫ lineBase K = lineBase K) (hg : g ≫ lineBase E = lineBase E)
    (he : f ≫ dropLine a = dropLine a ≫ g) :
    DML.FieldDML (lineBase K) f hf ↔ DML.FieldDML (lineBase E) g hg :=
  DML.field_change_iff hg (lineSquare a) hf he

end DML.ProjectivePlane
