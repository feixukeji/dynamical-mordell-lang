module

public import ExtensionEquivalence

/-! To descend from one extension to all others, take a residue
field of the fibre product of the two field spectra. -/
@[expose] public section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Vojta.Geometry Extension

variable {K L : Type} [Field K] [Field L] {X Y : Scheme.{0}}
    {π : X ⟶ Sp K} {q : Y ⟶ Sp L} {j : Y ⟶ X} {e : Sp L ⟶ Sp K}
    {f : X ⟶ X} {g : Y ⟶ Y} (hf : f ≫ π = π)
    (sq : IsPullback j q π e) (hg : g ≫ q = q) (he : g ≫ j = j ≫ f)

include hf sq hg he

theorem FieldDML.descend (h : FieldDML q g hg) : FieldDML π f hf := by
  apply FieldDML.of_extension
  intro M _ u
  obtain ⟨z,_,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := u) (g := e)
    (Classical.ofNonempty : Sp M) (Classical.ofNonempty : Sp L) (Subsingleton.elim ..)
  let Z : Scheme.{0} := pullback u e
  let F := Z.residueField z
  let v : Sp F ⟶ Z := Z.fromSpecResidueField z
  let b := v ≫ pullback.fst u e
  let a := v ≫ pullback.snd u e
  have ha : a ≫ e = b ≫ u := by
    unfold a b
    rw [Category.assoc,Category.assoc,pullback.condition]
  let t := a ≫ e
  apply scheme_tower π f hf u t b ha.symm
  let i := pullback.fst π t
  let r := pullback.snd π t
  let k := sq.lift i (r ≫ a) (by rw [Category.assoc r a e]; exact pullback.condition)
  have hi : k ≫ j = i := sq.lift_fst ..
  have hr : k ≫ q = r ≫ a := sq.lift_snd ..
  have hb : IsPullback k r q a := IsPullback.of_right (by rw [hi]; exact .of_hasPullback ..) hr sq
  have hc : baseMap π f hf t ≫ k = k ≫ g := by
    apply sq.hom_ext
    · rw [Category.assoc,hi,Category.assoc,he,← Category.assoc,hi]
      exact (square π f hf t).w.symm
    · rw [Category.assoc,hr,Category.assoc,hg,hr,← Category.assoc,show baseMap π f hf t ≫ r = r from
        over π f hf t]
  exact FieldDML.scheme_change hb (over π f hf t) hc h

theorem field_change_iff : FieldDML q g hg ↔ FieldDML π f hf :=
  ⟨FieldDML.descend hf sq hg he,FieldDML.ascend sq hg he⟩

end DML
