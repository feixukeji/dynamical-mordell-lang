import P1SquareMap
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem p1_iso_of_line_iso {K : Type} [Field K] [CharZero K]
    (u : source K ⟶ source K) (hu : u ≫ lineBase K = lineBase K)
    (hO : (u.lineMap (lineBundle K)).Isomorphic (lineBundle K)) : IsIso u := by
  classical
  let F := AlgebraicClosure K
  let a : Sp F ⟶ Sp K := Sp.map (algebraMap K F)
  let j : source F ⟶ source K := prod.lift (lineBase F ≫ a) prod.snd
  have hj₁ : j ≫ lineBase K = lineBase F ≫ a := prod.lift_fst ..
  have hj₂ : j ≫ (prod.snd : source K ⟶ PSpace (Fin 2)) = prod.snd := prod.lift_snd ..
  have hj : IsPullback j (lineBase F) (lineBase K) a := by
    refine .mk' hj₁ ?_ ?_
    · intro T f g hf hg
      apply prod.hom_ext
      · exact hg
      · have hh := congrArg (fun v => v ≫ (prod.snd : source K ⟶ PSpace (Fin 2))) hf
        simpa only [Category.assoc, hj₂] using hh
    · intro T f g h
      let t : T ⟶ source F := prod.lift g (f ≫ prod.snd)
      refine ⟨t,?_,?_⟩
      · apply prod.hom_ext
        · rw [Category.assoc, hj₁, ← Category.assoc]
          simpa only [t, prod.lift_fst] using h.symm
        · simp only [Category.assoc, hj₂, t, prod.lift_snd]
      · exact prod.lift_fst ..
  let v : source F ⟶ source F := prod.lift (lineBase F) (j ≫ u ≫ prod.snd)
  have hv₁ : v ≫ lineBase F = lineBase F := prod.lift_fst ..
  have hv₂ : v ≫ (prod.snd : source F ⟶ PSpace (Fin 2)) = j ≫ u ≫ prod.snd :=
    prod.lift_snd ..
  have hvj : v ≫ j = j ≫ u := by
    apply prod.hom_ext
    · rw [Category.assoc, hj₁, ← Category.assoc, hv₁, Category.assoc, hu, hj₁]
    · rw [Category.assoc, hj₂, Category.assoc, hv₂]
  have hsquare : IsPullback v j j u := by
    refine .mk' hvj ?_ ?_
    · intro T f g hf hg
      apply prod.hom_ext
      · have hh := congrArg (fun w => w ≫ lineBase F) hf
        simpa only [Category.assoc, hv₁] using hh
      · have hh := congrArg (fun w => w ≫ (prod.snd : source K ⟶ PSpace (Fin 2))) hg
        simpa only [Category.assoc, hj₂] using hh
    · intro T f g h
      let t : T ⟶ source F := prod.lift
        (f ≫ lineBase F) (g ≫ (prod.snd : source K ⟶ PSpace (Fin 2)))
      have htj : t ≫ j = g := by
        apply prod.hom_ext
        · change (t ≫ j) ≫ lineBase K = g ≫ lineBase K
          rw [Category.assoc, hj₁, ← Category.assoc]
          have he := congrArg (fun w => w ≫ lineBase K) h
          simp only [Category.assoc, hu] at he
          rw [show t ≫ lineBase F = f ≫ lineBase F from prod.lift_fst ..,
            Category.assoc, ← hj₁]
          exact he
        · simp only [Category.assoc, hj₂, t, prod.lift_snd]
      refine ⟨t,?_,htj⟩
      apply prod.hom_ext
      · change (t ≫ v) ≫ lineBase F = f ≫ lineBase F
        rw [Category.assoc, hv₁]
        exact prod.lift_fst ..
      · rw [Category.assoc, hv₂, ← Category.assoc, htj]
        have hh := congrArg (fun w => w ≫ (prod.snd : source K ⟶ PSpace (Fin 2))) h
        simpa only [Category.assoc, hj₂] using hh.symm
  have hvO : (v.lineMap (lineBundle F)).Isomorphic (lineBundle F) := by
    have he : j.lineMap (lineBundle K) = lineBundle F := by
      change j.lineMap (PSpace.relO1 (Sp K) (Fin 2)) = _
      rw [PSpace.lineMap_relO1, hj₂]
    have hv' : v.lineMap (lineBundle F) = j.lineMap (u.lineMap (lineBundle K)) := by
      rw [← he, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, hvj,
        Scheme.Hom.comp_lineMap]
      rfl
    have hh := hO.pull j
    rw [← hv', he] at hh
    exact hh
  have : IsIso v := direction_iso v hv₁
    ((degree_congr (lineBase F) (Line.source_dim F) hvO).trans (degree_relO1_line F))
  have : Surjective a := inferInstance
  have : Flat a := inferInstance
  have : QuasiCompact a := inferInstance
  have : Surjective j := MorphismProperty.of_isPullback hj.flip (inferInstance : Surjective a)
  have : Flat j := MorphismProperty.of_isPullback hj.flip (inferInstance : Flat a)
  have : QuasiCompact j := MorphismProperty.of_isPullback hj.flip (inferInstance : QuasiCompact a)
  exact MorphismProperty.isomorphisms.iff u |>.mp
    (MorphismProperty.of_isPullback_of_descendsAlong
      (P := MorphismProperty.isomorphisms _) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      hsquare ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
      (MorphismProperty.isomorphisms.iff v |>.mpr inferInstance))

end DML.ProjectivePlane
