import CriticalDescent
import CanonicalOpen
import Postcritical

/-! Descent of the non-dense postcritical locus. Projectivity and
finite generation of the field are not required. -/
noncomputable section
namespace DML.Critical
open AlgebraicGeometry CategoryTheory Set Function TopologicalSpace
open OAI.NumberTheory.Transcendence.Spread OAI.NumberTheory.Vojta.Geometry

private theorem flat_field (E L : Type) [Field E] [Field L] [Algebra E L] :
    Flat (Sp.map (algebraMap E L)) :=
  Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)

theorem rational {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [IrreducibleSpace X] (π : X ⟶ Sp K) [IsQuasiProjective π] [Smooth π]
    (hd : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (hc : Confined X f) (u : sectionsOf π) (z : Sp K)
    (Y : Set X) (hy : IsClosed Y) : Visits f (u.val z) Y := by
  classical
  obtain ⟨T,ht,hn,hm,hs⟩ := hc
  have := qp_noetherian π
  have := IsQuasiProjective.isSeparated π
  have : QuasiCompact π := IsQuasiProjective.quasiCompact
  let S := (RingTower.alg ℚ K).spec
  have : IsFP (show X ⟶ S.obj ⊤ from π) := (⟨⟩ : IsFP π)
  have : IsQuasiProjective (show X ⟶ S.obj ⊤ from π) := inferInstanceAs (IsQuasiProjective π)
  have : Smooth (show X ⟶ S.obj ⊤ from π) := inferInstanceAs (Smooth π)
  obtain ⟨i,hi,stage⟩ := (descend_critical S π f hf u ht hy).exists_stage
  lift i to Finset K using hi
  let F := IntermediateField.adjoin ℚ (i : Set K)
  let a := Sp.map (algebraMap F K)
  obtain ⟨Z,q,j,g,v,B,E,hq,hsm,sq,hg,he,hv,hb,hY,hE,hT,hgc⟩ :
      ∃ (Z : Scheme.{0}) (q : Z ⟶ Sp F) (j : X ⟶ Z)
        (g : Z ⟶ Z) (v : sectionsOf q) (B E : Set Z),
        IsQuasiProjective q ∧ Smooth q ∧ IsPullback j π q a ∧
        g ≫ q = q ∧ j ≫ g = f ≫ j ∧ a ≫ v.val = u.val ≫ j ∧
        IsClosed B ∧ j ⁻¹' B = Y ∧ IsClosed E ∧ j ⁻¹' E = T ∧
        (Flat j → AlgebraicGeometry.Surjective j → ∀ x, f.SmoothAt x → g.SmoothAt (j x)) := stage
  have : Flat a := flat_field F K
  have : AlgebraicGeometry.Surjective a := ⟨Function.surjective_to_subsingleton _⟩
  have : Flat j := MorphismProperty.of_isPullback sq.flip (inferInstance : Flat a)
  have : AlgebraicGeometry.Surjective j :=
    MorphismProperty.of_isPullback sq.flip (inferInstance : AlgebraicGeometry.Surjective a)
  have hfg : (⊤ : IntermediateField ℚ F).FG :=
    IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr
      (IntermediateField.fg_adjoin_finset i))
  have : IrreducibleSpace Z := irreducibleSpace_of_isDominant j
  have := q.isIntegral_of_smooth
  have sc : Semiconj j f g := fun x => by
    rw [← Scheme.Hom.comp_apply,← he,Scheme.Hom.comp_apply]
  have cc : Confined Z g := by
    refine ⟨E,hE,fun h => hn (by rw [← hT,h,preimage_univ]),?_,?_⟩
    · intro y
      obtain ⟨x,rfl⟩ := j.surjective y
      rw [← sc,← mem_preimage,← mem_preimage,hT]
      exact fun h => hm h
    · intro y
      obtain ⟨x,rfl⟩ := j.surjective y
      rw [← sc,← mem_preimage,hT]
      exact fun h => hgc inferInstance inferInstance x (hs x h)
  rw [← hY,lift_visits j he.symm,← Scheme.Hom.comp_apply,← hv,Scheme.Hom.comp_apply]
  exact postcritical_dml hfg q ((dim_le_flat_surjective j).trans hd)
    (normal_of_smooth q) g hg cc v _ B hb

end DML.Critical
