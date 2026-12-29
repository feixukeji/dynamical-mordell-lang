import ChainExclusionModel

noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Ramification Graph

variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]
    {X Y : Scheme.{0}}

theorem generated_chain_scheme_dml (fg : (⊤ : IntermediateField ℚ K).FG)
    (htd : Algebra.trdeg ℚ K = Algebra.trdeg ℚ L)
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (h : ChainExclusionModel L Y π f) : SchemeDML f := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  intro x T ht
  by_contra bad
  obtain ⟨n,hc,hbad⟩ := closed_tail dim.le f ht bad
  let y := (⇑f)^[n] x
  let E := X.residueField y
  let v : Sp E ⟶ X := X.fromSpecResidueField y
  let a := v ≫ π
  have : IsClosedImmersion v := isClosed_singleton_iff_isClosedImmersion.mp hc
  have : IsFinite a := isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr
    (locallyOfFiniteType_comp v π)
  let _ := (Sp.pre a).toAlgebra
  have : IsFinite (Sp.map (Sp.pre a)) := by rw [Sp.map_pre]; infer_instance
  have : Module.Finite K E := (IsFinite.SpecMap_iff _).mp
    (inferInstance : IsFinite (Sp.map (Sp.pre a)))
  have := Algebra.charZero_of_charZero K E
  let j := pullback.fst π a
  let q := pullback.snd π a
  have sq : IsPullback j q π a := .of_hasPullback ..
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  let g := Extension.baseMap π f hf a
  have he : g ≫ j = j ≫ f := (Extension.square π f hf a).w.symm
  have hg : g ≫ q = q := Extension.over π f hf a
  have : IsFinite g := MorphismProperty.of_isPullback (Extension.square π f hf a) inferInstance
  have : AlgebraicGeometry.Surjective f := surjective_of_isDominant_of_isClosed_range f
    f.isClosedMap.isClosed_range
  have : AlgebraicGeometry.Surjective g := MorphismProperty.of_isPullback
    (Extension.square π f hf a) inferInstance
  let u : sectionsOf q := ⟨sq.lift v (𝟙 _) (by rw [Category.id_comp]),sq.lift_snd ..⟩
  let z : Sp E := Classical.ofNonempty
  have hz : j (u.val z) = y := by
    rw [← Scheme.Hom.comp_apply,show u.val ≫ j = v from sq.lift_fst ..]
    exact X.fromSpecResidueField_apply y z
  apply hbad
  change Visits f y T
  rw [← hz,← lift_visits j he]
  obtain ⟨A,P,hP,hU⟩ := generated_no_chain_uniform (generated_extension K E fg)
    ((algebraic_trdeg K E).trans htd) q ((Extension.dimension π a j q sq).trans dim)
    g hg (h.base_change sq g hg he) _ (ht.preimage j.continuous)
  exact ⟨P,hP,eventually_atTop.mpr ⟨A,hU _ ⟨⟨u.val⟩,u.property,
      congrArg u.val (Subsingleton.elim _ z)⟩⟩⟩

theorem generated_chain_algebraic_dml (fg : (⊤ : IntermediateField ℚ K).FG)
    (htd : Algebra.trdeg ℚ K = Algebra.trdeg ℚ L)
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (h : ChainExclusionModel L Y π f)
    {F : Type} [Field F] [Algebra K F] [Algebra.IsAlgebraic K F] :
    SchemeDML (Extension.baseMap π f hf (Sp.map (algebraMap K F))) := by
  have := IsProjective.isProper π
  have : IsFP π := ⟨⟩
  have : AlgebraicGeometry.Surjective f := surjective_of_isDominant_of_isClosed_range f
    f.isClosedMap.isClosed_range
  apply Extension.algebraic_dml
  intro E _ a hfin
  let _ := (Sp.pre a).toAlgebra
  have : IsFinite (Sp.map (Sp.pre a)) := by rw [Sp.map_pre]; exact hfin
  have : Module.Finite K E := (IsFinite.SpecMap_iff _).mp
    (inferInstance : IsFinite (Sp.map (Sp.pre a)))
  have := Algebra.charZero_of_charZero K E
  have sq := IsPullback.of_hasPullback π a
  have : IsProjective (pullback.snd π a) := IsProjective.of_isPullback sq inferInstance
  let g := Extension.baseMap π f hf a
  have hg := Extension.over π f hf a
  have he := (Extension.square π f hf a).w.symm
  have : IsFinite g := MorphismProperty.of_isPullback (Extension.square π f hf a) inferInstance
  have : AlgebraicGeometry.Surjective g := MorphismProperty.of_isPullback
    (Extension.square π f hf a) inferInstance
  exact generated_chain_scheme_dml (generated_extension K E fg)
    ((algebraic_trdeg K E).trans htd)
    (pullback.snd π a) ((Extension.dimension π a _ _ sq).trans dim)
    g hg (h.base_change sq g hg he)

end DML
