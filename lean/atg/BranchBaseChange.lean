module

public import NumberFieldBranch

/-! Keep the same geometric surface and the same critical divisor
when changing the ground field to a finite extension. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification

variable {K F L : Type} [Field K] [Field F] [Field L] [IsAlgClosed L]
    {X Y W : Scheme.{0}}

theorem Ramification.BranchModel.base_change {π : X ⟶ Sp K} {f : X ⟶ X}
    (h : BranchModel L Y π f) {q : W ⟶ Sp F} {i : W ⟶ X} {a : Sp F ⟶ Sp K}
    (pb : IsPullback i q π a) (g : W ⟶ W) (hg : g ≫ q = q) (he : g ≫ i = i ≫ f)
    [IsFinite a] : BranchModel L Y q g := by
  obtain ⟨hpr,H,d,ha,hd,hp,p,j,σ,u,sq,w,hu,hup,hs⟩ := h
  let _ := (Sp.pre a).toAlgebra
  let _ := σ.toAlgebra
  have : IsFinite (Sp.map (Sp.pre a)) := by rw [Sp.map_pre]; infer_instance
  have : Module.Finite K F := (IsFinite.SpecMap_iff _).mp
    (inferInstance : IsFinite (Sp.map (Sp.pre a)))
  let τ : F →ₐ[K] L := IsAlgClosed.lift
  let e := Sp.map τ.toRingHom
  have eτ : e ≫ a = Sp.map σ := by
    unfold e
    rw [← Sp.map_pre a,← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext τ.commutes)
  have : IsFinite i := MorphismProperty.of_isPullback pb.flip (inferInstance : IsFinite a)
  let r := pb.lift j (p ≫ e) (by rw [Category.assoc,eτ,sq.w])
  have ri : r ≫ i = j := pb.lift_fst ..
  have rq : r ≫ q = p ≫ e := pb.lift_snd ..
  have sq' : IsPullback r p q e := IsPullback.of_right (by rw [ri,eτ]; exact sq) rq pb
  refine ⟨IsProjective.of_isPullback pb hpr,i.lineMap H,d,ha.pull_affine i,hd,
    pull_polarization i he hp,p,r,τ.toRingHom,u,sq',w,?_,hup,hs⟩
  apply pb.hom_ext
  · rw [Category.assoc,Category.assoc,ri,he,← Category.assoc,ri,hu]
  · rw [Category.assoc,Category.assoc,rq,hg,← Category.assoc,hup,rq]

variable [CharZero L]
    [AlgebraicGeometry.IsIntegral Y]

theorem generated_scheme_dml [CharZero K] (fg : (⊤ : IntermediateField ℚ K).FG)
    (htd : Algebra.trdeg ℚ K = Algebra.trdeg ℚ L)
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) (hf : f ≫ π = π) (h : BranchModel L Y π f) :
    SchemeDML f := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  intro x T ht
  by_contra bad
  obtain ⟨n,hc,hbad⟩ := closed_tail dim f ht bad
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
  let u : sectionsOf q := ⟨sq.lift v (𝟙 _) (by rw [Category.id_comp]),sq.lift_snd ..⟩
  let z : Sp E := Classical.ofNonempty
  have hz : j (u.val z) = y := by
    rw [← Scheme.Hom.comp_apply,show u.val ≫ j = v from sq.lift_fst ..]
    exact X.fromSpecResidueField_apply y z
  apply hbad
  change Visits f y T
  rw [← hz,← lift_visits j he]
  exact generated_rational (generated_extension K E fg) ((algebraic_trdeg K E).trans htd)
    q ((Extension.dimension π a j q sq).le.trans dim) g hg
    (h.base_change sq g hg he) u z _ (ht.preimage j.continuous)

variable [NumberField K] [Algebra.IsAlgebraic ℚ L]

theorem branch_scheme_dml (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) (hf : f ≫ π = π) (h : BranchModel L Y π f) :
    SchemeDML f := by
  exact generated_scheme_dml (IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.of_finiteType ℚ K))
    ((algebraic_trdeg ℚ K).trans (algebraic_trdeg ℚ L).symm) π dim f hf h

end DML
