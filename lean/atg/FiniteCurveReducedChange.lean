import FlatCurveTarget
import GenericDegree
import RelativeProductChange
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.RingTheory.Etale.Field

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
theorem finite_generic_etale {K : Type} [Field K] [CharZero K]
    {C B : Scheme.{0}} [AlgebraicGeometry.IsIntegral C] [AlgebraicGeometry.IsIntegral B]
    (ρ : B ⟶ Sp K) (u : C ⟶ B) [IsFinite u] [IsDominant u] :
    Etale (Sp.map u.mapFn) := by
  let _ := u.mapFn.toAlgebra
  have hf : IsFinite (Sp.map u.mapFn) :=
    MorphismProperty.of_isPullback (generic_square u) (inferInstance : IsFinite u)
  have : Module.Finite B.Fn C.Fn := (IsFinite.SpecMap_iff _).mp hf
  have : CharZero B.Fn := charZero_of_injective_ringHom ρ.spFn.injective
  have : Algebra.IsSeparable B.Fn C.Fn := inferInstance
  have : Algebra.FormallyEtale B.Fn C.Fn := Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FinitePresentation B.Fn C.Fn := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale B.Fn C.Fn := ⟨inferInstance, inferInstance⟩
  apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
  exact RingHom.etale_algebraMap.mpr inferInstance

set_option backward.isDefEq.respectTransparency false in
theorem finite_curve_reduced_change {K : Type} [Field K] [CharZero K]
    {C B D : Scheme.{0}} [AlgebraicGeometry.IsIntegral C] [AlgebraicGeometry.IsIntegral B]
    [AlgebraicGeometry.IsIntegral D] (ρ : B ⟶ Sp K) (w : SmoothN ρ 1)
    (u : C ⟶ B) [IsFinite u] [IsDominant u] (a : D ⟶ B) [IsFinite a] [IsDominant a] :
    AlgebraicGeometry.IsReduced (pullback u a : Scheme) := by
  let j := pullback.snd u a
  have : Flat u := flat_curve_target w u
  have : Flat j := MorphismProperty.of_isPullback (IsPullback.of_hasPullback u a) (inferInstance : Flat u)
  let b : Sp D.Fn ⟶ D := D.fromSpecStalk (genericPoint D)
  let i : Sp B.Fn ⟶ B := B.fromSpecStalk (genericPoint B)
  let c := Sp.map a.mapFn
  have hc : b ≫ a = c ≫ i := a.ptFn_comp
  have : IsDominant b := ⟨fun y => (genericPoint_specializes y).mem_closed isClosed_closure
    (subset_closure ⟨IsLocalRing.closedPoint D.Fn,Scheme.fromSpecStalk_closedPoint⟩)⟩
  have : IsSchemeTheoreticallyDominant b := IsSchemeTheoreticallyDominant.of_isDominant b
  have : QuasiCompact b := inferInstance
  let m := pullback.fst j b
  have hm : IsSchemeTheoreticallyDominant m := inferInstanceAs
    (IsSchemeTheoreticallyDominant (pullback.fst j b))
  have : QuasiCompact m := inferInstance
  have hsq : IsPullback (pullback.fst j b ≫ pullback.fst u a) (pullback.snd j b) u (c ≫ i) := by
    rw [← hc]
    exact (IsPullback.of_hasPullback j b).paste_horiz (IsPullback.of_hasPullback u a)
  have sq := generic_square u
  let n := sq.lift (pullback.fst j b ≫ pullback.fst u a) (pullback.snd j b ≫ c) (by
    rw [Category.assoc]; exact hsq.w)
  have hn₁ : n ≫ C.ptFn.hom = pullback.fst j b ≫ pullback.fst u a := sq.lift_fst ..
  have hn₂ : n ≫ Sp.map u.mapFn = pullback.snd j b ≫ c := sq.lift_snd ..
  have sq' : IsPullback n (pullback.snd j b) (Sp.map u.mapFn) c := by
    apply IsPullback.of_right (by rw [hn₁]; exact hsq) hn₂ sq
  have : Etale (Sp.map u.mapFn) := finite_generic_etale ρ u
  have : Etale (pullback.snd j b) := MorphismProperty.of_isPullback sq' inferInstance
  have : Smooth (pullback.snd j b) := inferInstance
  have : AlgebraicGeometry.IsReduced (pullback j b : Scheme) := Smooth.isReduced (pullback.snd j b)
  exact IsSchemeTheoreticallyDominant.isReduced m

end DML.Ramification
