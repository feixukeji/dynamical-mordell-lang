module

public import NumericFiniteness
public import IntegralFibers
public import ContractedCurve

/-! Finiteness of dominant self-maps in the projective case.
Descent uses the integral projection to the original surface, including
when the algebraic closure has infinite degree. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open OAI.NumberTheory.Vojta.Geometry

theorem finite_of_reflects_closed {X Y : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    (f : X ⟶ Y) [IsProper f] (h : ∀ z, IsClosed {f z} → IsClosed {z}) :
    IsFinite f := by
  suffices LocallyQuasiFinite f from IsFinite.of_isProper_of_locallyQuasiFinite f
  apply f.quasiFiniteLocus_eq_top_iff.mp
  apply top_unique
  intro y _
  change f.QuasiFiniteAt y
  by_contra hy
  obtain ⟨x,hx,hc⟩ := f.isOpen_quasiFiniteAt.isClosed_compl.exists_closed_singleton ⟨y,hy⟩
  obtain ⟨z,hz,hn⟩ := nonclosed_in_fiber f x hx
  apply hn
  apply h
  rw [hz,← image_singleton]
  exact f.isClosedMap _ hc

variable {X : Scheme.{0}} {k : Type} [Field k] [CharZero k]
    (π : X ⟶ Sp k) [IsProjective π] [GeometricallyIntegral π]
    (hd : topologicalKrullDim X ≤ 2) (f : X ⟶ X) (hf : f ≫ π = π)
include π hd hf

theorem projective_finite [IsDominant f] : IsFinite f := by
  have := IsProjective.isProper π
  have := IsProjective.isQuasiProjective π
  have := qp_noetherian π
  have : IsProper (f ≫ π) := by rw [hf]; infer_instance
  have := IsProper.of_comp f π
  have : AlgebraicGeometry.Surjective f := ⟨range_eq_univ.mp
    (f.isClosedMap.isClosed_range.closure_eq.symm.trans f.denseRange.closure_range)⟩
  let j := geomProj π
  let p := geomπ π
  let e := geomBase k
  have pb : IsPullback j p π e := .of_hasPullback ..
  have : IsIntegralHom e := IsIntegralHom.SpecMap_iff.mpr
    (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral k (AlgebraicClosure k)))
  have : IsIntegralHom j := MorphismProperty.of_isPullback pb.flip (inferInstance : IsIntegralHom e)
  have : IsProjective p := IsProjective.of_isPullback pb inferInstance
  have : GeometricallyIntegral p :=
    MorphismProperty.of_isPullback pb (inferInstance : GeometricallyIntegral π)
  have := GeometricallyIntegral.isIntegral_of_subsingleton p
  let F := pb.lift (j ≫ f) p (by rw [Category.assoc,hf,pb.w])
  have hF : F ≫ j = j ≫ f := pb.lift_fst ..
  have hFp : F ≫ p = p := pb.lift_snd ..
  have sq : IsPullback j F f j := IsPullback.of_bot (by rw [hf,hFp]; exact pb) hF.symm pb
  have : AlgebraicGeometry.Surjective F :=
    MorphismProperty.of_isPullback sq (inferInstance : AlgebraicGeometry.Surjective f)
  have : IsDominant F := ⟨F.surjective.denseRange⟩
  apply finite_of_reflects_closed f
  intro x h
  obtain ⟨y,rfl⟩ := (geomProj π).surjective x
  have h' : IsClosed {j (F y)} := by
    rw [← Scheme.Hom.comp_apply,hF,Scheme.Hom.comp_apply]
    exact h
  have hh := Numeric.reflects_closed p ((IntegralFibers.dim_le j).trans hd) F hFp y
    (IntegralFibers.reflects_closed j _ h')
  simpa only [image_singleton] using j.isClosedMap _ hh

theorem projective_birat_iso (hn : ∀ x : X, IsIntegrallyClosed (X.Os x))
    (hb : Birat f) : IsIso f := by
  have := hb.isDominant
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  have := projective_finite π hd f hf
  exact integral_birat_iso hn f hb

end DML
