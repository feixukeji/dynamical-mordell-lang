module

public import AlgebraicDescent

/-! A DML theorem for polarized surfaces over a finitely generated
field of characteristic zero.
The critical curve is tested after passing to the algebraic closure.
All scheme points and arbitrary targets after algebraic extension
are allowed. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function Filter Asymptotics
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Ramification

variable {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d))
    (hs : SmallBranch (Extension.baseMap π f hf (geomBase K)) d)

include dim ha hd hp hs

theorem polarized_model : BranchModel (AlgebraicClosure K) (geom π) π f := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  have h := rank_two π dim
  have sq : IsPullback (geomProj π) (geomπ π) π (geomBase K) := .of_hasPullback ..
  have w : SmoothN (geomπ π) 2 := ⟨inferInstance,fun y =>
    (Scheme.Hom.rdim_baseChange sq y).trans (h.rdim _)⟩
  exact ⟨inferInstance,H,d,ha,hd,hp,geomπ π,geomProj π,algebraMap K _,
    Extension.baseMap π f hf (geomBase K),sq,w,(Extension.square π f hf _).w.symm,
    Extension.over π f hf _,hs⟩

section
variable [CharZero K] (fg : (⊤ : IntermediateField ℚ K).FG)
include fg

theorem generated_polarized_scheme_dml : SchemeDML f := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton (geomπ π)
  exact generated_scheme_dml fg (algebraic_trdeg K (AlgebraicClosure K)).symm
    π dim.le f hf (polarized_model π dim f hf ha hd hp hs)

theorem generated_polarized_algebraic_dml {F : Type} [Field F] [Algebra K F]
    [Algebra.IsAlgebraic K F] :
    SchemeDML (Extension.baseMap π f hf (Sp.map (algebraMap K F))) := by
  have := IsProjective.isProper π
  have : IsFP π := ⟨⟩
  apply Extension.algebraic_dml
  intro E _ a hfin
  let _ := (Sp.pre a).toAlgebra
  have : IsFinite (Sp.map (Sp.pre a)) := by rw [Sp.map_pre]; exact hfin
  have : Module.Finite K E := (IsFinite.SpecMap_iff _).mp
    (inferInstance : IsFinite (Sp.map (Sp.pre a)))
  have := Algebra.charZero_of_charZero K E
  have := GeometricallyIntegral.isIntegral_of_subsingleton (geomπ π)
  have sq := IsPullback.of_hasPullback π a
  have : IsProjective (pullback.snd π a) := IsProjective.of_isPullback sq inferInstance
  have hm := (polarized_model π dim f hf ha hd hp hs).base_change sq _
    (Extension.over π f hf a) (Extension.square π f hf a).w.symm
  exact generated_scheme_dml (generated_extension K E fg)
    ((algebraic_trdeg K E).trans (algebraic_trdeg K (AlgebraicClosure K)).symm)
    (pullback.snd π a) ((Extension.dimension π a _ _ sq).le.trans dim.le)
    _ (Extension.over π f hf a) hm

end

variable [NumberField K]

theorem polarized_scheme_dml : SchemeDML f := by
  exact generated_polarized_scheme_dml π dim f hf ha hd hp hs
    (IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.of_finiteType ℚ K))

theorem polarized_algebraic_dml {F : Type} [Field F] [Algebra K F]
    [Algebra.IsAlgebraic K F] :
    SchemeDML (Extension.baseMap π f hf (Sp.map (algebraMap K F))) := by
  exact generated_polarized_algebraic_dml π dim f hf ha hd hp hs
    (IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.of_finiteType ℚ K))

theorem polarized_geometric_dml : SchemeDML (Extension.baseMap π f hf (geomBase K)) :=
  polarized_algebraic_dml π dim f hf ha hd hp hs

end DML
