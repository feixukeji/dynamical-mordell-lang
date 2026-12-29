module

public import UniformPolarized
public import BranchConjugacy

/-! The uniform pair is chosen afresh for each finite extension
and each target. The geometric critical-curve hypothesis is checked
only once, on the original algebraic closure. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Ramification Graph

variable {K : Type} [Field K] {X : Scheme.{0}}

section
variable [CharZero K] (fg : (⊤ : IntermediateField ℚ K).FG)
include fg

theorem generated_branch_uniform {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
    (ht : Algebra.trdeg ℚ K = Algebra.trdeg ℚ L) {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (h : BranchModel L Y π f) (Z : Set X) (hz : IsClosed Z) : Uniform f (rational π) Z := by
  obtain ⟨hpr,H,d,ha,hd,hp,p,j,σ,g,sq,w,he,hg,hs⟩ := h
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  have := GeometricallyIntegral.isIntegral_of_subsingleton (geomπ π)
  obtain ⟨e,a,_,_,pb,haj⟩ := compare_generated fg ht sq
  let u := Extension.baseMap π f hf (geomBase K)
  have eq : g ≫ a = a ≫ u := by
    apply (IsPullback.of_hasPullback π (geomBase K)).hom_ext
    · have eu : u ≫ geomProj π = geomProj π ≫ f := (Extension.square π f hf _).w.symm
      change (g ≫ a) ≫ geomProj π = (a ≫ u) ≫ geomProj π
      rw [Category.assoc,Category.assoc,eu,← Category.assoc a (geomProj π),haj,he]
    · have eu : u ≫ geomπ π = geomπ π := Extension.over ..
      change (g ≫ a) ≫ geomπ π = (a ≫ u) ≫ geomπ π
      rw [Category.assoc,Category.assoc,eu,pb.w,← Category.assoc,hg]
  have sq' : IsPullback (geomProj π) (geomπ π) π (geomBase K) := .of_hasPullback ..
  have : IsProjective (geomπ π) := IsProjective.of_isPullback sq' hpr
  have b : SmoothN (geomπ π) 2 := ⟨inferInstance,fun y =>
    (Scheme.Hom.rdim_baseChange sq' y).trans ((rank_two π dim).rdim _)⟩
  exact generated_uniform_support π dim f hf ha hd hp (SmallBranch.conjugate a b w eq hs) fg Z hz

theorem generated_uniform_extension (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d))
    (hs : SmallBranch (Extension.baseMap π f hf (geomBase K)) d)
    {F : Type} [Field F] [Algebra K F] [FiniteDimensional K F]
    (Z : Set (pullback π (Sp.map (algebraMap K F)) : Scheme.{0})) (hz : IsClosed Z) :
    let e := Sp.map (algebraMap K F)
    let g := Extension.baseMap π f hf e
    ∃ a p : ℕ, 0 < p ∧ ∀ u : sectionsOf (pullback.snd π e), ∀ z : Sp F, ∀ n ≥ a,
      (⇑g)^[n+p] (u.val z) ∈ Z ↔ (⇑g)^[n] (u.val z) ∈ Z := by
  let e := Sp.map (algebraMap K F)
  let q := pullback.snd π e
  let g := Extension.baseMap π f hf e
  have := Algebra.charZero_of_charZero K F
  have := GeometricallyIntegral.isIntegral_of_subsingleton (geomπ π)
  have : IsFinite e := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have sq := IsPullback.of_hasPullback π e
  have hm := (polarized_model π dim f hf ha hd hp hs).base_change sq g
    (Extension.over π f hf e) (Extension.square π f hf e).w.symm
  obtain ⟨a,p,hp',h⟩ := generated_branch_uniform (generated_extension K F fg)
    ((algebraic_trdeg K F).trans (algebraic_trdeg K (AlgebraicClosure K)).symm)
    q ((Extension.dimension π e _ _ sq).trans dim)
    g (Extension.over π f hf e) hm Z hz
  refine ⟨a,p,hp',fun u z => h _ ⟨⟨u.val⟩,u.property,?_⟩⟩
  exact congrArg u.val (Subsingleton.elim _ z)

end

variable [NumberField K]

theorem branch_uniform {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
    [Algebra.IsAlgebraic ℚ L] {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    (h : BranchModel L Y π f) (Z : Set X) (hz : IsClosed Z) : Uniform f (rational π) Z := by
  exact generated_branch_uniform
    (IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.of_finiteType ℚ K))
    ((algebraic_trdeg ℚ K).trans (algebraic_trdeg ℚ L).symm) π dim f hf h Z hz

theorem polarized_uniform_extension (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    [GeometricallyIntegral π] (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d))
    (hs : SmallBranch (Extension.baseMap π f hf (geomBase K)) d)
    {F : Type} [Field F] [Algebra K F] [FiniteDimensional K F]
    (Z : Set (pullback π (Sp.map (algebraMap K F)) : Scheme.{0})) (hz : IsClosed Z) :
    let e := Sp.map (algebraMap K F)
    let g := Extension.baseMap π f hf e
    ∃ a p : ℕ, 0 < p ∧ ∀ u : sectionsOf (pullback.snd π e), ∀ z : Sp F, ∀ n ≥ a,
      (⇑g)^[n+p] (u.val z) ∈ Z ↔ (⇑g)^[n] (u.val z) ∈ Z := by
  exact generated_uniform_extension
    (IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.of_finiteType ℚ K))
    π dim f hf ha hd hp hs Z hz

end DML
