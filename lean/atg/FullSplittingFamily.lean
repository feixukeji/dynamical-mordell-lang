module

public import SplittingFamily
public import GenericDegree
public import Mathlib.FieldTheory.SeparableClosure

@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem full_splitting_family {K : Type} [Field K] [CharZero K]
    {C B : Scheme.{0}} [AlgebraicGeometry.IsIntegral C] [AlgebraicGeometry.IsIntegral B]
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (f : C ⟶ B) [IsFinite f] [IsDominant f] :
    ∃ (D : Scheme.{0}) (_ : AlgebraicGeometry.IsIntegral D) (g : D ⟶ B)
      (u : Fin (coverDegree f) → (D ⟶ C)), IsFinite g ∧ IsDominant g ∧
      IsProjective (g ≫ ρ) ∧ SmoothN (g ≫ ρ) 1 ∧ SplitFamily f g u ∧
      Function.Injective u := by
  classical
  let _ := f.mapFn.toAlgebra
  have hf : IsFinite (Sp.map f.mapFn) :=
    MorphismProperty.of_isPullback (generic_square f) (inferInstance : IsFinite f)
  have : Module.Finite B.Fn C.Fn := (IsFinite.SpecMap_iff _).mp hf
  have : CharZero B.Fn := charZero_of_injective_ringHom ρ.spFn.injective
  have : Algebra.IsSeparable B.Fn C.Fn := inferInstance
  let Ω := AlgebraicClosure B.Fn
  let e : Fin (coverDegree f) ≃ (C.Fn →ₐ[B.Fn] Ω) :=
    (Fintype.equivFinOfCardEq (show Fintype.card (C.Fn →ₐ[B.Fn] Ω) = coverDegree f from
      AlgHom.card B.Fn C.Fn Ω)).symm
  let b := Sp.map (algebraMap B.Fn Ω) ≫ B.ptFn.hom
  let a (i : Fin (coverDegree f)) : Sp Ω ⟶ C := Sp.map (e i).toRingHom ≫ C.ptFn.hom
  have ha (i) : a i ≫ f = b := by
    dsimp [a,b]
    rw [Category.assoc, f.ptFn_comp, ← Category.assoc, ← Sp.map_comp]
    congr 2
    ext z
    exact (e i).commutes z
  have hi : Function.Injective (fun i => a i ≫ 𝟙 C) := by
    intro i j h
    change a i ≫ 𝟙 C = a j ≫ 𝟙 C at h
    rw [Category.comp_id,Category.comp_id] at h
    have : Mono C.ptFn.hom := inferInstanceAs (Mono (C.fromSpecStalk (genericPoint C)))
    have h' : Sp.map (e i).toRingHom = Sp.map (e j).toRingHom :=
      (cancel_mono C.ptFn.hom).mp h
    apply e.injective
    apply AlgHom.ext
    intro z
    have hh := Spec.map_injective (show Spec.map (CommRingCat.ofHom (e i).toRingHom) =
      Spec.map (CommRingCat.ofHom (e j).toRingHom) from h')
    exact DFunLike.congr_fun (congrArg (fun k : CommRingCat.of C.Fn ⟶ CommRingCat.of Ω => k.hom) hh) z
  have hb : ∀ x, b x = genericPoint B := by
    intro x
    rw [show b = Sp.map (algebraMap B.Fn Ω) ≫ B.ptFn.hom from rfl,
      Scheme.Hom.comp_apply]
    rw [Subsingleton.elim ((Sp.map (algebraMap B.Fn Ω)) x) (IsLocalRing.closedPoint B.Fn)]
    exact Scheme.fromSpecStalk_closedPoint ..
  have : IsProjective (f ≫ ρ) := finite_projective_over (π := ρ) f
  have := IsProjective.isProper (f ≫ ρ)
  have := sep_of_sep (f ≫ ρ)
  obtain ⟨D,hD,g,u,hg,hd,hp,hs,hu,hinj⟩ :=
    exists_splitting w f (𝟙 C) b hb a ha hi
  exact ⟨D,hD,g,u,hg,hd,hp,hs,hu,fun i j h => hinj (by simpa using h)⟩

end DML.Ramification
