module

public import GenericSheets

/-! A one-step curve degree larger than d gives d+1 distinct
penultimate maps after splitting a composite of arbitrary length. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Vojta.Geometry

variable {A B C X : Scheme.{0}} [AlgebraicGeometry.IsIntegral A]
    [AlgebraicGeometry.IsIntegral B] [AlgebraicGeometry.IsIntegral C]

theorem separate_fn {x : X} (j : C ⟶ locus x) (hj : Birat j)
    {Ω : Type} [Field Ω] (s t : C.Fn →+* Ω)
    (he : (C.ptFn.map s).hom ≫ j ≫ incl x = (C.ptFn.map t).hom ≫ j ≫ incl x) :
    s = t := by
  have := hj.isDominant
  rw [← Category.assoc,← Category.assoc,cancel_mono] at he
  have e : j.pt (C.ptFn.map s) = j.pt (C.ptFn.map t) := Scheme.pt.ext he
  rw [Scheme.pt.pt_map,Scheme.pt.pt_map,j.pt_ptFn,Scheme.pt.map_map,Scheme.pt.map_map] at e
  have eq := (locus x).ptFn_map_injective e
  ext a
  obtain ⟨b,rfl⟩ := hj.bijective_mapFn.surjective a
  exact DFunLike.congr_fun eq b

theorem generic_tuple {K : Type} [Field K] [CharZero K]
    (π : B ⟶ Sp K) {x : X} (j : C ⟶ locus x) (hj : Birat j)
    (h : C ⟶ B) [IsDominant h] {d : ℕ} (hd : d < coverDegree h)
    (p : A ⟶ C) [IsDominant p]
    (ha : letI := p.mapFn.toAlgebra; Algebra.IsAlgebraic C.Fn A.Fn) :
    ∃ (Ω : Type) (_ : Field Ω) (b : Sp Ω ⟶ B) (a : Fin (d+1) → (Sp Ω ⟶ A)),
      (∀ z, b z = genericPoint B) ∧ (∀ i, a i ≫ p ≫ h = b) ∧
      Function.Injective (fun i => a i ≫ p ≫ j ≫ incl x) := by
  have : CharZero B.Fn := charZero_of_injective_ringHom π.spFn.injective
  obtain ⟨α,hα,hi⟩ := extend_embeddings h.mapFn p.mapFn ha (d := d) hd
  let Ω := AlgebraicClosure B.Fn
  let b := B.ptFn.map (algebraMap B.Fn Ω)
  let a i := A.ptFn.map (α i)
  have hp (i) : p.pt (a i) = C.ptFn.map ((α i).comp p.mapFn) := by
    unfold a
    rw [Scheme.pt.pt_map,p.pt_ptFn,Scheme.pt.map_map]
  refine ⟨Ω,inferInstance,b.hom,fun i => (a i).hom,?_,?_,?_⟩
  · intro z
    rw [Subsingleton.elim z (show Sp Ω from IsLocalRing.closedPoint Ω)]
    exact (Scheme.pt.support_map B.ptFn _).trans B.support_ptFn
  · intro i
    have he : h.pt (p.pt (a i)) = b := by
      rw [hp,Scheme.pt.pt_map,h.pt_ptFn,Scheme.pt.map_map,hα]
    rw [← Category.assoc]
    exact congrArg Scheme.pt.hom he
  · intro i l e
    apply hi
    apply separate_fn j hj
    rw [← hp,← hp]
    change ((a i).hom ≫ p) ≫ j ≫ incl x = ((a l).hom ≫ p) ≫ j ≫ incl x
    rw [Category.assoc,Category.assoc (a l).hom]
    exact e

end DML.Ramification
