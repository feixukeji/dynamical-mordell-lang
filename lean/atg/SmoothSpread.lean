module

public import SmoothResidue

/-! Spread the endomorphism, a rational point and the ideal defining
the target over the same finite type ℤ-algebra. Smoothness here is
a property of the endomorphism, not of the ambient scheme. -/
@[expose] public noncomputable section
namespace DML.Reduction
open AlgebraicGeometry CategoryTheory Set Function Filter TopologicalSpace
open OAI.NumberTheory.Transcendence.Spread OAI.NumberTheory.Vojta.Geometry

theorem smooth_stage {I : Type} [Preorder I] [OrderTop I] [Stages I]
    (S : Tower I) [S.Good] {X : Scheme.{0}} [IsLocallyNoetherian X]
    (π : X ⟶ S.obj ⊤) [IsFP π] (f : X ⟶ X) [Smooth f] (hf : f ≫ π = π)
    (u : sectionsOf π) {Y : Set X} (hy : IsClosed Y) :
    ∀ᶠ i in stages I, ∃ (Z : Scheme.{0}) (q : Z ⟶ S.obj i) (j : X ⟶ Z)
      (g : Z ⟶ Z) (v : S.obj i ⟶ Z) (B : Set Z),
      IsFP q ∧ Smooth g ∧ u.val ≫ j = S.map le_top ≫ v ∧
      j ≫ g = f ≫ j ∧ IsClosed B ∧ j ⁻¹' B = Y := by
  obtain ⟨i,hi,he⟩ := (Tower.descendsWith_fp (S := S) π).family.exists_stage
  obtain ⟨Z,q,hcart,hfp,_,e,eq⟩ := he hi
  cases e
  cases eq
  have := hcart.good hfp
  have hl (a) := (hfp a).toLocallyOfFinitePresentation
  have hend := hcart.descends_with hl hcart hl f hf @Smooth inferInstance
  have hpt := hcart.descends hl (Tower.cartesian_id (S.after hi)).natural u.val u.property
  let D := Scheme.IdealSheafData.vanishingIdeal (X := Z.obj ⊤) ⟨Y,hy⟩
  have hsub := Tower.descends_ideal (X := Z) D.fg
  apply (Tower.eventually_after hi).mpr
  filter_upwards [hend,hpt,hsub] with a hg hv hb
  obtain ⟨g,_,sq,hs⟩ := hg
  obtain ⟨v,_,heq⟩ := hv
  obtain ⟨E,_,hE⟩ := hb
  refine ⟨Z.obj a,q a,Z.map le_top,g,v,E.support,hfp a,hs,heq.symm,sq.w,E.support.isClosed,?_⟩
  have hh := E.support_comap (Z.map (i := a) le_top)
  rw [hE] at hh
  exact (congrArg (fun C : Closeds (Z.obj ⊤) => (C : Set (Z.obj ⊤))) hh.symm).trans
    (Scheme.IdealSheafData.coe_support_vanishingIdeal _)

theorem smooth_model {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [LocallyOfFiniteType π] [QuasiCompact π]
    (f : X ⟶ X) [Smooth f] (hf : f ≫ π = π) (u : sectionsOf π)
    {Y : Set X} (hy : IsClosed Y) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : CharZero A)
      (_ : Algebra.FiniteType ℤ A) (i : A →+* K) (_ : Injective i)
      (Z : Scheme.{0}) (q : Z ⟶ Sp A) (j : X ⟶ Z)
      (g : Z ⟶ Z) (v : Sp A ⟶ Z) (B : Set Z),
      IsFP q ∧ Smooth g ∧ u.val ≫ j = Sp.map i ≫ v ∧
      j ≫ g = f ≫ j ∧ IsClosed B ∧ j ⁻¹' B = Y := by
  classical
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have : LocallyOfFinitePresentation π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let S := (RingTower.fg ℤ K).spec
  have : IsFP (show X ⟶ S.obj ⊤ from π) := (⟨⟩ : IsFP π)
  obtain ⟨i,hi,stage⟩ := (smooth_stage S π f hf u hy).exists_stage
  lift i to Finset K using hi
  let A := Algebra.adjoin ℤ (i : Set K)
  exact ⟨A,inferInstance,inferInstance,inferInstance,RingTower.finiteType_fg ℤ K i,
    A.val.toRingHom,Subtype.val_injective,stage⟩

end DML.Reduction
