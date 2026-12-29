module

public import PuncturedPlane

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set TopologicalSpace IsLocalRing
open OAI.NumberTheory.Vojta.Geometry

theorem eq_of_sections {K : Type} [Field K] [IsAlgClosed K]
    {T Y : Scheme.{0}} (q : T ⟶ Sp K) [LocallyOfFiniteType q] [AlgebraicGeometry.IsReduced T]
    (r : Y ⟶ Sp K) [LocallyOfFiniteType r] [IsSeparated r]
    (f g : T ⟶ Y) (hf : f ≫ r = q) (hg : g ≫ r = q)
    (h : ∀ u : Sp K ⟶ T, u ≫ q = 𝟙 _ → u ≫ f = u ≫ g) : f = g := by
  have : LocallyOfFiniteType (f ≫ r) := by rw [hf]; infer_instance
  apply ext_of_apply_eq r Set.univ isOpen_univ.isLocallyClosed dense_univ
  · intro x _ hx
    let u := pointOfClosedPoint q x hx
    have he := congrArg (fun a : Sp K ⟶ Y => a (closedPoint K))
      (h u (pointOfClosedPoint_comp q x hx))
    change f (pointOfClosedPoint q x hx (closedPoint K)) =
      g (pointOfClosedPoint q x hx (closedPoint K)) at he
    rw [pointOfClosedPoint_apply] at he
    exact he
  · rw [hf,hg]

theorem sections_eq_iff_support {K : Type} [Field K] [IsAlgClosed K]
    {T Y : Scheme.{0}} (q : T ⟶ Sp K) (r : Y ⟶ Sp K)
    (f : T ⟶ Y) (hf : f ≫ r = q)
    (u v : Sp K ⟶ T) (hu : u ≫ q = 𝟙 _) (hv : v ≫ q = 𝟙 _) :
    u ≫ f = v ≫ f ↔ f (⟨u⟩ : T.pt K).support = f (⟨v⟩ : T.pt K).support := by
  constructor
  · intro h
    exact congrArg (fun a : Sp K ⟶ Y => a (closedPoint K)) h
  · intro h
    exact DML.equal_on_sections r (u ≫ f) (v ≫ f)
      (by rw [Category.assoc,hf,hu]) (by rw [Category.assoc,hf,hv])
      (closedPoint K) h

end DML.ProjectivePlane
