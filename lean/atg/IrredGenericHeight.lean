import UnequalOrbitGeometry

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory Set Order TopologicalSpace

theorem irreducible_generic_height {X : Scheme.{0}} (C : IrreducibleCloseds X) :
    Order.height (C.isIrreducible.genericPoint) = Order.height C := by
  let g : IrreducibleCloseds X → X := fun A => A.isIrreducible.genericPoint
  have hg (A : IrreducibleCloseds X) : closure {g A} = (A : Set X) :=
    A.isIrreducible.closure_genericPoint A.isClosed
  have hm : StrictMono g := by
    intro A B h
    apply lt_iff_le_not_ge.mpr
    constructor
    · exact (specializes_iff_closure_subset.mpr (by rw [hg,hg]; exact h.le) : g B ⤳ g A)
    · intro he
      have hh : (B : Set X) ⊆ (A : Set X) := by
        rw [← hg B, ← hg A]
        exact specializes_iff_closure_subset.mp (show g A ⤳ g B from he)
      exact h.not_ge hh
  have h₁ := Order.height_le_height_apply_of_strictMono g hm C
  let f : X → IrreducibleCloseds X :=
    fun x => ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hf : StrictMono f := by
    intro x y h
    apply lt_iff_le_not_ge.mpr
    constructor
    · exact specializes_iff_closure_subset.mp (show y ⤳ x from h.le)
    · intro he
      exact h.not_ge (show y ≤ x from specializes_iff_closure_subset.mpr he)
  have h₂ := Order.height_le_height_apply_of_strictMono f hf (g C)
  have he : f (g C) = C := by
    apply SetLike.coe_injective
    exact hg C
  rw [he] at h₂
  exact le_antisymm h₂ h₁

end DML.Product
