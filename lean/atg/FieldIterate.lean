module

public import IteratedBranch
public import SurfaceStatement

/-! Descent from an iterate for the actual field-extension statement.
The same closed subset on the base change is used in every residue
class, including when its field of definition is transcendental. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Ramification

theorem FieldDML.of_iterate {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K)
    (f : X ⟶ X) (hf : f ≫ π = π) {k : ℕ} (hk : 0 < k)
    (h : FieldDML π (morphismIterate f k) (iterate_over f π hf k)) : FieldDML π f hf := by
  intro L _ P z Y hY
  have aux (Q : Sp L ⟶ X) (e : Sp L ⟶ Sp K) (he : Q ≫ π = e)
      (Z : Set (pullback π e : Scheme.{0})) (hZ : IsClosed Z) :
      PeriodicTail (fun n =>
        (pullback.lift (Q ≫ morphismIterate (morphismIterate f k) n) (𝟙 (Sp L))
          (show (Q ≫ morphismIterate (morphismIterate f k) n) ≫ π = 𝟙 _ ≫ e by
            rw [Category.assoc,iterate_over _ _ (iterate_over f π hf k),he,Category.id_comp]))
          z ∈ Z) := by
    subst e
    exact h L Q z Z hZ
  apply PeriodicTail.of_classes hk
  intro i
  have hi : (P ≫ morphismIterate f i.val) ≫ π = P ≫ π := by
    rw [Category.assoc,iterate_over f π hf]
  convert aux _ _ hi Y hY using 1
  funext n
  apply congrArg (fun a : Sp L ⟶ pullback π (P ≫ π) => a z ∈ Y)
  apply pullback.hom_ext
  · simp only [Extension.iteratePoint,pullback.lift_fst,iterate_mul_hom,Category.assoc,
      iterate_add_hom,Nat.add_comm i.val]
  · simp only [Extension.iteratePoint,pullback.lift_snd]

end DML
