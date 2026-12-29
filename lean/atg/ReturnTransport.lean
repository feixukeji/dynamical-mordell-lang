import ReturnDefect

/-! Transfer the entire sequence of orders at periodic returns. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open DML.Extension
variable {F : Type} [Field F] [IsAlgClosed F]
    (e : Sp F ⟶ Sp K) (f : space K ⟶ space K) [IsFinite f] (g : space F ⟶ space F)
    (he : g ≫ dropPlane e = dropPlane e ≫ f)

include he in
theorem strict_returns_change {z : space F} (hc : IsClosed {dropPlane e z}) (d : ℕ) :
    StrictReturns g z d ↔ StrictReturns f (dropPlane e z) d := by
  let j := dropPlane e
  have sq := plane_square e
  have hf (n : ℕ) : IsFinite (morphismIterate f n) := by
    induction n with
    | zero => rw [morphismIterate]; infer_instance
    | succ n ih => rw [morphismIterate]; infer_instance
  constructor
  · intro hu n hn hr hfull
    have h₁ : (⇑g)^[n] z ∈ (⇑j) ⁻¹' {j z} := (over_iterate j f g he n z).trans hr
    have h₂ : z ∈ (⇑j) ⁻¹' {j z} := rfl
    rw [fiber_eq_singleton (base K) (base F) j e sq _ hc] at h₁ h₂
    have hr' := (mem_singleton_iff.mp h₁).trans (mem_singleton_iff.mp h₂).symm
    exact hu n hn hr' ((fibreIdeal_pow_iff (base K) (base F) j e sq _ _
      (iterate_compatible j he n) z hc _).mpr hfull)
  · intro hu n hn hr hfull
    exact hu n hn ((over_iterate j f g he n z).symm.trans (congrArg j hr))
      ((fibreIdeal_pow_iff (base K) (base F) j e sq _ _
        (iterate_compatible j he n) z hc _).mp hfull)

end DML.ProjectivePlane
