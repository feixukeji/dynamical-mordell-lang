import LineCycleCap
import TwoChainBound

/-! A quadratic plane map with two totally invariant lines has
no growing chain marked on their union. Each of the two separated
boundary points costs at least half the degree, with strict inequality
infinitely often. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function
open scoped ENat
variable {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (m : Line K) (hne : l.carrier ≠ m.carrier) (hm : (⇑f) ⁻¹' m.carrier = m.carrier)

include hf hp hl hne hm

theorem quadratic_two_chain :
    ¬ GrowingMarked f (l.carrier ∪ m.carrier) := by
  intro h
  obtain ⟨c,ho,hlo,hg⟩ := h.normalize (l.closed.union m.closed)
  obtain ⟨h₁,h₂,_⟩ := two_boundaries hf (by decide : 1 < 2) hp l m hne hl hm c ho hlo hg
  apply two_chain_bound hf hp l m hne hl hm c ho hlo hg
  · intro p hz
    have he := (centre_strict hf (by decide : 1 < 2) hp l hl c
      (fun i h' => ho i (Or.inl h')) h₁ hg hz).1
    obtain ⟨z,hz,rfl⟩ := hz
    exact intersection_exceptional hf (by decide : 1 < 2) hp l hl hne hm hz he
  intro p hz
  have he := (centre_strict hf (by decide : 1 < 2) hp m hm c
    (fun i h' => ho i (Or.inr h')) h₂ hg hz).1
  obtain ⟨z,hz,rfl⟩ := hz
  exact intersection_exceptional hf (by decide : 1 < 2) hp m hm hne.symm hl hz he

end DML.ProjectivePlane
