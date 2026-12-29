import CurveSectionDifference
import SectionGrowth

noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry.Numerical
open OAI.NumberTheory.Vojta.Geometry.Volume

namespace DML.Ramification

/-- An effective degree-one line with at most one section has at most six
    independent sections in its sixth power. -/
theorem sixth_pole_dimension_le {k : Type} [Field k] [IsAlgClosed k]
    {C : Scheme.{0}} [AlgebraicGeometry.IsIntegral C]
    (π : C ⟶ Sp k) [IsProjective π] (dim : topologicalKrullDim C = 1)
    (P : C.Line) (he : Eff P) (hp : degree P = 1) (h1 : hd π P ≤ 1) :
    let _ := π.spFn.toAlgebra
    Module.finrank k (sections π (P^6)) ≤ 6 := by
  let _ := π.spFn.toAlgebra
  have h (n : ℕ) : hd π (P^(n+1)) ≤ (n+1 : ℕ) := by
    induction n with
    | zero => simpa using h1
    | succ n ih =>
      have hh := increase_effective π dim he (P^(n+1))
      rw [← pow_succ', hp] at hh
      simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using
        (hh.trans (by omega : hd π (P^(n+1)) + 1 ≤ (↑(n+1) : ℤ) + 1))
  have hh := h 5
  rw [hd_sections] at hh
  exact_mod_cast hh

end DML.Ramification
