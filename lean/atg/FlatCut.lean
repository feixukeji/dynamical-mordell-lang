import CompleteIntersection
import Mathlib.RingTheory.Flat.TorsionFree

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

theorem regular_map_of_flat {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.Flat) {r : R} (hr : IsRegular r) :
    IsRegular (f r) := by
  let _ := f.toAlgebra
  have : Module.Flat R S := RingHom.flat_algebraMap_iff.mp (show (algebraMap R S).Flat by
    rw [RingHom.algebraMap_toAlgebra]; exact hf)
  have h := Module.Flat.isSMulRegular_of_isRegular (M := S) hr
  have h' : Function.Injective (fun a : S => f r * a) := by
    simpa only [IsSMulRegular,Algebra.smul_def,RingHom.algebraMap_toAlgebra] using h
  exact ⟨h',by simpa only [IsRightRegular,mul_comm] using h'⟩

set_option backward.isDefEq.respectTransparency false in
theorem flat_cut_pullback {X Y Z W : Scheme.{0}} (f : X ⟶ Y) [Flat f]
    (i : Z ⟶ Y) [IsClosedImmersion i] (j : W ⟶ X) (g : W ⟶ Z)
    (sq : IsPullback j g f i) {L : Y.Line} {s : Y.Raw} (h : Cut i L s) :
    Cut j (f.lineMap L) (f.rawMap s) := by
  refine ⟨?_,?_⟩
  · rw [Scheme.IdealSheafData.ker_of_closed_pullback sq]
    exact h.toCuts.comap f
  · intro x
    rw [Scheme.Hom.rawMap_apply]
    exact regular_map_of_flat _ (Flat.stalkMap f x) (h.regular _)

end DML.Ramification
