module

public import ChartFunctionField
public import GenericAxes
public import TranslatedCharts

/-! Rational coordinates after translating a standard chart.
Generation also holds further up any finite chain of translated
point blowup charts. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes

theorem Axes.coords_adjoin (u : Axes K) :
    IntermediateField.adjoin K ({u.coords 0,u.coords 1} : Set (space K).Fn) = ⊤ := by
  let L := IntermediateField.adjoin K ({u.coords 0,u.coords 1} : Set (space K).Fn)
  have h (j : Fin 2) (hj : u.coords j ∈ L) : chartCoordinate K u.i u.e j ∈ L := by
    have he : chartCoordinate K u.i u.e j =
        u.coords j + algebraMap K (space K).Fn (u.c j) :=
      (sub_add_cancel _ _).symm
    rw [he]
    exact L.add_mem hj (L.algebraMap_mem _)
  apply top_unique
  rw [← chartCoordinate_adjoin K u.i u.e]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro v (rfl|h₁)
  · exact h 0 (IntermediateField.subset_adjoin K _ (by simp))
  · rw [Set.mem_singleton_iff.mp h₁]
    exact h 1 (IntermediateField.subset_adjoin K _ (by simp))

theorem adjoin_along_path {F : Type} [Field F] [Algebra K F] {x y a b : F}
    (path : ChartPath K x y a b)
    (h : IntermediateField.adjoin K ({a,b} : Set F) = ⊤) :
    IntermediateField.adjoin K ({x,y} : Set F) = ⊤ := by
  let L := IntermediateField.adjoin K ({x,y} : Set F)
  have hm : a ∈ L ∧ b ∈ L := by
    clear h
    induction path with
    | start => exact ⟨IntermediateField.subset_adjoin K _ (by simp),
        IntermediateField.subset_adjoin K _ (by simp)⟩
    | left c _ ih => exact ⟨ih.1,L.mul_mem ih.1 (L.add_mem ih.2 (L.algebraMap_mem c))⟩
    | right c _ ih => exact ⟨L.mul_mem (L.add_mem ih.1 (L.algebraMap_mem c)) ih.2,ih.2⟩
  apply top_unique
  rw [← h]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro v (rfl|h₁)
  · exact hm.1
  · exact (Set.mem_singleton_iff.mp h₁).symm ▸ hm.2

end DML.ProjectivePlane
