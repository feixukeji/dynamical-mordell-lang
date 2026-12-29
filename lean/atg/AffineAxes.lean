module

public import WeightChart
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support
public import OAI.NumberTheory.Transcendence.Geo.Proj.Polynomial
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Translate a standard affine chart to put the specified point
at the origin. The distinguished homogeneous coordinate is unchanged. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence

variable {K F : Type} [Field K] [Field F]

abbrev Form (K : Type) [Field K] := MvPolynomial (Fin 3) K

structure Axes (K : Type) [Field K] where
  i : Fin 3
  e : Fin 2 ≃ {j : Fin 3 // j ≠ i}
  c : Fin 2 → K

namespace Axes
variable (u : Axes K)

abbrev idx (j : Fin 2) : Fin 3 := (u.e j).val

def affineVar (k : Fin 3) : Poly K :=
  if h : k = u.i then 1 else
    let j := u.e.symm ⟨k,h⟩
    X j + C (u.c j)

theorem var_self : u.affineVar u.i = 1 := by simp [affineVar]

theorem var_idx (j : Fin 2) : u.affineVar (u.idx j) = X j + C (u.c j) := by
  simp [affineVar,idx,(u.e j).property]

theorem cases (k : Fin 3) : k = u.i ∨ ∃ j, k = u.idx j := by
  by_cases h : k = u.i
  · exact Or.inl h
  exact Or.inr ⟨u.e.symm ⟨k,h⟩,congrArg Subtype.val (u.e.apply_symm_apply ⟨k,h⟩).symm⟩

def restrict : Form K →ₐ[K] Poly K := aeval u.affineVar

theorem degree (P : Form K) : (u.restrict P).totalDegree ≤ P.totalDegree := by
  have h (k) : (u.affineVar k).totalDegree ≤ 1 := by
    rcases u.cases k with rfl|⟨j,rfl⟩
    · rw [var_self,totalDegree_one]; decide
    rw [var_idx]
    exact (totalDegree_add _ _).trans (by simp)
  rw [restrict,aeval_eq_bind₁]
  simpa using totalDegree_bind₁_le h P

def affine (ι : K →+* F) (s : Fin 3 → F) (j : Fin 2) : F :=
  s (u.idx j) / s u.i - ι (u.c j)

theorem scale {n : ℕ} {P : Form K} (hP : P.IsHomogeneous n)
    (f : Form K →+* F) (g : Poly K →+* F)
    (hC : ∀ c, f (C c) = g (C c)) (h : f (X u.i) ≠ 0)
    (he : ∀ j, g (X j) = f (X (u.idx j)) / f (X u.i) - g (C (u.c j))) :
    f P = f (X u.i)^n * g (u.restrict P) := by
  apply PSpace.hom_eval_scale hP f (g.comp u.restrict.toRingHom)
  · intro c
    change f (C c) = g (aeval u.affineVar (C c))
    rw [aeval_C,algebraMap_eq,hC]
  intro k
  change f (X k) = f (X u.i) * g (aeval u.affineVar (X k))
  rw [aeval_X]
  rcases u.cases k with rfl|⟨j,rfl⟩
  · rw [var_self,map_one,mul_one]
  rw [var_idx,map_add,he,sub_add_cancel,mul_div_cancel₀ _ h]

theorem at_origin {n : ℕ} {P : Form K} (hP : P.IsHomogeneous n)
    (f : Form K →+* K) (hC : ∀ c, f (C c) = c) (h : f (X u.i) ≠ 0)
    (hc : ∀ j, u.c j = f (X (u.idx j)) / f (X u.i)) :
    f P = f (X u.i)^n * constantCoeff (u.restrict P) :=
  u.scale hP f constantCoeff (by simp [hC]) h (by intro j; simp [hc])

end Axes

end DML.ProjectivePlane
