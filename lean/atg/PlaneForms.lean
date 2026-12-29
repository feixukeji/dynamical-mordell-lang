module

public import GenericAxes

/-! Homogeneous coordinates of an endomorphism, with one common
unit relating all three forms to pullback of the coordinates. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes

structure PlaneForms (f : space K ⟶ space K) (d : ℕ) where
  F : Fin 3 → Form K
  unit : (space K).Rawˣ
  homogeneous : ∀ j, (F j).IsHomogeneous d
  pull_coord : ∀ j, PSpace.poly (F j) = unit.val * f.rawMap (coord K j)

namespace PlaneForms

variable {f : space K ⟶ space K} {d : ℕ} (g : PlaneForms f d)

def subst : Form K →ₐ[K] Form K := aeval g.F

theorem subst_degree {P : Form K} {n : ℕ} (hp : P.IsHomogeneous n) :
    (g.subst P).IsHomogeneous (d*n) := hp.aeval _ g.homogeneous

theorem subst_raw (P : Form K) :
    PSpace.poly (g.subst P) = (base K).polyRaw (fun j => PSpace.poly (g.F j)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [subst,aeval_C,algebraMap_eq,PSpace.poly_C,Scheme.Hom.polyRaw_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p j h => rw [map_mul,map_mul,map_mul,h,Scheme.Hom.polyRaw_X,subst,aeval_X]

theorem pull (hf : f ≫ base K = base K) {P : Form K} {n : ℕ} (hp : P.IsHomogeneous n) :
    PSpace.poly (g.subst P) = g.unit.val ^ n * f.rawMap (PSpace.poly P) := by
  rw [g.subst_raw]
  simp only [g.pull_coord]
  rw [Scheme.Hom.polyRaw_scale _ _ hp]
  rw [PSpace.rawMap_poly]
  change _ = _ * (f ≫ base K).polyRaw _ _
  rw [hf]

theorem generic_pull [IsDominant f] (j : Fin 3) :
    (space K).atGen (PSpace.poly (g.F j)) =
      (space K).atGen g.unit.val * f.mapFn (xGen K j) := by
  rw [g.pull_coord,map_mul,f.atGen_rawMap]

theorem unit_ne : (space K).atGen g.unit.val ≠ 0 :=
  (g.unit.isUnit.map (space K).atGen).ne_zero

theorem not_base (z : space K) : ∃ i, IsUnit (PSpace.poly (g.F i) z) := by
  obtain ⟨i,hi⟩ := (PSpace.generates_relX (Sp K) (Fin 3)).exists_isUnit (f z)
  exact ⟨i,by
    rw [g.pull_coord,Pi.mul_apply,IsUnit.mul_iff,f.isUnit_rawMap]
    exact ⟨g.unit.isUnit.apply z,hi⟩⟩

end PlaneForms

end DML.ProjectivePlane
