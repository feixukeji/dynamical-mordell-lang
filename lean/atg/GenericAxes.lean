module

public import CenteredAxes

/-! Homogeneous and affine evaluations in the function field use
the same coefficient embedding. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral

scoped instance planeAlgebra (K : Type) [Field K] : Algebra K (space K).Fn :=
  (base K).spFn.toAlgebra

namespace Axes

variable {u : Axes K} {p : space K} (hc : u.Centered p)

include hc

theorem generic_value {n : ℕ} (P : Form K) (hP : P.IsHomogeneous n) :
    (space K).atGen (PSpace.poly P) = xGen K u.i ^ n * aeval u.coords (u.restrict P) := by
  let f : Form K →+* (space K).Fn := (space K).atGen.comp PSpace.poly
  let g := (aeval u.coords : Poly K →ₐ[K] (space K).Fn).toRingHom
  have hC (c : K) : f (C c) = g (C c) := by
    change (space K).atGen (PSpace.poly (C c : Form K)) = aeval u.coords (C c)
    rw [PSpace.poly_C,aeval_C]
    rfl
  have hX (i) : f (X i) = xGen K i := by
    rw [RingHom.comp_apply,PSpace.poly_X]
  have h : f (X u.i) ≠ 0 := (hX u.i).symm ▸ hc.gen_ne
  have he (j) : g (X j) = f (X (u.idx j)) / f (X u.i) - g (C (u.c j)) := by
    rw [hX,hX]
    change aeval u.coords (X j) = _ - aeval u.coords (C (u.c j))
    rw [aeval_X,aeval_C]
    rfl
  have eq := u.scale hP f g hC h he
  rw [hX] at eq
  exact eq

theorem lift_value (P : Poly K) {n : ℕ} (hn : P.totalDegree ≤ n) :
    (space K).atGen (PSpace.poly (u.homogenize P n)) =
      xGen K u.i ^ n * aeval u.coords P := by
  rw [generic_value hc _ (u.homogenize_degree P hn),restrict_homogenize]

end Axes

end DML.ProjectivePlane
