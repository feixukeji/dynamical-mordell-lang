module

public import PlaneEigenInput

@[expose] public noncomputable section
namespace DML.ProjectivePlane.Axes
open AlgebraicGeometry CategoryTheory Set MvPolynomial IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Eigen

attribute [local instance] DML.ProjectivePlane.integral

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem stalk_coordinates {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {p : space K} {u : Axes K} (hc : u.Centered p) :
    ∃ x : Fin 2 → (space K).Os p,
      (∀ i, (space K).toFn p (x i) = u.coords i) ∧
      ∀ i, x i ∈ maximalIdeal ((space K).Os p) := by
  classical
  let X := space K
  let U := PSpace.relChart (Sp K) u.i
  have hp : p ∈ U := (PSpace.isUnit_relX (Sp K) u.i p).mp hc.1
  let b (i : Fin 2) := X.germOs U p hp (PSpace.relRatio (Sp K) u.i (u.idx i))
  let x (i : Fin 2) := b i - (base K).spOs p (u.c i)
  have hmul (i : Fin 2) :
      X.toFn p (b i) * xGen K u.i = xGen K (u.idx i) := by
    have he := congrArg (X.toFn p)
      (PSpace.relX_mul_relRatio (Sp K) u.i (u.idx i) p hp)
    rw [map_mul,(PSpace.reg_relX (Sp K) u.i _).toFn,
      (PSpace.reg_relX (Sp K) (u.idx i) _).toFn] at he
    rw [mul_comm]
    apply mul_left_cancel₀ ((PSpace.relO1 (Sp K) (Fin 3)).coeff_ne_zero p)
    simpa only [mul_assoc] using he
  have hfn (i : Fin 2) : X.toFn p (x i) = u.coords i := by
    have hn := hc.gen_ne
    have hh := hmul i
    have he : X.toFn p (b i) = xGen K (u.idx i) / xGen K u.i :=
      (eq_div_iff hn).mpr hh
    dsimp [x]
    rw [map_sub, he, (base K).toFn_spOs]
    rfl
  refine ⟨x,hfn,fun i => ?_⟩
  have hh : ¬ IsUnit (PSpace.poly (u.translated i) p) := by
    intro hu
    have hn := (hc.2 _ (u.translated_degree i)).mpr hu
    rw [u.restrict_translated] at hn
    exact hn (by simp)
  have he : PSpace.poly (u.translated i) p = coord K u.i p * x i := by
    have hr := PSpace.relX_mul_relRatio (Sp K) u.i (u.idx i) p hp
    change coord K u.i p * b i = coord K (u.idx i) p at hr
    simp only [translated, map_sub, map_mul, PSpace.poly_X, PSpace.poly_C,
      Pi.sub_apply, Pi.mul_apply]
    change coord K (u.idx i) p - (base K).spOs p (u.c i) * coord K u.i p = _
    dsimp [x]
    rw [mul_sub, hr]
    ring
  apply mem_nonunits_iff.mpr
  intro hu
  apply hh
  rw [he]
  exact hc.1.mul hu

end DML.ProjectivePlane.Axes
