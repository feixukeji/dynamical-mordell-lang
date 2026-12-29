import GeometricQuadratic
import FiniteChartTest

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory DML.Eigen
attribute [local instance] integral

private theorem chartPath_swap {K F : Type} [Field K] [Field F] [Algebra K F]
    {r t a b : F} (h : ChartPath K r t a b) : ChartPath K t r b a := by
  induction h with
  | start => exact .start
  | @left u w c _ ih =>
    simpa only [mul_comm] using (ChartPath.right c ih)
  | @right u w c _ ih =>
    simpa only [mul_comm] using (ChartPath.left c ih)

set_option backward.isDefEq.respectTransparency false in
theorem axis_path {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {u : Axes K} {p : space K} (_hc : u.Centered p) (_hcl : IsClosed {p})
    (i j : Fin 2) (hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
    (α : K) {d : ℕ} (hd : 1 < d) :
    let Y := u.coords j
    let r := (u.coords i - algebraMap K _ α * Y) / Y^(d-1)
    Y ≠ 0 ∧ ∃ W : AddValuation (space K).Fn (WithTop ℤ),
      (DivisorChart K W r Y ∧ ChartPath K r Y (u.coords 0) (u.coords 1)) ∨
      (DivisorChart K W Y r ∧ ChartPath K Y r (u.coords 0) (u.coords 1)) := by
  classical
  have := integral K
  have hcan := ChartPath.start (K := K) (r := u.coords 0) (t := u.coords 1)
  obtain ⟨W,hW⟩ := exists_chart_divisor hcan
  have h1 : u.coords 1 ≠ 0 := hW.parameter_ne
  have h0 : u.coords 0 ≠ 0 := by
    intro hh
    have hv := hW.parameter_value
    rw [hh, zero_div, W.map_zero] at hv
    exact WithTop.top_ne_coe hv
  have hY : u.coords j ≠ 0 := by rcases hij with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> assumption
  dsimp only
  let Y := u.coords j
  let r := (u.coords i - algebraMap K (space K).Fn α * Y) / Y^(d-1)
  have hr : r * Y^(d-1) = u.coords i - algebraMap K _ α * Y :=
    by
      dsimp only [r]
      exact div_mul_cancel₀ _ (pow_ne_zero _ (show Y ≠ 0 from hY))
  have aux (n : ℕ) : ChartPath K r Y (r * Y^n) Y := by
    induction n with
    | zero => simpa using (ChartPath.start (K := K) (r := r) (t := Y))
    | succ n ih =>
      have hh := ChartPath.right (0 : K) ih
      simpa only [map_zero, add_zero, pow_succ, mul_assoc] using hh
  have heq : (r * Y^(d-2) + algebraMap K _ α) * Y = u.coords i := by
    calc
      _ = r * Y^(d-1) + algebraMap K _ α * Y := by
        rw [show d-1 = (d-2)+1 by omega, pow_succ]
        ring
      _ = _ := by rw [hr, sub_add_cancel]
  have hpath : ChartPath K r Y (u.coords i) (u.coords j) := by
    have hh := ChartPath.right α (aux (d-2))
    rw [heq] at hh
    exact hh
  refine ⟨hY,?_⟩
  rcases hij with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · have hp : ChartPath K r Y (u.coords 0) (u.coords 1) := by
      simpa only [hi,hj] using hpath
    obtain ⟨V,hV⟩ := exists_chart_divisor hp
    exact ⟨V,Or.inl ⟨hV,hp⟩⟩
  · have hp : ChartPath K Y r (u.coords 0) (u.coords 1) := by
      simpa only [hi,hj] using (chartPath_swap hpath)
    obtain ⟨V,hV⟩ := exists_chart_divisor hp
    exact ⟨V,Or.inr ⟨hV,hp⟩⟩

end DML.ProjectivePlane
