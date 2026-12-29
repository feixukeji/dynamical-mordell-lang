module

public import StalkCoordinates
public import StalkRank
public import LengthRigidity

/-! The lower bound for polynomial tests also bounds the length of
a valuation ideal in the local ring at the centre. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {u : Axes K} {p : space K} {W : AddValuation (space K).Fn (WithTop ℤ)}
    {x y : (space K).Fn}

omit [IsAlgClosed K] in
theorem chart_cost (E : DivisorChart K W x y)
    (path : ChartPath K x y (u.coords 0) (u.coords 1)) :
    (∀ i, 0 < W (u.coords i)) ∧ ∃ β, 0 < β ∧ OrderCost K W u.coords β := by
  have hx : W x = 1 := by
    have h : W (x/y * y) = 1 := by rw [W.map_mul,E.parameter_value,E.hy,zero_add]
    rwa [div_mul_cancel₀ _ E.parameter_ne] at h
  have ht : PointTower K W (x/y) y (x/y - algebraMap K (space K).Fn 0) y 0 0 := by
    simpa using (PointTower.stop (K := K) (V := W) (r := x/y) (t := y))
  have h := PointTower.of_right_chart W (0 : K) Nat.one_pos
    (by simpa using E.hy : W y = ↑((1:ℕ):ℤ)) E.parameter_ne ht
  obtain ⟨ha,hb,β,_,T⟩ := path.prepend E h (by rw [hx]; decide) (by rw [E.hy]; decide)
  refine ⟨fun i => by fin_cases i; exact ha; exact hb,β,T.beta_pos E ha,?_⟩
  have he : ![u.coords 0,u.coords 1] = u.coords := by funext j; fin_cases j <;> rfl
  exact he ▸ T.cost E

set_option backward.isDefEq.respectTransparency false in
theorem stalk_cost (hc : u.Centered p) (hcl : IsClosed {p})
    (V : NonnegativeOrder ((space K).Os p))
    (he : ∀ r, V.v r = W ((space K).toFn p r))
    (hf : ∀ n, V.cost n ≠ ⊤) {β : ℕ} (hb : 0 < β) (h : OrderCost K W u.coords β)
    (n : ℕ) : (n:ℕ∞)*n ≤ V.cost (2*β*n) := by
  let X := space K
  let R := X.Os p
  let _ := ((base K).spOs p).toAlgebra
  obtain ⟨z,hz,_⟩ := Axes.stalk_coordinates hc
  let N := 2*β*n
  let I := V.cut N
  obtain ⟨hfin,hrank⟩ := stalk_length_rank (base K) p hcl I (hf N)
  let L := (I.mkQ.restrictScalars K).comp (aeval z : Poly K →ₐ[K] R).toLinearMap
  have eq (P : Poly K) : X.toFn p (aeval z P) = aeval u.coords P := by
    induction P using MvPolynomial.induction_on with
    | C c => rw [aeval_C,aeval_C]; exact (base K).toFn_spOs p c
    | add P Q hp hq => rw [map_add,map_add,map_add,hp,hq]
    | mul_X P i hp => rw [map_mul,map_mul,map_mul,aeval_X,aeval_X,hp]; exact congrArg _ (hz i)
  have htest (P : Poly K) (hp : L P = 0) : ↑(N:ℤ) ≤ W (aeval u.coords P) := by
    rw [← eq,← he,← V.mem_cut]
    exact (Submodule.Quotient.mk_eq_zero I).mp hp
  have hh := h N L htest
  have bound : n*n ≤ Module.finrank K (R ⧸ I) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*β by omega)
    exact le_trans (by dsimp [N]; rw [mul_pow,pow_two n]; exact
      Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _)) hh
  change _ ≤ Module.length R (R ⧸ I)
  rw [← hrank]
  exact_mod_cast bound

end DML.ProjectivePlane
