module

public import TowerCoordinates
public import CoordinateTower
public import IrrationalEigen

/-! Prepend arbitrary translated charts to the monomial blowups.
Positivity of the new weights follows from the coordinate equations. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable {V : AddValuation F (WithTop ℤ)}

inductive ChartPath (K : Type) [Field K] [Algebra K F] (r t : F) : F → F → Prop
  | start : ChartPath K r t r t
  | left {u w : F} (c : K) (next : ChartPath K r t u w) :
      ChartPath K r t u (u * (w + algebraMap K F c))
  | right {u w : F} (c : K) (next : ChartPath K r t u w) :
      ChartPath K r t ((u + algebraMap K F c) * w) w

private theorem integral_order {u : F} (hu : 0 < V u) (hne : u ≠ 0) :
    ∃ l : ℕ, 0 < l ∧ V u = ↑(l:ℤ) := by
  obtain ⟨i,hi⟩ := WithTop.ne_top_iff_exists.mp (V.ne_top_iff.mpr hne)
  rw [← hi] at hu
  have h₀ : (0:ℤ) < i := WithTop.coe_lt_coe.mp hu
  exact ⟨i.toNat,by omega,by rw [Int.toNat_of_nonneg h₀.le,hi]⟩

theorem ChartPath.prepend [CharZero K] {x y a b u w : F} {β A : ℕ}
    (E : DivisorChart K V x y) (S : PointTower K V (x/y) y u w β A)
    (hu : 0 < V u) (hw : 0 < V w) (path : ChartPath K u w a b) :
    0 < V a ∧ 0 < V b ∧ ∃ m n, PointTower K V (x/y) y a b m n := by
  have hc (c : K) : 0 ≤ V (algebraMap K F c) := by
    by_cases h : c = 0
    · simp [h]
    exact (E.trivial _ h).ge
  induction path with
  | start => exact ⟨hu,hw,β,A,S⟩
  | @left p q c _ ih =>
    obtain ⟨hp,hq,m,n,T⟩ := ih
    have hn : p ≠ 0 := by
      have h := (map_ne_zero_iff _ (tower_injective E T)).mpr (X_ne_zero 0)
      simpa using h
    obtain ⟨l,hl,hv⟩ := integral_order hp hn
    refine ⟨hp,?_,_,_,PointTower.left c hl hv T⟩
    rw [V.map_mul]
    exact hp.trans_le (le_add_of_nonneg_right ((le_min hq.le (hc c)).trans (V.map_add ..)))
  | @right p q c _ ih =>
    obtain ⟨hp,hq,m,n,T⟩ := ih
    have hn : q ≠ 0 := by
      have h := (map_ne_zero_iff _ (tower_injective E T)).mpr (X_ne_zero 1)
      simpa using h
    obtain ⟨l,hl,hv⟩ := integral_order hq hn
    refine ⟨?_,hq,_,_,PointTower.right c hl hv T⟩
    rw [V.map_mul]
    exact hq.trans_le (le_add_of_nonneg_left ((le_min hp.le (hc c)).trans (V.map_add ..)))

theorem PrimitiveModel.translated [CharZero K]
    {z : Fin 2 → F} {φ : F →ₐ[K] F} {d : ℕ} (M : PrimitiveModel K z φ d)
    {a b : F} (path : ChartPath K (z 0) (z 1) a b) :
    0 < M.W a ∧ 0 < M.W b ∧ ∃ β A, PointTower K M.W (M.x/M.y) M.y a b β A := by
  have E : DivisorChart K M.W M.x M.y := ⟨M.gen,M.hy,M.direction⟩
  exact path.prepend E (pointTower_of_blowPath M.W M.coord₀ M.coord₁ M.hx M.hy M.path)
    (by rw [M.coord₀]; exact_mod_cast M.hm) (by rw [M.coord₁]; exact_mod_cast M.hn)

end DML.Eigen
