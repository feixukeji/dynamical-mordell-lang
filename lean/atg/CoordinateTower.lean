module

public import PointTower
public import BlowupWeights
public import Mathlib.Algebra.Order.AddGroupWithTop
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DML.Eigen
open Relation

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable (V : AddValuation F (WithTop ℤ))

theorem PointTower.of_left_chart {r t x y : F} {β A l : ℕ} (c : K) (hp : 0 < l)
    (hx : V x = ↑(l:ℤ)) (hx0 : x ≠ 0)
    (h : PointTower K V r t x (y/x - algebraMap K F c) β A) :
    PointTower K V r t x y (l^2+β) (l+A) := by
  have hh := PointTower.left c hp hx h
  rw [sub_add_cancel, mul_div_cancel₀ y hx0] at hh
  exact hh

theorem PointTower.of_right_chart {r t x y : F} {β A l : ℕ} (c : K) (hp : 0 < l)
    (hy : V y = ↑(l:ℤ)) (hy0 : y ≠ 0)
    (h : PointTower K V r t (x/y - algebraMap K F c) y β A) :
    PointTower K V r t x y (l^2+β) (l+A) := by
  have hh := PointTower.right c hp hy h
  rw [sub_add_cancel, div_mul_cancel₀ x hy0] at hh
  exact hh

private theorem tower_unit_pair (u v : F) (_hu : V u = 1) (hv : V v = 1) :
    PointTower K V (u/v) v u v 1 1 := by
  have hv0 : v ≠ 0 := V.ne_top_iff.mp (by rw [hv]; exact WithTop.coe_ne_top)
  have hv' : V v = ↑((1:ℕ):ℤ) := by simpa using hv
  have h : PointTower K V (u/v) v (u/v - algebraMap K F 0) v 0 0 := by
    simpa using (PointTower.stop (K := K) (V := V) (r := u/v) (t := v))
  simpa using PointTower.of_right_chart V (0 : K) Nat.one_pos hv' hv0 h

private theorem tower_value_div_sub {x y : F} {m n : ℕ} (hx : V x = ↑(m:ℤ))
    (hy : V y = ↑(n:ℤ)) (hle : m ≤ n) : V (y/x) = ↑((n-m:ℕ):ℤ) := by
  rw [V.map_div, hy, hx, ← WithTop.LinearOrderedAddCommGroup.coe_sub, Nat.cast_sub hle]

set_option backward.isDefEq.respectTransparency false in
theorem pointTower_of_blowPath {x y u v : F} {m n : ℕ}
    (hx : V x = ↑(m:ℤ)) (hy : V y = ↑(n:ℤ)) (hu : V u = 1) (hv : V v = 1)
    (h : BlowPath V (x,y) (u,v)) :
    PointTower K V (u/v) v x y (m*n) (m+n-1) := by
  have aux : ∀ k : ℕ, ∀ (m n : ℕ) (x y : F), m+n = k →
      BlowPath V (x,y) (u,v) → V x = ↑(m:ℤ) → V y = ↑(n:ℤ) →
      PointTower K V (u/v) v x y (m*n) (m+n-1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro m n x y hsum h hx hy
      rcases h.cases_head with he | ⟨c,hc,ht⟩
      · have hx' : x = u := congrArg Prod.fst he
        have hy' : y = v := congrArg Prod.snd he
        have hm : m = 1 := by
          have hh : (m : WithTop ℤ) = 1 := hx.symm.trans (hx' ▸ hu)
          exact_mod_cast hh
        have hn : n = 1 := by
          have hh : (n : WithTop ℤ) = 1 := hy.symm.trans (hy' ▸ hv)
          exact_mod_cast hh
        subst m
        subst n
        subst x
        subst y
        simpa using tower_unit_pair (K := K) V u v hu hv
      · cases hc with
        | first x y h0 hlt =>
          have hm : 0 < m := by rw [hx] at h0; exact_mod_cast h0
          have hmn : m < n := by rw [hx,hy] at hlt; exact_mod_cast hlt
          have htail := ih (m+(n-m)) (by omega) m (n-m) x (y/x) rfl ht hx
            (tower_value_div_sub V hx hy hmn.le)
          have hx0 : x ≠ 0 := V.ne_top_iff.mp (by rw [hx]; exact WithTop.coe_ne_top)
          have ht' : PointTower K V (u/v) v x (y/x - algebraMap K F 0)
              (m*(n-m)) (m+(n-m)-1) := by simpa using htail
          have hh := PointTower.of_left_chart V (0 : K) hm hx hx0 ht'
          have he₁ : m^2 + m*(n-m) = m*n := by
            calc
              _ = m * ((n-m)+m) := by ring
              _ = _ := by rw [Nat.sub_add_cancel hmn.le]
          have he₂ : m + (m+(n-m)-1) = m+n-1 := by omega
          simpa only [he₁,he₂] using hh
        | second x y h0 hlt =>
          have hn : 0 < n := by rw [hy] at h0; exact_mod_cast h0
          have hnm : n < m := by rw [hy,hx] at hlt; exact_mod_cast hlt
          have htail := ih ((m-n)+n) (by omega) (m-n) n (x/y) y rfl ht
            (tower_value_div_sub V hy hx hnm.le) hy
          have hy0 : y ≠ 0 := V.ne_top_iff.mp (by rw [hy]; exact WithTop.coe_ne_top)
          have ht' : PointTower K V (u/v) v (x/y - algebraMap K F 0) y
              ((m-n)*n) (m-n+n-1) := by simpa using htail
          have hh := PointTower.of_right_chart V (0 : K) hn hy hy0 ht'
          have he₁ : n^2 + (m-n)*n = m*n := by
            calc
              _ = ((m-n)+n)*n := by ring
              _ = _ := by rw [Nat.sub_add_cancel hnm.le]
          have he₂ : n + (m-n+n-1) = m+n-1 := by omega
          simpa only [he₁,he₂] using hh
  exact aux _ m n x y rfl h hx hy

end DML.Eigen
