module

public import PlaneCluster
public import BlowupWeights
public import Mathlib.Algebra.Order.AddGroupWithTop
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Relation

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable (V : AddValuation F (WithTop ℤ))

private theorem value_div_sub {x y : F} {m n : ℕ} (hx : V x = ↑(m:ℤ))
    (hy : V y = ↑(n:ℤ)) (hle : m ≤ n) : V (y/x) = ↑((n-m:ℕ):ℤ) := by
  rw [V.map_div, hy, hx, ← WithTop.LinearOrderedAddCommGroup.coe_sub, Nat.cast_sub hle]

private theorem cluster_unit_pair (x y : F) (hx : V x = 1) (hy : V y = 1) :
    Cluster K V ![x,y] 1 1 := by
  have hy0 : y ≠ 0 := V.ne_top_iff.mp (by rw [hy]; exact WithTop.coe_ne_top)
  have hd : V (x/y) = 0 := by
    rw [V.map_div, hx, hy]
    exact LinearOrderedAddCommGroupWithTop.sub_self_eq_zero_of_ne_top (by decide : (1 : WithTop ℤ) ≠ ⊤)
  let g : Fin 2 → Poly K := ![X 0 * X 1, X 1]
  let e : Poly K := X 1
  have ht : Cluster K V ![x/y,y] 0 0 := Cluster.stop _ (by
    intro i
    fin_cases i
    · change 0 ≤ V (x/y)
      rw [hd]
    · change 0 ≤ V y
      rw [hy]
      decide)
  have hdiv (i : Fin 2) : e ∣ g i := by
    fin_cases i
    · exact dvd_mul_left _ _
    · exact dvd_rfl
  have hz (i : Fin 2) : aeval ![x/y,y] (g i) = (![x,y] : Fin 2 → F) i := by
    fin_cases i
    · simpa [g] using (div_mul_cancel₀ x hy0)
    · simp [g]
  have hb : V (aeval ![x/y,y] e) = ↑((1:ℕ):ℤ) := by simpa [e] using hy
  simpa using (Cluster.step g e (X_ne_zero _) hdiv hz hb ht)

set_option backward.isDefEq.respectTransparency false in
theorem cluster_of_blowPath {x y u w : F} {m n : ℕ}
    (h : BlowPath V (x,y) (u,w)) (hu : V u = 1) (hw : V w = 1)
    (hx : V x = ↑(m:ℤ)) (hy : V y = ↑(n:ℤ)) :
    Cluster K V ![x,y] (m*n) (m+n-1) := by
  have aux : ∀ k : ℕ, ∀ (m n : ℕ) (x y : F), m+n = k →
      BlowPath V (x,y) (u,w) → V x = ↑(m:ℤ) → V y = ↑(n:ℤ) →
      Cluster K V ![x,y] (m*n) (m+n-1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro m n x y hsum h hx hy
      rcases h.cases_head with he | ⟨c,hc,ht⟩
      · have hx' : x = u := congrArg Prod.fst he
        have hy' : y = w := congrArg Prod.snd he
        have hm : m = 1 := by
          have hh : (m : WithTop ℤ) = 1 := hx.symm.trans (hx' ▸ hu)
          exact_mod_cast hh
        have hn : n = 1 := by
          have hh : (n : WithTop ℤ) = 1 := hy.symm.trans (hy' ▸ hw)
          exact_mod_cast hh
        subst m
        subst n
        simpa using cluster_unit_pair (K := K) V x y (by simpa using hx) (by simpa using hy)
      · cases hc with
        | first x y h0 hlt =>
          have hm : 0 < m := by rw [hx] at h0; exact_mod_cast h0
          have hmn : m < n := by rw [hx,hy] at hlt; exact_mod_cast hlt
          have htail := ih (m+(n-m)) (by omega) m (n-m) x (y/x) rfl ht hx
            (value_div_sub V hx hy hmn.le)
          have hx0 : x ≠ 0 := V.ne_top_iff.mp (by rw [hx]; exact WithTop.coe_ne_top)
          let g : Fin 2 → Poly K := ![X 0, X 0 * X 1]
          let e : Poly K := X 0
          have hdiv (i : Fin 2) : e ∣ g i := by
            fin_cases i
            · exact dvd_rfl
            · exact dvd_mul_right _ _
          have hz (i : Fin 2) : aeval ![x,y/x] (g i) = (![x,y] : Fin 2 → F) i := by
            fin_cases i
            · simp [g]
            · simpa [g] using (mul_div_cancel₀ y hx0)
          have hb : V (aeval ![x,y/x] e) = ↑(m:ℤ) := by simpa [e] using hx
          have hh := Cluster.step g e (X_ne_zero _) hdiv hz hb htail
          have he₁ : m ^ 2 + m * (n-m) = m*n := by
            calc
              _ = m * ((n-m)+m) := by ring
              _ = _ := by rw [Nat.sub_add_cancel hmn.le]
          have he₂ : m + (m+(n-m)-1) = m+n-1 := by omega
          simpa only [he₁,he₂] using hh
        | second x y h0 hlt =>
          have hn : 0 < n := by rw [hy] at h0; exact_mod_cast h0
          have hnm : n < m := by rw [hy,hx] at hlt; exact_mod_cast hlt
          have htail := ih ((m-n)+n) (by omega) (m-n) n (x/y) y rfl ht
            (value_div_sub V hy hx hnm.le) hy
          have hy0 : y ≠ 0 := V.ne_top_iff.mp (by rw [hy]; exact WithTop.coe_ne_top)
          let g : Fin 2 → Poly K := ![X 0 * X 1, X 1]
          let e : Poly K := X 1
          have hdiv (i : Fin 2) : e ∣ g i := by
            fin_cases i
            · exact dvd_mul_left _ _
            · exact dvd_rfl
          have hz (i : Fin 2) : aeval ![x/y,y] (g i) = (![x,y] : Fin 2 → F) i := by
            fin_cases i
            · simpa [g] using (div_mul_cancel₀ x hy0)
            · simp [g]
          have hb : V (aeval ![x/y,y] e) = ↑(n:ℤ) := by simpa [e] using hy
          have hh := Cluster.step g e (X_ne_zero _) hdiv hz hb htail
          have he₁ : n ^ 2 + (m-n)*n = m*n := by
            calc
              _ = ((m-n)+n)*n := by ring
              _ = _ := by rw [Nat.sub_add_cancel hnm.le]
          have he₂ : n + (m-n+n-1) = m+n-1 := by omega
          simpa only [he₁,he₂] using hh
  exact aux _ m n x y rfl h hx hy

end DML.Eigen
