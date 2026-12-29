module

public import LinearTransport
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DML.ProjectivePlane

theorem conic_rank {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {d : ℕ}
    (hd : 1 < d) (a b c e : (Fin 2 → K) → K)
    (h : ∀ x y : Fin 2 → K, x ≠ 0 → y ≠ 0 →
      a x * c y - b x * e y = (x 0 * y 1 - x 1 * y 0)^d) : False := by
  classical
  let u : Fin 2 → K := ![1, 0]
  let v : Fin 2 → K := ![0, 1]
  let w : Fin 2 → K := ![1, 1]
  let z : Fin 2 → K := ![1, 2]
  have hu : u ≠ 0 := by intro hh; have := congrFun hh 0; simp [u] at this
  have hv : v ≠ 0 := by intro hh; have := congrFun hh 1; simp [v] at this
  have hw : w ≠ 0 := by intro hh; have := congrFun hh 0; simp [w] at this
  have hz : z ≠ 0 := by intro hh; have := congrFun hh 0; simp [z] at this
  have h00 := h u u hu hu
  have h01 := h u v hu hv
  have h02 := h u z hu hz
  have h10 := h v u hv hu
  have h11 := h v v hv hv
  have h12 := h v z hv hz
  have h20 := h w u hw hu
  have h21 := h w v hw hv
  have h22 := h w z hw hz
  have hd0 : d ≠ 0 := by omega
  simp [u, v, w, z, hd0] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  have det : (a u*c u-b u*e u) *
        ((a v*c v-b v*e v)*(a w*c z-b w*e z) -
         (a v*c z-b v*e z)*(a w*c v-b w*e v)) -
      (a u*c v-b u*e v) *
        ((a v*c u-b v*e u)*(a w*c z-b w*e z) -
         (a v*c z-b v*e z)*(a w*c u-b w*e u)) +
      (a u*c z-b u*e z) *
        ((a v*c u-b v*e u)*(a w*c v-b w*e v) -
         (a v*c v-b v*e v)*(a w*c u-b w*e u)) = 0 := by ring
  dsimp [u,v,w,z] at det
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22] at det
  simp at det
  have hs : ((-1 : K)^d)^2 = 1 := by rw [← pow_mul]; simp
  have ht : (2 : K)^d ≠ 2 := by
    exact_mod_cast (show (2 : ℕ)^d ≠ 2 from ne_of_gt (by
      simpa using (Nat.pow_lt_pow_right (by decide : 1 < 2) hd)))
  rcases neg_one_pow_eq_or K d with he | ho
  · rw [he] at det
    have hn : (2 : K)^d ≠ 0 := pow_ne_zero _ (by norm_num)
    apply hn
    linear_combination det
  · rw [ho] at det
    apply ht
    norm_num at det
    linear_combination -det

end DML.ProjectivePlane
