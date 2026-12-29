module

public import SurfaceColength
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DML.Ramification

theorem length_decay (L : ℕ → ℕ∞) (d b c : ℕ) (hd : 0 < d)
    (hf : ∀ n, L n ≠ ⊤)
    (hlo : ∀ n : ℕ, (n : ℕ∞)*n ≤ L (c*n))
    (hstep : ∀ k : ℕ, L (d*(b*k)) + (d : ℕ∞)^2 * L k ≤ (d : ℕ∞)^2 * L (b*k)) :
    False := by
  let l : ℕ → ℕ := fun n => (L n).toNat
  have hl (n : ℕ) : (l n : ℕ∞) = L n := ENat.natCast_toNat (hf n)
  have hlo' (n : ℕ) : n*n ≤ l (c*n) := by
    exact_mod_cast (show ((n*n : ℕ) : ℕ∞) ≤ (l (c*n) : ℕ∞) by
      simpa only [Nat.cast_mul, hl] using hlo n)
  have hs (k : ℕ) : l (d*(b*k)) + d^2 * l k ≤ d^2 * l (b*k) := by
    exact_mod_cast (show ((l (d*(b*k)) + d^2 * l k : ℕ) : ℕ∞) ≤
        ((d^2 * l (b*k) : ℕ) : ℕ∞) by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hl] using hstep k)
  have hi (i : ℕ) : l (b*c*d^i) + i * (d^i)^2 ≤ (d^i)^2 * l (b*c) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := hs (c*d^i)
      have hh := hlo' (d^i)
      calc
        l (b*c*d^(i+1)) + (i+1)*(d^(i+1))^2 =
            l (d*(b*(c*d^i))) + d^2 * (i*(d^i)^2) + d^2 * ((d^i)*(d^i)) := by
              rw [show b*c*d^(i+1) = d*(b*(c*d^i)) by rw [pow_succ]; ring]
              rw [pow_succ]
              ring
        _ ≤ l (d*(b*(c*d^i))) + d^2 * (i*(d^i)^2) + d^2 * l (c*d^i) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hh) _
        _ ≤ d^2 * (l (b*c*d^i) + i*(d^i)^2) := by
          rw [show b*c*d^i = b*(c*d^i) by ring]
          calc
            _ = (l (d*(b*(c*d^i))) + d^2 * l (c*d^i)) + d^2 * (i*(d^i)^2) := by ring
            _ ≤ d^2 * l (b*(c*d^i)) + d^2 * (i*(d^i)^2) := Nat.add_le_add_right h _
            _ = _ := by ring
        _ ≤ d^2 * ((d^i)^2 * l (b*c)) := Nat.mul_le_mul_left _ ih
        _ = (d^(i+1))^2 * l (b*c) := by rw [pow_succ]; ring
  have h := hi (l (b*c) + 1)
  have hp : 0 < (d^(l (b*c) + 1))^2 := pow_pos (pow_pos hd _) _
  have hle : (l (b*c) + 1) * (d^(l (b*c) + 1))^2 ≤
      (d^(l (b*c) + 1))^2 * l (b*c) := le_trans (Nat.le_add_left _ _) h
  have := Nat.le_of_mul_le_mul_left (show
    (d^(l (b*c) + 1))^2 * (l (b*c) + 1) ≤
      (d^(l (b*c) + 1))^2 * l (b*c) by simpa only [Nat.mul_comm (l (b*c) + 1)] using hle) hp
  omega

end DML.Ramification
