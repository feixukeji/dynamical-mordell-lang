module

public import DML.ResidueCycle
public import DML.Dense

/-! Iterating a return close to the identity over a ramified extension.
The precision parameter a need not be a rational integer. -/
@[expose] public section
namespace DML.Local
open Function IsUltrametricDist
variable {K S ι : Type*} [NormedField K] {v : ι → S → K} {G : S → S} {a : K}

def Near (v : ι → S → K) (G : S → S) (a : K) : Prop :=
  ∀ i, Expr v (diff G a (v i))

theorem Near.compose (h : Near v G a) (ha : a ≠ 0) (hb : ‖a‖ ≤ 1)
    (i : ι) : Expr v (fun x => v i (G x)) := by
  have e : (fun x => v i (G x)) = fun x => v i x + a * diff G a (v i) x := by
    funext x
    rw [diff,mul_div_cancel₀ _ ha,add_sub_cancel]
  rw [e]
  exact (Expr.coord i).add ((Expr.const _ hb).mul (h i))

theorem Near.weaken {b : K} (h : Near v G a) (ha : a ≠ 0) (hb : b ≠ 0)
    (hle : ‖a‖ ≤ ‖b‖) : Near v G b := by
  intro i
  have hdiv : ‖a/b‖ ≤ 1 := by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hb)).mpr hle
  have he : diff G b (v i) = fun x => (a/b)*diff G a (v i) x := by
    funext x
    unfold diff
    field_simp
  rw [he]
  exact (Expr.const _ hdiv).mul (h i)

variable [IsUltrametricDist K]

/-- First order expansion of the nth iterate, retaining an integral
expression for its entire second order remainder. -/
theorem Near.expand (h : Near v G a) (ha : a ≠ 0) (hb : ‖a‖ ≤ 1) (i : ι) (n : ℕ) :
    ∃ Q, Expr v Q ∧ ∀ x, v i (G^[n] x) =
      v i x + (n : K)*a*diff G a (v i) x + a^2 * Q x := by
  induction n with
  | zero => exact ⟨fun _ => 0,.const _ (by simp),fun _ => by simp⟩
  | succ n ih =>
    obtain ⟨Q,hQ,he⟩ := ih
    have h2 := Expr.diff_closed ha hb h (h i)
    refine ⟨_,((Expr.const (n : K) (norm_natCast_le_one _ _)).mul h2).add
      (hQ.comp (h.compose ha hb)),fun x => ?_⟩
    rw [iterate_succ_apply,he,Nat.cast_succ]
    unfold diff
    field_simp
    ring

theorem Near.gain (h : Near v G a) (ha : a ≠ 0) (hb : ‖a‖ ≤ 1) (p : ℕ)
    (hp : ‖(p : K)‖ ≤ ‖a‖) : Near v (G^[p]) (a^2) := by
  intro i
  obtain ⟨Q,hQ,he⟩ := h.expand ha hb i p
  have hc : ‖(p : K)/a‖ ≤ 1 := by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr ha)).mpr hp
  have e : diff (G^[p]) (a^2) (v i) = fun x => (p : K)/a * diff G a (v i) x + Q x := by
    funext x
    rw [diff,he]
    field_simp
    ring
  rw [e]
  exact ((Expr.const _ hc).mul (h i)).add hQ

variable [CharZero K]

theorem Near.reach (h : Near v G a) (ha : a ≠ 0) (hb : ‖a‖ < 1) (p : ℕ)
    (hp : 0 < p) : ∃ m : ℕ, 0 < m ∧ Near v (G^[m]) (p : K) := by
  have h0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have aux (n : ℕ) : (∃ m : ℕ, 0 < m ∧ Near v (G^[m]) (p : K)) ∨
      Near v (G^[p^n]) (a^(2^n)) := by
    induction n with
    | zero => exact Or.inr (by simpa)
    | succ n ih =>
      rcases ih with he|hn
      · exact Or.inl he
      by_cases hs : ‖a^(2^n)‖ ≤ ‖(p : K)‖
      · exact Or.inl ⟨p^n,pow_pos hp _,hn.weaken (pow_ne_zero _ ha) h0 hs⟩
      right
      rw [pow_succ,pow_succ (2 : ℕ),iterate_mul,pow_mul]
      exact hn.gain (pow_ne_zero _ ha)
        (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb.le) p (le_of_not_ge hs)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr h0) hb
  rcases aux n with he|he
  · exact he
  refine ⟨p^n,pow_pos hp _,he.weaken (pow_ne_zero _ ha) h0 ?_⟩
  rw [norm_pow]
  exact (pow_le_pow_of_le_one (norm_nonneg _) hb.le Nat.lt_two_pow_self.le).trans hn.le

theorem near_dml {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hp : 2 < p) (hv : ∀ i x, ‖v i x‖ ≤ 1) (h : Near v G a)
    (ha : a ≠ 0) (hb : ‖a‖ < 1)
    (x : S) {Y : Set S} {α : Type*} (T : α → S → K) (hT : ∀ i, Expr v (T i))
    (hy : ∀ n : ℕ, G^[n] x ∈ Y ↔ ∀ i, T i (G^[n] x) = 0) : Visits G x Y := by
  obtain ⟨m,hm,he⟩ := h.reach ha hb p (by omega)
  have h0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply Visits.of_classes hm
  intro i
  apply return_dml hp hv (fun j => diff (G^[m]) (p : K) (v j)) he _ _ T hT
  · intro n
    rw [DML.ap_apply]
    exact hy _
  · intro j z
    rw [diff,mul_div_cancel₀ _ h0,add_sub_cancel]

end DML.Local
