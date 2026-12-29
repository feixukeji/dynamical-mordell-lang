module

public import JacobianSum

/-! A two-variable Hilbert function argument for a curve of positive
self-intersection. The vanishing thresholds may depend on the fixed
power of the curve. No uniformity in that power is used. -/
@[expose] public section
namespace DML.Ramification
open Filter

theorem stable_difference (a : ℕ → ℤ)
    (hs : ∀ᶠ t in atTop, a (t+1) = a t) :
    ∃ c, ∀ᶠ t in atTop, a t = c := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  refine ⟨a N,eventually_atTop.mpr ⟨N,fun t ht => ?_⟩⟩
  induction t,ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih => exact (hN t ht).trans ih

/-- t counts the auxiliary hyperplane twists, starting at minus
one. The second difference in the curve direction is positive. -/
theorem survives_hyperplane (F a : ℕ → ℕ → ℤ) (D : ℤ)
    (loss : ∀ t n, F (t+1) n - F t n ≤ a t n)
    (sharp : ∀ n, ∀ᶠ t in atTop, F (t+1) n - F t n = a t n)
    (step : ∀ t n, a t (n+1) - a t n ≤ D)
    (exact_step : ∀ᶠ t in atTop, a t 1 - a t 0 = D)
    (curvature : ∀ n, ∀ᶠ t in atTop,
      F t (n+1) - F t n + 1 ≤ F t (n+2) - F t (n+1)) :
    ∃ n, 0 < F 0 n := by
  let A (t : ℕ) := ∑ i ∈ Finset.range t, a i 0
  have add (t) : A (t+1) = A t + a t 0 := Finset.sum_range_succ _ _
  have bound (t n : ℕ) : a t n ≤ a t 0 + n * D := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      have := step t n
      omega
  have total (t n : ℕ) : F t n ≤ F 0 n + A t + t * (n * D) := by
    induction t with
    | zero => simp [A]
    | succ t ih =>
      have h := (loss t n).trans (bound t n)
      rw [add,Nat.cast_succ,add_mul,one_mul]
      omega
  obtain ⟨c,hc⟩ := stable_difference (fun t => F t 0 - A t) (by
    filter_upwards [sharp 0] with t ht
    rw [add]
    omega)
  obtain ⟨b,hb⟩ := stable_difference (fun t => F t 1 - F t 0 - t * D) (by
    filter_upwards [sharp 1,sharp 0,exact_step] with t h₁ h₀ hd
    rw [Nat.cast_succ,add_mul,one_mul]
    omega)
  have delta (n : ℕ) : ∀ᶠ t in atTop, t * D + b + n ≤ F t (n+1) - F t n := by
    induction n with
    | zero =>
      filter_upwards [hb] with t h
      change _ ≤ F t 1 - F t 0
      omega
    | succ n ih =>
      filter_upwards [ih,curvature n] with t h h'
      change _ ≤ F t (n+2) - F t (n+1)
      omega
  let G (n : ℕ) := c + ∑ i ∈ Finset.range n, (b + (i : ℤ))
  have lower (n : ℕ) : ∀ᶠ t in atTop, A t + t * (n * D) + G n ≤ F t n := by
    induction n with
    | zero =>
      filter_upwards [hc] with t ht
      simp only [G,Finset.range_zero,Finset.sum_empty,Nat.cast_zero,zero_mul,mul_zero]
      omega
    | succ n ih =>
      filter_upwards [ih,delta n] with t ht hd
      have eg : G (n+1) = G n + (b+n) := by simp [G,Finset.sum_range_succ,add_assoc]
      rw [eg,Nat.cast_succ,add_mul,one_mul,mul_add]
      omega
  let m := b.natAbs + 1
  have rise (n : ℕ) : G m + n ≤ G (m+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have eg : G (m+n+1) = G (m+n) + (b+↑(m+n : ℕ)) := by
        unfold G
        rw [Finset.sum_range_succ,← add_assoc c]
      rw [← Nat.add_assoc,eg]
      unfold m at *
      omega
  let n := m + ((G m).natAbs + 1)
  have pos : 0 < G n := lt_of_lt_of_le (by omega : 0 < G m + ↑((G m).natAbs + 1 : ℕ))
    (rise _)
  obtain ⟨t,ht⟩ := (lower n).exists
  have := total t n
  exact ⟨n,by omega⟩

end DML.Ramification
